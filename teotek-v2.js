// Teotek v2 — battle.training Armor controller, Season 3 ("Combined Arms", s3.0.1)
// Provisional bot name: Teotek (Marcin's cute frog avatar name). Original work:
// written from the controller API + rules, not a copy of the starter. The starter
// file is kept separately as starter.js so the difference is easy to check.
//
// STRATEGY
// Draft (12 pts): 2x MBT + 2x scout — the "brawler" shape, played with
// discipline instead of the house brawler's charge. Two MBTs (45 dmg, 160 hp,
// independent turrets) are the gun line; two scouts (fast, sensor 30,
// anti-air) run objectives, spot, and shoot drones the MBTs cannot hit.
// Tested drafts: missile+MBT+drone+scout scored 67.5% over 20 seeds, while
// this draft scored 80% over 10 seeds (see README) — the missile's lock
// time and 6-round limit cost more than its range gained, and the drone
// could not capture. The missile/artillery logic is kept in tick() so the
// controller still works if the draft is changed back.
//
// v2 CHANGES vs v1 (from replay analysis of 22 ranked sets, see ANALYSIS.md):
//  1. CENTRE STAGING: the centre is a valid objective from tick
//     centreOpensAt - 150 (tick 350), so a unit is en route and arrives
//     ~tick 510. v1 waited until tick 500; its median first centre hold in
//     ranked losses was tick 2419 (opponent: 510).
//  2. SCOUTS CAP, DON'T FLEE: a scout only flees when an enemy is within 4
//     tiles (was 10), and never while inside an objective. In ranked losses
//     scouts died at median tick 776 and held objectives only ~149 ticks.
//  3. LANE DISCIPLINE: a scout not inside an objective sidesteps
//     perpendicular to a friendly MBT/APC's firing lane when it sits between
//     that gun and its nearest contact. In ranked losses friendly-in-lane was
//     the dominant MBT fire suppressor (194-2630 ticks/game); MBTs fired
//     only ~10-35 shots/game vs ~60 possible.
// Dropped after testing (see TESTS.md): close-to-cap (both gated variants
// lost the mirror 50% vs 65% for the final v2 — closing into halted enemy
// MBTs gets our MBTs killed) and directClear path shortcut (added slow
// ticks). Pathfinding (BFS) is unchanged from v1.
//
// Positioning: every unit works from an objective, not from the enemy. Flank
// objectives (weight 1-2) score from tick 0; the heavy centre (weight 4) only
// opens at tick 500, so nobody camps it early. The APC-free squad still wins
// on points by holding a flank + centre, not by chasing kills.
//   - MBT: closes to ~70% of its 30-tile range, then HALTS to fire. Direct
//     guns have 0 dispersion when halted and steady, and up to +/-3.5 deg
//     when moving — standing still is the biggest single accuracy win.
//   - Missile (not drafted now; logic kept): holds 20-30 tiles, keeps
//     `target` set every tick (lock is sustained by any unit's sight, so a
//     drone spots for it), fires only when locked, reloaded and in 6-40 tiles.
//   - Drone: stays 18-24 tiles from the nearest enemy, over the centre, so
//     it keeps spotting without being shot down (MBTs cannot hit air).
//   - Scout: runs objectives, keeps its distance, shoots drones first
//     (scout guns are anti-air; MBT guns are not).
//
// Targeting: contacts are remembered for 20 s (400 ticks) with heading/speed,
// so artillery/missiles can still shoot at a target that just ducked behind
// cover, and units do not forget an enemy the moment it leaves sight.
// Shots are LED: predicted position = last seen position + speed * shell
// flight time. Direct fire is held if a friendly ground hull is in the
// firing lane (S3 friendly fire is on).
//
// Terrain: passability is read from h.rules.terrainSpeed[class] > 0 every
// time — never a hard-coded list of closed classes. Buildings (class 8),
// water, rock and ruins are all closed. Movement uses a BFS grid path
// (8-connected, no diagonal corner-cutting) cached per unit and replanned
// only when the goal moves, the unit is blocked, or the path ages out.
// A hull that is blocked backs up and turns away instead of grinding.
//
// Ammo: MBT (18), missile (6) and artillery rounds are finite. At <=2 rounds
// a unit with no enemy nearby returns to its own spawn and parks, cold gun,
// to resupply (1 round / 2 s) instead of fighting empty.
// Engineer is not drafted here; smoke/mines are left to a future version
// once the core gun line proves itself. (The engineer MG / smoke / mine
// branches in tick() exist so a future draft with an engineer works.)
//
// CPU: per tick is O(units x contacts) plus a BFS only on replan. No map
// scans in tick(). All heavy work (none, beyond storing the map) is in hello().

const FP = 65536;
const FULL = 4096;

let rules, map, side, spawn, centrePt;
let memory = new Map(); // enemy id -> {x,y,heading,speed,kind,hpFrac,tick}
let navs = new Map();   // unit id -> {path, goal, age, sinceReplan, stuck}
let backoff = new Map();// unit id -> {until, steer}
let resupply = new Map();// unit id -> true while going home for ammo
let passGrid = null, bfsPrev = null, bfsStamp = null, bfsQueue = null, bfsMark = 0;
let curTick = 0, lastBfsTick = -1; // at most one BFS replan per tick: a BFS over
// 128x128 is the most expensive thing this controller does, and in QuickJS
// a tick that runs two of them is likely to be interrupted and dropped.

function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
function angleTo(ax, ay, bx, by) {
  return Math.round((Math.atan2(by - ay, bx - ax) / (2 * Math.PI)) * FULL) & (FULL - 1);
}
function angDiff(a, b) { let d = (b - a) & (FULL - 1); return d > FULL / 2 ? d - FULL : d; }
// Nearest remembered enemy to (x,y), or null. (v2 lane discipline.)
function nearestContact(x, y, mem) {
  let best = null, bd = Infinity;
  for (const m of mem.values()) {
    const d = dist(x, y, m.x, m.y);
    if (d < bd) { bd = d; best = m; }
  }
  return best;
}
// Distance from a point to a segment. (v2 lane discipline.)
function distPointSeg(px, py, x1, y1, x2, y2) {
  const dx = x2 - x1, dy = y2 - y1;
  const len2 = dx * dx + dy * dy;
  let t = len2 ? ((px - x1) * dx + (py - y1) * dy) / len2 : 0;
  t = clamp(t, 0, 1);
  return dist(px, py, x1 + t * dx, y1 + t * dy);
}
function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
function tileOf(v) { return v >> 16; }
function centreTile(t) { return (t << 16) + FP / 2; }

// A tile is open to a hull when the rules give its terrain class a speed > 0.
// This is the Season 3 rule: it covers buildings (class 8) and any class a
// later ruleset adds, without listing closed classes.
function passableTile(tx, ty) {
  if (tx < 0 || ty < 0 || tx >= map.width || ty >= map.height) return false;
  return (rules.terrainSpeed[map.terrain[ty * map.width + tx]] ?? 0) > 0;
}
function passableAt(x, y) { return passableTile(tileOf(x), tileOf(y)); }

// Nearest passable tile to (tx,ty), expanding rings. Used so a goal that
// lands on a building/water tile becomes the closest open tile instead.
function nearestPassable(tx, ty) {
  for (let r = 0; r < 24; r++) {
    for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) {
      if (Math.max(Math.abs(dx), Math.abs(dy)) !== r) continue;
      const nx = tx + dx, ny = ty + dy;
      if (passableTile(nx, ny)) return [nx, ny];
    }
  }
  return [tx, ty];
}

// BFS grid path, 8-connected, never cutting a diagonal corner between two
// blocking tiles (the engine's "corner" rule). Returns tile list, start excluded.
// Allocation-free: passGrid / bfsPrev / bfsStamp / bfsQueue are built once in
// hello() and reused, so a replan does not allocate a 128x128 array per call
// (that allocation was the slowest tick in profiling).
function gridPath(ax, ay, bx, by) {
  const w = map.width, h = map.height;
  const start = ay * w + ax, goal = by * w + bx;
  if (start === goal) return [];
  bfsMark++;
  const prev = bfsPrev, stamp = bfsStamp, q = bfsQueue;
  stamp[start] = bfsMark; prev[start] = start;
  q[0] = start;
  let qi = 0, qn = 1;
  while (qi < qn) {
    const i = q[qi++];
    if (i === goal) break;
    const x = i % w, y = (i - x) / w;
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      if (!dx && !dy) continue;
      const nx = x + dx, ny = y + dy;
      if (nx < 0 || ny < 0 || nx >= w || ny >= h) continue;
      const j = ny * w + nx;
      if (stamp[j] === bfsMark || !passGrid[j]) continue;
      if (dx && dy && (!passGrid[y * w + nx] || !passGrid[ny * w + x])) continue;
      stamp[j] = bfsMark; prev[j] = i;
      q[qn++] = j;
    }
  }
  if (stamp[goal] !== bfsMark) return [];
  const path = [];
  for (let i = goal; i !== start; i = prev[i]) path.push([i % w, (i - i % w) / w]);
  return path.reverse();
}

// Next waypoint for a ground unit: BFS path, replanned sparingly.
function nextWaypoint(u, gx, gy) {
  const g = nearestPassable(tileOf(gx), tileOf(gy));
  const here = [tileOf(u.x), tileOf(u.y)];
  let nav = navs.get(u.id);
  if (!nav) { nav = { path: [], goal: null, age: 0, sinceReplan: 0, stuck: 0 }; navs.set(u.id, nav); }
  nav.age++; nav.sinceReplan++;
  nav.stuck = u.blocked ? nav.stuck + 1 : 0;
  const goalChanged = !nav.goal || Math.max(Math.abs(nav.goal[0] - g[0]), Math.abs(nav.goal[1] - g[1])) >= 8;
  if ((goalChanged || nav.age > 150 || (u.blocked && nav.sinceReplan > 8)) && lastBfsTick !== curTick) {
    lastBfsTick = curTick;
    nav.goal = g; nav.age = 0; nav.sinceReplan = 0;
    nav.path = gridPath(here[0], here[1], g[0], g[1]);
  } else if (!nav.goal) {
    nav.goal = g;
  }
  while (nav.path.length && nav.path[0][0] === here[0] && nav.path[0][1] === here[1]) nav.path.shift();
  const wp = nav.path[0] ?? g;
  return { wp: [centreTile(wp[0]), centreTile(wp[1])], stuck: nav.stuck };
}

// Drive a ground unit towards (tx,ty): steer around impassable tiles ahead,
// slow down for big turns, reverse out if blocked.
function driveGround(u, spec, tx, ty, slow) {
  const order = {};
  let want = angleTo(u.x, u.y, tx, ty);
  // Fan out if the tile 1.5 ahead on this heading is closed.
  const clear = (a) => {
    const rad = (a / FULL) * 2 * Math.PI;
    return passableAt(u.x + Math.cos(rad) * FP * 1.5, u.y + Math.sin(rad) * FP * 1.5);
  };
  if (!clear(want)) {
    for (const off of [341, -341, 683, -683, 1024, -1024]) {
      if (clear((want + off) & (FULL - 1))) { want = (want + off) & (FULL - 1); break; }
    }
  }
  const d = angDiff(u.heading, want);
  order.steer = clamp(Math.round((d / spec.turnRate) * FP), -FP, FP);
  const ad = Math.abs(d);
  order.throttle = ad > 512 ? Math.round(FP * 0.15) : ad > 256 ? Math.round(FP * 0.5) : slow ? Math.round(FP * 0.6) : FP;
  if (u.blocked) {
    order.throttle = -Math.round(FP * 0.7);
    order.steer = FP;
  }
  return order;
}

// Is a friendly ground hull in the firing lane shooter -> (tx,ty)?
function friendlyInLane(u, tx, ty, friendlies) {
  for (const f of friendlies) {
    if (f.id === u.id || !f.alive || rules.units[f.kind].air) continue;
    const dx = tx - u.x, dy = ty - u.y;
    const len2 = dx * dx + dy * dy;
    if (len2 === 0) continue;
    let t = ((f.x - u.x) * dx + (f.y - u.y) * dy) / len2;
    if (t <= 0.05 || t >= 0.95) continue;
    const px = u.x + dx * t, py = u.y + dy * t;
    if (dist(f.x, f.y, px, py) < FP * 1.2) return true;
  }
  return false;
}

// Objective worth driving to: weight per tile of distance. The centre (the
// heaviest objective) is ignored until it opens (rules.objectives.centreOpensAt).
function pickObjective(u, tick, taken) {
  let best = null, bestScore = -1;
  const centreOpensAt = rules.objectives ? (rules.objectives.centreOpensAt ?? 0) : 0;
  for (const o of (globalThis.__objs || [])) {
    if (o.owner === side && o.state === "held") continue;
    const isCentre = o.weight >= 4;
    // v2 centre staging: valid from centreOpensAt - 150 (tick 350), so a
    // unit is already en route and arrives ~tick 510 (see header).
    if (isCentre && tick < centreOpensAt - 150) continue;
    if (taken.has(o) && !isCentre) continue;
    const dTiles = dist(u.x, u.y, o.x, o.y) / FP;
    const s = o.weight / (1 + dTiles);
    if (s > bestScore) { bestScore = s; best = o; }
  }
  return best;
}

globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    // missile + MBT + drone + scout = 4 + 4 + 2 + 2 = 12, the full budget.
    const pick = ["mbt", "mbt", "scout", "scout"];
    const cost = pick.reduce((c, k) => c + (d.costs[k] ?? 99), 0);
    return cost <= d.budget && pick.every(k => d.roster.includes(k)) ? pick : undefined;
  },

  hello(h) {
    rules = h.rules; map = h.map; side = h.side;
    spawn = map.spawns[side];
    centrePt = [centreTile(map.width >> 1), centreTile(map.height >> 1)];
    memory = new Map(); navs = new Map(); backoff = new Map(); resupply = new Map();
    curTick = 0; lastBfsTick = -1;
    // Precompute passability once: 1 byte per tile, from terrainSpeed > 0.
    const n = map.width * map.height;
    passGrid = new Uint8Array(n);
    for (let i = 0; i < n; i++) passGrid[i] = (rules.terrainSpeed[map.terrain[i]] ?? 0) > 0 ? 1 : 0;
    bfsPrev = new Int32Array(n); bfsStamp = new Int32Array(n); bfsQueue = new Int32Array(n); bfsMark = 0;
  },

  tick(o) {
    curTick = o.tick;
    globalThis.__objs = o.objectives || [];
    // Refresh contact memory; forget anything older than 20 s (400 ticks).
    for (const c of o.contacts) memory.set(c.id, { x: c.x, y: c.y, heading: c.heading, speed: c.speed, kind: c.kind, hpFrac: c.hpFrac, tick: o.tick });
    for (const [id, m] of memory) if (o.tick - m.tick > 400) memory.delete(id);
    // Memory entries keep their enemy id (needed for missile lock target).
    const memById = new Map([...memory.entries()].map(([id, m]) => [id, m]));
    const friendlies = o.units.filter(u => u.alive);
    const taken = new Set();
    const orders = [];

    for (const u of o.units) {
      if (!u.alive) continue;
      const spec = rules.units[u.kind];
      const order = { id: u.id };
      const isAir = !!spec.air;

      // --- target choice: live contacts first, then memory ---
      // MBT / artillery main guns cannot hit air; scouts / APC MGs can.
      const canHitAir = spec.gun.antiAir || (spec.secondary && spec.secondary.antiAir);
      const cands = [];
      for (const c of o.contacts) {
        if (c.kind === "drone" && !canHitAir && u.kind !== "missile") continue;
        cands.push(c);
      }
      // Score: high-value kinds first, then low hp, then close.
      const kindValue = { artillery: 5, missile: 5, mbt: 4, apc: 3, engineer: 3, scout: 2, drone: 2 };
      let target = null, targetDist = Infinity, targetScore = -1;
      for (const c of cands) {
        const d = dist(u.x, u.y, c.x, c.y);
        const s = (kindValue[c.kind] ?? 2) * (1.5 - (c.hpFrac ?? FP) / FP) / (1 + d / FP / 12);
        if (s > targetScore) { targetScore = s; target = c; targetDist = d; }
      }
      // Fall back to memory (last seen position) for positioning / artillery.
      let memTarget = null, memDist = Infinity;
      if (!target) {
        for (const [id, m] of memById) {
          if (m.kind === "drone" && !canHitAir && u.kind !== "missile") continue;
          const d = dist(u.x, u.y, m.x, m.y);
          if (d < memDist) { memDist = d; memTarget = { ...m, id }; }
        }
      }
      const aim = target || memTarget;
      const aimDist = target ? targetDist : memDist;
      const aimFresh = aim ? (o.tick - (aim.tick ?? o.tick)) < 60 : false;

      // --- ammo resupply: go home when nearly empty and no enemy close ---
      const finiteAmmo = u.ammo !== -1 && u.ammo !== undefined;
      if (finiteAmmo && u.ammo <= 2 && (!target || targetDist > FP * 15)) resupply.set(u.id, true);
      if (resupply.get(u.id)) {
        const home = [centreTile(spawn[0]), centreTile(spawn[1])];
        const homeDist = dist(u.x, u.y, home[0], home[1]);
        const refillAt = u.kind === "mbt" ? 10 : u.kind === "missile" ? 4 : 6;
        if (u.ammo >= refillAt) resupply.delete(u.id);
        else if (!isAir && o.canMove) {
          if (homeDist > FP * 2) Object.assign(order, driveGround(u, spec, home[0], home[1], false));
          else { order.throttle = 0; }
          orders.push(order);
          continue;
        }
      }

      // --- dodge incoming artillery: flee the impact point ---
      let goal = null, hold = false;
      for (const inc of o.incoming || []) {
        if (dist(u.x, u.y, inc.x, inc.y) < FP * 4.5 && inc.ticks < 45) {
          const a = angleTo(inc.x, inc.y, u.x, u.y);
          goal = [u.x + Math.cos(a / FULL * 2 * Math.PI) * FP * 6, u.y + Math.sin(a / FULL * 2 * Math.PI) * FP * 6];
          break;
        }
      }

      // --- role movement ---
      if (!goal) {
        if (u.kind === "drone") {
          // Spotter: hold 18-24 tiles from the nearest enemy, over the centre.
          if (aim) {
            const want = FP * 21;
            if (aimDist < FP * 14) {
              const a = angleTo(aim.x, aim.y, u.x, u.y);
              goal = [u.x + Math.cos(a / FULL * 2 * Math.PI) * FP * 8, u.y + Math.sin(a / FULL * 2 * Math.PI) * FP * 8];
            } else if (aimDist > FP * 28) goal = [aim.x, aim.y];
            else goal = centrePt;
          } else goal = centrePt;
        } else if (u.kind === "missile") {
          // Long arm: 20-30 tiles from the target, else the centre objective.
          if (aim) {
            if (aimDist < FP * 14) {
              const a = angleTo(aim.x, aim.y, u.x, u.y);
              goal = [u.x + Math.cos(a / FULL * 2 * Math.PI) * FP * 8, u.y + Math.sin(a / FULL * 2 * Math.PI) * FP * 8];
            } else if (aimDist > FP * 30) goal = [aim.x, aim.y];
            else { goal = null; hold = true; }
          } else {
            const ob = pickObjective(u, o.tick, taken);
            if (ob) { goal = [ob.x, ob.y]; taken.add(ob); } else goal = centrePt;
          }
        } else if (u.kind === "artillery") {
          // (Not in this draft; kept so the logic survives a draft change.)
          const ob = pickObjective(u, o.tick, taken);
          const post = ob ? [ob.x, ob.y] : centrePt;
          goal = aim && aimDist < (spec.gun.minRange + FP * 6) ? [u.x + (u.x - aim.x), u.y + (u.y - aim.y)] : post;
        } else if (u.kind === "scout") {
          // Flanker: run the nearest unheld objective and CAP it. v2 flees
          // only at 4 tiles and never while inside an objective — a scout
          // that contests for 500 ticks is worth more than a live scout
          // that fled (see header).
          const insideObj = (globalThis.__objs || []).some(ob2 => dist(u.x, u.y, ob2.x, ob2.y) <= ob2.radius);
          if (aim && aimDist < FP * 4 && !insideObj) {
            const a = angleTo(aim.x, aim.y, u.x, u.y);
            goal = [u.x + Math.cos(a / FULL * 2 * Math.PI) * FP * 8, u.y + Math.sin(a / FULL * 2 * Math.PI) * FP * 8];
          } else {
            const ob = pickObjective(u, o.tick, taken);
            if (ob) { goal = [ob.x, ob.y]; taken.add(ob); } else goal = centrePt;
          }
        } else { // mbt, apc, engineer: fight for the objective, close to ~70% range
          const ob = pickObjective(u, o.tick, taken);
          if (ob) taken.add(ob);
          if (aim && aimDist < spec.gun.maxRange * 0.7) { goal = null; hold = true; }
          else if (aim) goal = [aim.x, aim.y];
          else if (ob) goal = [ob.x, ob.y];
          else goal = centrePt;
        }
      }

      // --- v2 lane discipline: a scout never screens a friendly gun. ---
      // In ranked losses friendly-in-lane was the dominant MBT fire
      // suppressor (194-2630 ticks/game per MBT). A scout not inside an
      // objective sidesteps perpendicular to the lane when it sits between a
      // friendly MBT/APC and its nearest contact (within 1.5 tiles of the
      // segment). It still heads for its assigned objective when possible.
      if (u.kind === "scout" && goal && !(globalThis.__objs || []).some(ob2 => dist(u.x, u.y, ob2.x, ob2.y) <= ob2.radius)) {
        for (const f of o.units) {
          if (f.id === u.id || (f.kind !== "mbt" && f.kind !== "apc") || f.hp <= 0) continue;
          const tgt = nearestContact(f.x, f.y, memory);
          if (!tgt) continue;
          const d = distPointSeg(u.x, u.y, f.x, f.y, tgt.x, tgt.y);
          const laneLen = dist(f.x, f.y, tgt.x, tgt.y);
          if (d < FP * 3 / 2 && dist(u.x, u.y, f.x, f.y) < laneLen) {
            const dx = tgt.x - f.x, dy = tgt.y - f.y;
            const len = Math.hypot(dx, dy) || FP;
            const px = -dy / len * FP * 4, py = dx / len * FP * 4;
            const c1x = u.x + px, c1y = u.y + py, c2x = u.x - px, c2y = u.y - py;
            const gx = goal[0], gy = goal[1];
            const pick = (dist(c1x, c1y, gx, gy) <= dist(c2x, c2y, gx, gy)) ? [c1x, c1y] : [c2x, c2y];
            goal = [Math.round(pick[0]), Math.round(pick[1])];
            break;
          }
        }
      }

      // --- movement orders ---
      if (o.canMove && goal && !hold) {
        if (isAir) {
          const want = angleTo(u.x, u.y, goal[0], goal[1]);
          const d = angDiff(u.heading, want);
          order.steer = clamp(Math.round((d / spec.turnRate) * FP), -FP, FP);
          order.throttle = Math.abs(d) > 512 ? Math.round(FP * 0.2) : FP;
        } else {
          const nav = nextWaypoint(u, goal[0], goal[1]);
          const slow = u.kind === "mbt" && aim && aimDist < FP * 14;
          Object.assign(order, driveGround(u, spec, nav.wp[0], nav.wp[1], slow));
        }
      } else if (hold) {
        order.throttle = 0; // halted = no move dispersion when the gun fires
      }

      // --- weapons ---
      if (aim && aimFresh) {
        // Lead the target: shell flight time = distance / shell speed.
        const flight = spec.gun.shellSpeed ? Math.max(1, Math.round(aimDist / Math.max(1, spec.gun.shellSpeed))) : 1;
        const px = aim.x + Math.round((aim.speed || 0) * flight * Math.cos((aim.heading || 0) / FULL * 2 * Math.PI));
        const py = aim.y + Math.round((aim.speed || 0) * flight * Math.sin((aim.heading || 0) / FULL * 2 * Math.PI));

        if (u.kind === "missile") {
          // Lock every tick; fire only once locked.
          order.target = aim.id;
          order.aimAt = [px, py];
          if (u.lockTicks >= (spec.gun.lockTicks || 50) && u.reload === 0 && u.ammo !== 0
              && aimDist >= spec.gun.minRange && aimDist <= spec.gun.maxRange) order.fire = true;
        } else if (spec.gun.mode === "direct") {
          if (aimDist <= spec.gun.maxRange) {
            // Do not shoot through a friendly hull (S3 friendly fire).
            if (!friendlyInLane(u, px, py, friendlies)) {
              order.aimAt = [px, py];
              const aimed = Math.abs(angDiff(u.turret, angleTo(u.x, u.y, px, py))) <= spec.gun.aimTolerance;
              if (u.reload === 0 && aimed && u.ammo !== 0) order.fire = true;
            } else {
              order.aimAt = [px, py];
            }
          }
        } else if (spec.gun.mode === "indirect") {
          if (u.reload === 0 && u.ammo !== 0 && aimDist >= spec.gun.minRange && aimDist <= spec.gun.maxRange) {
            order.fire = [px, py];
          }
        } else if (spec.gun.mode === "none" && spec.secondary && aimDist <= spec.secondary.maxRange && u.reload2 === 0) {
          // Engineer MG fires straight ahead: aim by steering the hull.
          const want = angleTo(u.x, u.y, px, py);
          const d = angDiff(u.heading, want);
          if (Math.abs(d) <= spec.secondary.aimTolerance) order.fire = true;
          else { order.steer = clamp(Math.round((d / spec.turnRate) * FP), -FP, FP); order.throttle = 0; }
        }
      } else if (aim && u.kind === "missile") {
        // Keep the lock alive on a remembered target while it is still fresh.
        if (o.tick - (aim.tick ?? o.tick) < 100) order.target = aim.id;
      }
      orders.push(order);
    }
    return { units: orders };
  },
};
