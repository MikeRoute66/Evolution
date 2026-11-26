"use strict";

const $ = (s) => document.querySelector(s);
const $$ = (s) => [...document.querySelectorAll(s)];
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const rand = (n = 1) => (Math.random() * 2 - 1) * n;
const deep = (v) => JSON.parse(JSON.stringify(v));

const world = $("#world");
const ctx = world.getContext("2d");
const brainCanvas = $("#brainCanvas");
const btx = brainCanvas.getContext("2d");
let W = 800, H = 600, dpr = 1;
const FIXED_STEP = 1000 / 120;
const STEP_RATIO = FIXED_STEP / (1000 / 60);
const GRAVITY_SCALE = STEP_RATIO * STEP_RATIO;
const FIXED_DRAG = Math.pow(.993, STEP_RATIO);
const GRAVITY = .34 * GRAVITY_SCALE;
const STEP_SECONDS = FIXED_STEP / 1000;
const AIR_DENSITY = 1.225;
const WING_CHORD = .2; // meters
const FLOOR_VELOCITY_RETENTION = Math.pow(.82, STEP_RATIO);
const MUSCLE_MAX_FORCE = 1.2;
const DISTANCE_UNIT = 65;
const STAIR_WIDTH = 116;
const STAIR_HEIGHT = 28;
const STAIR_COUNT = 14;
const BONE_COLLISION_RADIUS = 3;
const BONE_COLLISION_SPACING = 6;
const FOREGROUND_BASE_BUDGET_MS = 7;
const FOREGROUND_MAX_BUDGET_MS = 24;
const BACKGROUND_BASE_BUDGET_MS = 12;
const BACKGROUND_MAX_BUDGET_MS = 30;
const MAX_CLOCK_GAP_MS = 250;
const MAX_SIMULATION_BACKLOG_MS = FIXED_STEP * 240;
let physicsAccumulator = 0, renderAlpha = 1;
let nextLinkId = 1;

const inputNames = ["CLOCK SIN", "CLOCK COS", "TILT", "HEIGHT", "X SPEED", "Y SPEED"];
function positiveIntegerValue(selector, fallback, maximum) {
  const input = $(selector), parsed = Math.floor(Number(input.value));
  const value = Number.isFinite(parsed) ? clamp(parsed, 1, maximum) : fallback;
  input.value = value; return value;
}
const populationSize = () => positiveIntegerValue("#population", 12, 500);
const generationSeconds = () => positiveIntegerValue("#genTime", 4, 3600);
const state = {
  tab: "build", editor: "body", tool: "select", view: "body", display: "focus", running: false, evolving: false,
  task: "run", elapsed: 0, generation: 0, best: 0, fitness: 0,
  body: { points: [], links: [] }, initial: [], selected: null, linkStart: null,
  brain: null, activations: { inputs: [], hidden: [], outputs: [] }, selectedConnection: null,
  population: [], simulations: [], ghostSimulations: [], scores: [], archive: [], taskProfiles: {}, historyIndex: -1, trail: [], cameraX: 0, cameraY: 0, cameraZoom: 1,
  furthestX: [], drag: null, message: "Drag joints to reshape the hopper."
};

function resizeCanvas(canvas, context, r) {
  dpr = window.devicePixelRatio || 1;
  canvas.width = Math.max(1, r.width * dpr);
  canvas.height = Math.max(1, r.height * dpr);
  context.setTransform(dpr, 0, 0, dpr, 0, 0);
  return r;
}
function resize() {
  const r = $(".workspace").getBoundingClientRect();
  resizeCanvas(world, ctx, r); resizeCanvas(brainCanvas, btx, r); W = r.width; H = r.height;
}
window.addEventListener("resize", resize);

function point(x, y, mass = 1) { return { x, y, px: x, py: y, lx: x, ly: y, mass, radius: 9 }; }
function center() {
  if (!state.body.points.length) return { x: 0, y: 0 };
  return state.body.points.reduce((a, p) => ({ x: a.x + p.x / state.body.points.length, y: a.y + p.y / state.body.points.length }), { x: 0, y: 0 });
}
function addBone(a, b) {
  if (a === b || state.body.links.some(l => l.type === "bone" && ((l.a === a && l.b === b) || (l.a === b && l.b === a)))) return null;
  const p = state.body.points[a], q = state.body.points[b];
  const bone = { id: `b${nextLinkId++}`, a, b, type: "bone", length: Math.hypot(q.x - p.x, q.y - p.y), stiffness: .9, wing: false };
  state.body.links.push(bone); snapshotBody(); return bone;
}
function boneById(id) { return state.body.links.find(l => l.type === "bone" && l.id === id); }
function boneMidpoint(bone, points) {
  const a = points[bone.a], b = points[bone.b];
  return a && b ? { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 } : null;
}
function linkEndpoints(link, points) {
  if (link.type === "bone") return points[link.a] && points[link.b] ? [points[link.a], points[link.b]] : null;
  const a = boneById(link.boneA), b = boneById(link.boneB), midpointA = a && boneMidpoint(a, points), midpointB = b && boneMidpoint(b, points);
  return midpointA && midpointB ? [midpointA, midpointB] : null;
}
function nextMuscleGroup() { return muscles().reduce((highest, muscle) => Math.max(highest, Number(muscle.group) || 0), 0) + 1; }
function addMuscle(boneA, boneB) {
  const idA = typeof boneA === "string" ? boneA : boneA?.id, idB = typeof boneB === "string" ? boneB : boneB?.id;
  if (!idA || !idB || idA === idB || state.body.links.some(l => l.type === "muscle" && ((l.boneA === idA && l.boneB === idB) || (l.boneA === idB && l.boneB === idA)))) return null;
  const muscle = { id: `m${nextLinkId++}`, boneA: idA, boneB: idB, type: "muscle", group: nextMuscleGroup() };
  const endpoints = linkEndpoints(muscle, state.body.points); if (!endpoints) return null;
  state.body.links.push(muscle); syncBrain(); snapshotBody(); return muscle;
}
function normalizeBody(body) {
  const normalized = deep(body), bones = normalized.links.filter(l => l.type === "bone"), usedIds = new Set(normalized.links.map(l => l.id).filter(Boolean));
  const freshId = prefix => { let id; do { id = `${prefix}${nextLinkId++}`; } while (usedIds.has(id)); usedIds.add(id); return id; };
  bones.forEach(bone => { if (!bone.id) bone.id = freshId("b"); });
  let highestGroup = 0;
  normalized.links.filter(l => l.type === "muscle").forEach(muscle => {
    if (!muscle.id) muscle.id = freshId("m");
    if (!muscle.boneA || !muscle.boneB) {
      const first = bones.find(b => b.a === muscle.a || b.b === muscle.a), second = bones.find(b => b.id !== first?.id && (b.a === muscle.b || b.b === muscle.b));
      muscle.boneA = first?.id; muscle.boneB = second?.id; delete muscle.a; delete muscle.b;
    }
    delete muscle.length; delete muscle.stiffness;
    muscle.group = Number.isInteger(Number(muscle.group)) && Number(muscle.group) > 0 ? Number(muscle.group) : highestGroup + 1;
    highestGroup = Math.max(highestGroup, muscle.group);
  });
  normalized.links = normalized.links.filter(l => l.type === "bone" || (bones.some(b => b.id === l.boneA) && bones.some(b => b.id === l.boneB)));
  normalized.links.forEach(link => { const match = /\d+$/.exec(link.id || ""); if (match) nextLinkId = Math.max(nextLinkId, Number(match[0]) + 1); });
  return normalized;
}
function muscles() { return state.body.links.filter(l => l.type === "muscle"); }
function randomBrain(outputs = muscles().length) {
  const hidden = 6;
  return {
    inputCount: inputNames.length, hiddenCount: hidden, outputCount: outputs,
    ih: Array.from({ length: hidden }, () => Array.from({ length: inputNames.length }, () => rand(1.3))),
    ho: Array.from({ length: outputs }, () => Array.from({ length: hidden }, () => rand(1.3))),
    hb: Array.from({ length: hidden }, () => rand(.5)), ob: Array.from({ length: outputs }, () => rand(.5))
  };
}
function syncBrain() {
  const count = muscles().length;
  if (!state.brain) state.brain = randomBrain(count);
  while (state.brain.ho.length < count) { state.brain.ho.push(Array.from({ length: state.brain.hiddenCount }, () => rand(1.2))); state.brain.ob.push(rand(.5)); }
  state.brain.ho.length = count; state.brain.ob.length = count; state.brain.outputCount = count;
}
function setHopper() {
  const y = Math.max(210, H - 235), x = Math.max(210, W * .32);
  state.body.points = [point(x - 35, y), point(x + 35, y), point(x, y - 58, 1.2), point(x - 82, y + 46), point(x + 82, y + 46)];
  state.body.links = [];
  addBone(0, 1); const leftBody = addBone(0, 2), rightBody = addBone(1, 2), leftLeg = addBone(0, 3), rightLeg = addBone(1, 4); addBone(3, 4);
  addMuscle(leftBody, leftLeg); addMuscle(rightBody, rightLeg);
  state.brain = randomBrain(2); resetLearning(); snapshotBody(); resetPhysics(); setMessage("Hopper loaded. Edit its body or inspect the brain.");
}
function randomCreature() {
  const x = W * .34, y = H - 210, n = 5 + Math.floor(Math.random() * 3);
  state.body.points = Array.from({ length: n }, (_, i) => point(x + Math.cos(i / n * Math.PI * 2) * (55 + Math.random() * 40), y + Math.sin(i / n * Math.PI * 2) * (35 + Math.random() * 45)));
  state.body.links = [];
  const bones = Array.from({ length: n }, (_, i) => addBone(i, (i + 1) % n));
  for (let i = 0; i < bones.length; i += 2) addMuscle(bones[i], bones[(i + 1) % bones.length]);
  if (n > 4) addBone(0, Math.floor(n / 2));
  state.brain = randomBrain(muscles().length); resetLearning(); snapshotBody(); resetPhysics(); setMessage("Random body generated with a new brain.");
}
function snapshotBody() { state.initial = state.body.points.map(p => ({ x: p.x, y: p.y, mass: p.mass })); }
function resetPhysics() {
  state.body.points.forEach((p, i) => { const q = state.initial[i]; if (!q) return; Object.assign(p, { x: q.x, y: q.y, px: q.x, py: q.y, lx: q.x, ly: q.y }); });
  placeAboveTerrain(state.body.points);
  physicsAccumulator = 0; renderAlpha = 1;
  state.elapsed = 0; state.fitness = 0; state.trail = []; state.cameraX = 0; state.cameraY = 0; state.cameraZoom = 1;
  state.runStart = center(); state.maxHeight = 0; state.furthestX = state.body.points.map(p => p.x);
}
function saveTaskProgress() {
  if (!state.brain) return;
  state.taskProfiles[state.task] = { brain: deep(state.brain), generation: state.generation, best: state.best, archive: deep(state.archive) };
}
function restoreTaskProgress(task) {
  const profile = state.taskProfiles[task];
  state.task = task;
  state.brain = profile?.brain ? deep(profile.brain) : randomBrain(muscles().length);
  state.generation = profile?.generation || 0;
  state.best = profile?.best || 0;
  state.archive = deep(profile?.archive || []);
  state.population = []; state.simulations = []; state.ghostSimulations = []; state.scores = []; state.historyIndex = -1;
  syncBrain(); resetPhysics();
  if (!profile) saveTaskProgress();
}
function resetLearning() {
  state.generation = 0; state.best = 0; state.population = []; state.simulations = []; state.ghostSimulations = []; state.scores = []; state.archive = []; state.taskProfiles = {}; state.historyIndex = -1;
  saveTaskProgress();
}
function setMessage(text) { state.message = text; }

function brainForward(t) {
  const c = center(), start = state.runStart || c;
  let vx = 0, vy = 0;
  state.body.points.forEach(p => { vx += p.x - p.px; vy += p.y - p.py; });
  const firstBone = state.body.links.find(l => l.type === "bone");
  let tilt = 0;
  if (firstBone) { const a = state.body.points[firstBone.a], b = state.body.points[firstBone.b]; tilt = Math.sin(Math.atan2(b.y - a.y, b.x - a.x)); }
  const inputs = [Math.sin(t * .004), Math.cos(t * .004), tilt, clamp((H - 74 - c.y) / 150, -1, 1), clamp(vx / 8, -1, 1), clamp(vy / 8, -1, 1)];
  const hidden = state.brain.ih.map((row, i) => Math.tanh(row.reduce((s, w, j) => s + w * inputs[j], state.brain.hb[i])));
  const rawOutputs = state.brain.ho.map((row, i) => Math.tanh(row.reduce((s, w, j) => s + w * hidden[j], state.brain.ob[i])));
  const muscleList = muscles();
  const outputs = rawOutputs.map((value, i) => {
    const leader = muscleList.findIndex(m => m.group === muscleList[i].group);
    return leader >= 0 ? rawOutputs[leader] : value;
  });
  state.activations = { inputs, hidden, outputs };
  return outputs;
}

function groundAt(x) {
  if (state.task !== "climb") return H - 70;
  const level = clamp(Math.floor((x - W * .48) / STAIR_WIDTH), 0, STAIR_COUNT - 1);
  return H - 70 - level * STAIR_HEIGHT;
}
function resolveTerrainCollision(p) {
  let collided = false;
  if (state.task === "climb") {
    const start = W * .48;
    const firstRiser = Math.max(1, Math.floor((Math.min(p.x, p.px) - p.radius - start) / STAIR_WIDTH));
    const lastRiser = Math.min(STAIR_COUNT - 1, Math.ceil((Math.max(p.x, p.px) + p.radius - start) / STAIR_WIDTH));
    for (let level = firstRiser; level <= lastRiser; level++) {
      const riserX = start + level * STAIR_WIDTH;
      const upperTop = H - 70 - level * STAIR_HEIGHT;
      const lowerTop = upperTop + STAIR_HEIGHT;
      const overlapsRiser = p.y + p.radius > upperTop && p.y - p.radius < lowerTop;
      const touchesRiser = p.x + p.radius > riserX && p.x - p.radius < riserX;
      const crossedRiser = p.px + p.radius <= riserX && p.x + p.radius > riserX;
      if (!overlapsRiser || (!touchesRiser && !crossedRiser)) continue;
      p.x = riserX - p.radius; p.px = p.x; collided = true;
      break;
    }
  }
  const ground = groundAt(p.x);
  if (p.y + p.radius > ground) { p.y = ground - p.radius; p.py = p.y; collided = true; }
  return collided;
}
function terrainContacts(p, tolerance = .8) {
  const ground = groundAt(p.x), grounded = Math.abs(p.y + p.radius - ground) <= tolerance;
  let riserLevel = null;
  if (state.task === "climb") {
    const start = W * .48;
    const candidate = Math.round((p.x + p.radius - start) / STAIR_WIDTH);
    if (candidate >= 1 && candidate < STAIR_COUNT) {
      const riserX = start + candidate * STAIR_WIDTH;
      const upperTop = H - 70 - candidate * STAIR_HEIGHT, lowerTop = upperTop + STAIR_HEIGHT;
      if (Math.abs(p.x + p.radius - riserX) <= tolerance && p.y + p.radius > upperTop && p.y - p.radius < lowerTop) riserLevel = candidate;
    }
  }
  const groundLevel = grounded ? (state.task === "climb" ? Math.round((H - 70 - ground) / STAIR_HEIGHT) : 0) : null;
  return { groundLevel, riserLevel };
}
function retainedTangentVelocity(velocity) {
  return Math.abs(velocity) < .025 ? 0 : velocity * FLOOR_VELOCITY_RETENTION;
}
function placeAboveTerrain(points) {
  const penetration = points.reduce((deepest, p) => Math.max(deepest, p.y + p.radius - groundAt(p.x)), 0);
  if (penetration <= 0) return;
  points.forEach(p => { p.y -= penetration; p.py -= penetration; p.ly -= penetration; });
}
function resolveBoneTerrainCollision(link, points) {
  const a = points[link.a], b = points[link.b];
  const length = Math.hypot(b.x - a.x, b.y - a.y);
  const sampleCount = Math.min(96, Math.max(2, Math.ceil(length / BONE_COLLISION_SPACING)));
  let deepest = null;
  for (let i = 1; i < sampleCount; i++) {
    const t = i / sampleCount, oneMinusT = 1 - t;
    const sample = {
      x: a.x * oneMinusT + b.x * t, y: a.y * oneMinusT + b.y * t,
      px: a.px * oneMinusT + b.px * t, py: a.py * oneMinusT + b.py * t,
      radius: BONE_COLLISION_RADIUS
    };
    const before = { x: sample.x, y: sample.y, px: sample.px, py: sample.py };
    if (!resolveTerrainCollision(sample)) continue;
    const correctionX = sample.x - before.x, correctionY = sample.y - before.y;
    const depth = correctionX * correctionX + correctionY * correctionY;
    if (!deepest || depth > deepest.depth) deepest = { t, oneMinusT, sample, before, depth };
  }
  if (!deepest) return false;
  const { t, oneMinusT, sample, before } = deepest;
    const inverseMassA = 1 / a.mass, inverseMassB = 1 / b.mass;
    const denominator = oneMinusT * oneMinusT * inverseMassA + t * t * inverseMassB;
    const weightA = oneMinusT * inverseMassA / denominator, weightB = t * inverseMassB / denominator;
    a.x += (sample.x - before.x) * weightA; a.y += (sample.y - before.y) * weightA;
    b.x += (sample.x - before.x) * weightB; b.y += (sample.y - before.y) * weightB;
    a.px += (sample.px - before.px) * weightA; a.py += (sample.py - before.py) * weightA;
    b.px += (sample.px - before.px) * weightB; b.py += (sample.py - before.py) * weightB;
  return true;
}
function applyBoneTerrainFriction(link, points) {
  const a = points[link.a], b = points[link.b], length = Math.hypot(b.x - a.x, b.y - a.y);
  const sampleCount = Math.min(96, Math.max(2, Math.ceil(length / BONE_COLLISION_SPACING)));
  const surfaces = new Map();
  for (let i = 1; i < sampleCount; i++) {
    const t = i / sampleCount, sample = { x: a.x * (1 - t) + b.x * t, y: a.y * (1 - t) + b.y * t, radius: BONE_COLLISION_RADIUS };
    const contacts = terrainContacts(sample);
    if (contacts.groundLevel !== null) { const key = `g${contacts.groundLevel}`, values = surfaces.get(key) || { axis: "x", samples: [] }; values.samples.push(t); surfaces.set(key, values); }
    if (contacts.riserLevel !== null) { const key = `r${contacts.riserLevel}`, values = surfaces.get(key) || { axis: "y", samples: [] }; values.samples.push(t); surfaces.set(key, values); }
  }
  surfaces.forEach(({ axis, samples }) => {
    const t = samples.reduce((sum, value) => sum + value, 0) / samples.length, oneMinusT = 1 - t;
    const inverseMassA = 1 / a.mass, inverseMassB = 1 / b.mass;
    const denominator = oneMinusT * oneMinusT * inverseMassA + t * t * inverseMassB;
    const weightA = oneMinusT * inverseMassA / denominator, weightB = t * inverseMassB / denominator;
    const position = axis === "x" ? a.x * oneMinusT + b.x * t : a.y * oneMinusT + b.y * t;
    const previous = axis === "x" ? a.px * oneMinusT + b.px * t : a.py * oneMinusT + b.py * t;
    const velocity = position - previous, previousCorrection = velocity - retainedTangentVelocity(velocity);
    if (axis === "x") { a.px += previousCorrection * weightA; b.px += previousCorrection * weightB; }
    else { a.py += previousCorrection * weightA; b.py += previousCorrection * weightB; }
  });
}
function applyTerrainFriction(points) {
  points.forEach(p => {
    const contacts = terrainContacts(p);
    if (contacts.groundLevel !== null) p.px = p.x - retainedTangentVelocity(p.x - p.px);
    if (contacts.riserLevel !== null) p.py = p.y - retainedTangentVelocity(p.y - p.py);
  });
}
function solveBoneConstraint(link, points, preserveVelocity = false) {
  const a = points[link.a], b = points[link.b], dx = b.x - a.x, dy = b.y - a.y, distance = Math.hypot(dx, dy) || 1;
  const inverseMassA = 1 / a.mass, inverseMassB = 1 / b.mass;
  const correction = (distance - link.length) / distance * link.stiffness / (inverseMassA + inverseMassB);
  const correctionAX = dx * correction * inverseMassA, correctionAY = dy * correction * inverseMassA;
  const correctionBX = -dx * correction * inverseMassB, correctionBY = -dy * correction * inverseMassB;
  a.x += correctionAX; a.y += correctionAY;
  b.x += correctionBX; b.y += correctionBY;
  if (preserveVelocity) {
    a.px += correctionAX; a.py += correctionAY;
    b.px += correctionBX; b.py += correctionBY;
  }
}
function solveTerrainConstraints(points) {
  let hadGroundContact = false, constrainedBones = new Set();
  for (let pass = 0; pass < 7; pass++) {
    state.body.links.forEach(link => { if (link.type === "bone") solveBoneConstraint(link, points, constrainedBones.has(link.id)); });
    const nextConstrainedBones = new Set();
    state.body.links.forEach(link => {
      if (link.type === "bone" && resolveBoneTerrainCollision(link, points)) {
        hadGroundContact = true; nextConstrainedBones.add(link.id);
      }
    });
    points.forEach((p, pointIndex) => {
      if (!resolveTerrainCollision(p)) return;
      hadGroundContact = true;
      state.body.links.forEach(link => { if (link.type === "bone" && (link.a === pointIndex || link.b === pointIndex)) nextConstrainedBones.add(link.id); });
    });
    constrainedBones = nextConstrainedBones;
  }
  return hadGroundContact;
}
function applyMuscleForce(link, points, muscleOutput) {
  const boneA = boneById(link.boneA), boneB = boneById(link.boneB); if (!boneA || !boneB) return;
  const midpointA = boneMidpoint(boneA, points), midpointB = boneMidpoint(boneB, points);
  const dx = midpointB.x - midpointA.x, dy = midpointB.y - midpointA.y, distance = Math.hypot(dx, dy) || 1;
  const force = -clamp(muscleOutput, -1, 1) * MUSCLE_MAX_FORCE;
  const gradients = new Map();
  [boneA.a, boneA.b].forEach(index => gradients.set(index, (gradients.get(index) || 0) + .5));
  [boneB.a, boneB.b].forEach(index => gradients.set(index, (gradients.get(index) || 0) - .5));
  gradients.forEach((gradient, index) => {
    const p = points[index], acceleration = force * gradient / p.mass;
    p.x += dx / distance * acceleration; p.y += dy / distance * acceleration;
  });
}
function angularMomentum(points) {
  const totalMass = points.reduce((sum, p) => sum + p.mass, 0);
  if (!totalMass) return 0;
  const cx = points.reduce((sum, p) => sum + p.x * p.mass, 0) / totalMass;
  const cy = points.reduce((sum, p) => sum + p.y * p.mass, 0) / totalMass;
  return points.reduce((sum, p) => {
    const vx = p.x - p.px, vy = p.y - p.py;
    return sum + p.mass * ((p.x - cx) * vy - (p.y - cy) * vx);
  }, 0);
}
function conserveAngularMomentum(points, targetMomentum) {
  const totalMass = points.reduce((sum, p) => sum + p.mass, 0);
  if (!totalMass) return;
  const cx = points.reduce((sum, p) => sum + p.x * p.mass, 0) / totalMass;
  const cy = points.reduce((sum, p) => sum + p.y * p.mass, 0) / totalMass;
  const inertia = points.reduce((sum, p) => sum + p.mass * ((p.x - cx) ** 2 + (p.y - cy) ** 2), 0);
  if (inertia < 1e-8) return;
  const angularVelocityCorrection = (targetMomentum - angularMomentum(points)) / inertia;
  points.forEach(p => {
    p.px += angularVelocityCorrection * (p.y - cy);
    p.py -= angularVelocityCorrection * (p.x - cx);
  });
}
function integrateMotion(points) {
  let airDisplacement;
  for (const link of state.body.links) {
    if (link.type !== "bone" || !link.wing) continue;
    const a = points[link.a], b = points[link.b];
    const dx = b.x - a.x, dy = b.y - a.y, length = Math.hypot(dx, dy);
    if (!length) continue;
    const tx = dx / length, ty = dy / length;
    const halfArea = length / DISTANCE_UNIT * WING_CHORD / 2;
    const ax = a.x - a.px, ay = a.y - a.py, bx = b.x - b.px, by = b.y - b.py;
    airDisplacement ??= [];
    const forceA = airDisplacement[link.a] ??= { x: 0, y: 0 };
    const forceB = airDisplacement[link.b] ??= { x: 0, y: 0 };
    // Sample each half of the wing so rotation creates local airflow and torque.
    for (let t = .25; t < 1; t += .5) {
      const vx = (ax * (1 - t) + bx * t) / (DISTANCE_UNIT * STEP_SECONDS);
      const vy = (ay * (1 - t) + by * t) / (DISTANCE_UNIT * STEP_SECONDS);
      const speed = Math.hypot(vx, vy);
      if (!speed) continue;
      const ux = vx / speed, uy = vy / speed;
      const along = ux * tx + uy * ty, across = uy * tx - ux * ty;
      const lift = 2 * along * across;
      const drag = .05 + 1.5 * across * across;
      const dynamicForce = .5 * AIR_DENSITY * speed * speed * halfArea;
      // Limit each sample?s impulse for stability at extreme speeds.
      const inverseMass = (1 - t) ** 2 / a.mass + t ** 2 / b.mass;
      const magnitude = Math.min(dynamicForce, .25 * speed / (STEP_SECONDS * inverseMass * Math.hypot(lift, drag)));
      const displacement = magnitude * STEP_SECONDS ** 2 * DISTANCE_UNIT;
      const fx = displacement * (uy * lift - ux * drag);
      const fy = displacement * (-ux * lift - uy * drag);
      forceA.x += fx * (1 - t); forceA.y += fy * (1 - t);
      forceB.x += fx * t; forceB.y += fy * t;
    }
  }
  points.forEach((p, i) => {
    p.lx = p.x; p.ly = p.y;
    const vx = (p.x - p.px) * FIXED_DRAG, vy = (p.y - p.py) * FIXED_DRAG;
    const air = airDisplacement?.[i];
    p.px = p.x; p.py = p.y;
    p.x += vx + (air ? air.x / p.mass : 0);
    p.y += vy + GRAVITY + (air ? air.y / p.mass : 0);
  });
}
function physicsStep(dt) {
  if (!state.body.points.length) return;
  state.elapsed += dt;
  const outputs = brainForward(state.elapsed);
  integrateMotion(state.body.points);
  const airborneMomentum = angularMomentum(state.body.points);
  muscles().forEach((muscle, index) => applyMuscleForce(muscle, state.body.points, outputs[index] || 0));
  const hadGroundContact = solveTerrainConstraints(state.body.points);
  if (!hadGroundContact) conserveAngularMomentum(state.body.points, airborneMomentum);
  state.body.links.forEach(link => {
    if (link.type === "bone") applyBoneTerrainFriction(link, state.body.points);
  });
  applyTerrainFriction(state.body.points);
  const c = center();
  state.maxHeight = Math.max(state.maxHeight, verticalProgress(c, state.runStart));
  const climbProgress = state.task === "climb" ? climbForwardProgress(state.body.points, state.initial, state.furthestX) : 0;
  state.fitness = state.task === "climb" ? climbProgress / DISTANCE_UNIT / Math.max(state.elapsed / 1000, FIXED_STEP / 1000) : fitnessRate(c, state.runStart, state.maxHeight, state.elapsed);
  if (state.trail.length === 0 || Math.hypot(c.x - state.trail.at(-1).x, c.y - state.trail.at(-1).y) > 7) state.trail.push({ x: c.x, y: c.y });
  if (state.trail.length > 180) state.trail.shift();
}

function genomeFromBrain(brain = state.brain) { return deep(brain); }
function mutate(brain, rate) {
  const b = deep(brain), mutateValue = v => Math.random() < rate ? clamp(v + rand(.65), -3, 3) : v;
  b.ih = b.ih.map(r => r.map(mutateValue)); b.ho = b.ho.map(r => r.map(mutateValue)); b.hb = b.hb.map(mutateValue); b.ob = b.ob.map(mutateValue); return b;
}
function crossover(a, b) {
  const child = deep(a);
  child.ih = child.ih.map((r, i) => r.map((v, j) => Math.random() < .5 ? v : b.ih[i][j]));
  child.ho = child.ho.map((r, i) => r.map((v, j) => Math.random() < .5 ? v : b.ho[i][j]));
  child.hb = child.hb.map((v, i) => Math.random() < .5 ? v : b.hb[i]); child.ob = child.ob.map((v, i) => Math.random() < .5 ? v : b.ob[i]); return child;
}
function centerOf(points) {
  return points.reduce((a, p) => ({ x: a.x + p.x / points.length, y: a.y + p.y / points.length }), { x: 0, y: 0 });
}
function verticalProgress(current, start) {
  return Math.max(0, state.task === "jump" ? groundAt(current.x) - current.y : start.y - current.y);
}
function fitnessRate(current, start, maxHeight, elapsedMs) {
  const forward = Math.max(0, current.x - start.x), upward = Math.max(0, maxHeight);
  if (state.task === "jump") return upward / DISTANCE_UNIT;
  let progress = forward;
  if (state.task === "fly") progress = Math.hypot(forward, upward);
  return progress / DISTANCE_UNIT / Math.max(elapsedMs / 1000, FIXED_STEP / 1000);
}
function fitnessUnit(task = state.task) { return task === "jump" ? "m" : "m/s"; }
function climbForwardProgress(points, origins, furthestX) {
  points.forEach((p, index) => { furthestX[index] = Math.max(furthestX[index] ?? origins[index].x, p.x); });
  return furthestX.reduce((sum, x, index) => sum + Math.max(0, x - origins[index].x), 0) / Math.max(1, points.length);
}
function createSimulation(brain, index) {
  const points = state.initial.map(p => ({ ...point(p.x, p.y, p.mass), radius: 9 }));
  placeAboveTerrain(points);
  return { index, brain: deep(brain), points, start: centerOf(points), maxHeight: 0, fitness: 0, furthestX: points.map(p => p.x), activations: { inputs: [], hidden: [], outputs: [] } };
}
function resetPopulationSimulations(resetClock = true) {
  state.simulations = state.population.map((brain, index) => createSimulation(brain, index));
  state.ghostSimulations = state.archive.slice(-4).map(entry => ({ ...createSimulation(entry.brain, -1), generation: entry.generation }));
  state.elapsed = 0; state.cameraX = 0; state.cameraY = 0; state.cameraZoom = 1; state.trail = [];
  if (resetClock) { physicsAccumulator = 0; renderAlpha = 1; }
}
function forwardSimulation(sim, t) {
  const c = centerOf(sim.points); let vx = 0, vy = 0;
  sim.points.forEach(p => { vx += p.x - p.px; vy += p.y - p.py; });
  const firstBone = state.body.links.find(l => l.type === "bone"); let tilt = 0;
  if (firstBone) { const a = sim.points[firstBone.a], b = sim.points[firstBone.b]; tilt = Math.sin(Math.atan2(b.y - a.y, b.x - a.x)); }
  const inputs = [Math.sin(t * .004), Math.cos(t * .004), tilt, clamp((H - 74 - c.y) / 150, -1, 1), clamp(vx / 8, -1, 1), clamp(vy / 8, -1, 1)];
  const hidden = sim.brain.ih.map((row, i) => Math.tanh(row.reduce((sum, weight, j) => sum + weight * inputs[j], sim.brain.hb[i])));
  const raw = sim.brain.ho.map((row, i) => Math.tanh(row.reduce((sum, weight, j) => sum + weight * hidden[j], sim.brain.ob[i])));
  const muscleList = muscles(), outputs = raw.map((value, i) => { const leader = muscleList.findIndex(m => m.group === muscleList[i].group); return leader >= 0 ? raw[leader] : value; });
  sim.activations = { inputs, hidden, outputs }; return outputs;
}
function stepSimulation(sim, dt) {
  const outputs = forwardSimulation(sim, state.elapsed);
  integrateMotion(sim.points);
  const airborneMomentum = angularMomentum(sim.points);
  muscles().forEach((muscle, index) => applyMuscleForce(muscle, sim.points, outputs[index] || 0));
  const hadGroundContact = solveTerrainConstraints(sim.points);
  if (!hadGroundContact) conserveAngularMomentum(sim.points, airborneMomentum);
  state.body.links.forEach(link => {
    if (link.type === "bone") applyBoneTerrainFriction(link, sim.points);
  });
  applyTerrainFriction(sim.points);
  const c = centerOf(sim.points); sim.maxHeight = Math.max(sim.maxHeight, verticalProgress(c, sim.start));
  const climbProgress = state.task === "climb" ? climbForwardProgress(sim.points, state.initial, sim.furthestX) : 0;
  sim.fitness = state.task === "climb" ? climbProgress / DISTANCE_UNIT / Math.max(state.elapsed / 1000, FIXED_STEP / 1000) : fitnessRate(c, sim.start, sim.maxHeight, state.elapsed);
}
function finishParallelGeneration() {
  state.scores = state.simulations.map(sim => ({ score: sim.fitness, brain: deep(sim.brain), ghost: sim.points.map(p => ({ x: p.x, y: p.y })) })).sort((a, b) => b.score - a.score);
  const winner = state.scores[0]; state.generation++;
  state.archive.push({ generation: state.generation, fitness: winner.score, brain: deep(winner.brain), ghost: winner.ghost });
  if (state.archive.length > 80) state.archive.shift();
  state.brain = deep(winner.brain); state.best = Math.max(state.best, winner.score);
  saveTaskProgress();
  const evolvesBrain = $("#autoBrain").checked, rate = evolvesBrain ? Number($("#mutation").value) / 100 : 0, size = populationSize(), next = [];
  if ($("#elitism").checked) state.scores.slice(0, 2).forEach(s => next.push(deep(s.brain)));
  const pool = state.scores.slice(0, Math.max(2, Math.ceil(size * .35)));
  const immigrantStart = evolvesBrain ? size - Math.max(1, Math.floor(size * .1)) : size;
  while (next.length < immigrantStart) { const a = pool[Math.floor(Math.random() * pool.length)].brain, b = pool[Math.floor(Math.random() * pool.length)].brain; next.push(mutate(crossover(a, b), rate)); }
  while (next.length < size) next.push(randomBrain(muscles().length));
  state.population = next; resetPopulationSimulations(false);
  setMessage(`Generation ${state.generation} complete · best ${winner.score.toFixed(3)} ${fitnessUnit()} · training generation ${state.generation + 1}`);
}
function physicsStepPopulation(dt) {
  state.elapsed += dt;
  state.simulations.forEach(sim => stepSimulation(sim, dt));
  state.ghostSimulations.forEach(sim => stepSimulation(sim, dt));
  if (state.elapsed >= generationSeconds() * 1000) finishParallelGeneration();
}
function makePopulation() {
  const size = populationSize(), rate = $("#autoBrain").checked ? Number($("#mutation").value) / 100 : 0;
  state.population = Array.from({ length: size }, (_, i) => i === 0 ? genomeFromBrain() : mutate(state.brain, rate * 1.4));
  state.scores = []; state.brain = deep(state.population[0]); resetPopulationSimulations();
}
function startEvolution() {
  if (state.body.points.length < 2 || !muscles().length) { setMessage("A creature needs at least two joints and one muscle."); return; }
  if (state.tab !== "evolve") switchTab("evolve");
  syncBrain(); makePopulation(); state.evolving = true; state.running = true; state.display = "population"; setStatus("EVOLUTION RUNNING");
  $$("[data-display]").forEach(b => b.classList.toggle("active", b.dataset.display === state.display));
  $("#playPause").textContent = "Ⅱ PAUSE";
  setMessage(`Generation ${String(state.generation + 1).padStart(3, "0")} started. Simulating ${state.population.length} brains together.`);
}
function switchTask(task) {
  if (task === state.task) return;
  const wasEvolving = state.evolving, wasRunning = state.running;
  saveTaskProgress();
  restoreTaskProgress(task);
  if (wasEvolving) {
    makePopulation(); state.evolving = true; state.running = wasRunning;
    setStatus(wasRunning ? "EVOLUTION RUNNING" : "PAUSED");
    setMessage(`${task.toUpperCase()} profile loaded. Training generation ${state.generation + 1}.`);
  } else {
    state.evolving = false; state.running = wasRunning;
    setStatus(wasRunning ? "SIMULATION RUNNING" : "EVOLVE MODE");
    setMessage(`${task.toUpperCase()} profile loaded at generation ${state.generation}.`);
  }
  refreshHistoryLabel();
}

function renderPosition(p) {
  const previousX = Number.isFinite(p.lx) ? p.lx : p.x, previousY = Number.isFinite(p.ly) ? p.ly : p.y;
  return { x: previousX + (p.x - previousX) * renderAlpha, y: previousY + (p.y - previousY) * renderAlpha };
}
function worldToScreen(p) {
  const { x, y } = renderPosition(p);
  return { x: (x - state.cameraX) * state.cameraZoom, y: (y - state.cameraY) * state.cameraZoom };
}
function drawEnvironment() {
  const grad = ctx.createLinearGradient(0, 0, 0, H); grad.addColorStop(0, "#111c25"); grad.addColorStop(1, "#0b131a"); ctx.fillStyle = grad; ctx.fillRect(0, 0, W, H);
  const originX = state.evolving && state.simulations.length ? state.simulations[0].start.x : state.runStart?.x || 0;
  const zoom = state.cameraZoom;
  const baselineY = (H - 70 - state.cameraY) * zoom;
  const tickStride = Math.max(1, Math.ceil(42 / (DISTANCE_UNIT * zoom)));
  const tickUnit = DISTANCE_UNIT * tickStride, halfUnit = tickUnit / 2;
  const firstMinor = Math.floor((state.cameraX - originX) / halfUnit) - 1;
  const lastMinor = Math.ceil((state.cameraX + W / zoom - originX) / halfUnit) + 1;
  for (let i = firstMinor; i <= lastMinor; i++) {
    const x = (originX + i * halfUnit - state.cameraX) * zoom, major = i % 2 === 0;
    ctx.strokeStyle = major ? "#29404d" : "#1b2b35"; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, clamp(baselineY, 0, H)); ctx.stroke();
  }
  const firstHeightMinor = Math.max(1, Math.floor((baselineY - H) / (halfUnit * zoom)) - 1);
  const lastHeightMinor = Math.ceil(baselineY / (halfUnit * zoom)) + 1;
  for (let i = firstHeightMinor; i <= lastHeightMinor; i++) {
    const y = baselineY - i * halfUnit * zoom, major = i % 2 === 0;
    if (y < 0 || y > H) continue;
    ctx.strokeStyle = major ? "#29404d" : "#1b2b35"; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(W, y); ctx.stroke();
  }
  if (state.task === "climb") {
    ctx.fillStyle = "#070b0e"; const start = (W * .48 - state.cameraX) * zoom;
    ctx.beginPath(); ctx.moveTo(-5, H + 100); ctx.lineTo(-5, baselineY); ctx.lineTo(start, baselineY);
    for (let i = 0; i < STAIR_COUNT; i++) { ctx.lineTo(start + i * STAIR_WIDTH * zoom, baselineY - i * STAIR_HEIGHT * zoom); ctx.lineTo(start + (i + 1) * STAIR_WIDTH * zoom, baselineY - i * STAIR_HEIGHT * zoom); }
    ctx.lineTo(W + 10, baselineY - (STAIR_COUNT - 1) * STAIR_HEIGHT * zoom); ctx.lineTo(W + 10, H + 100); ctx.fill();
  } else if (baselineY < H) { ctx.fillStyle = "#070b0e"; ctx.fillRect(0, Math.max(0, baselineY), W, H - Math.max(0, baselineY)); }
  if (state.task === "fly") { ctx.strokeStyle = "#5cd9e833"; for (let i = 0; i < 4; i++) { const y = (H - 150 - i * 78 - state.cameraY) * zoom; ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(W, y); ctx.stroke(); } }
  ctx.fillStyle = "#78909d"; ctx.font = "500 9px DM Mono"; ctx.textAlign = "center"; ctx.textBaseline = "bottom";
  const firstMajor = Math.floor((state.cameraX - originX) / tickUnit);
  const lastMajor = Math.ceil((state.cameraX + W / zoom - originX) / tickUnit);
  for (let i = firstMajor; i <= lastMajor; i++) {
    const x = (originX + i * tickUnit - state.cameraX) * zoom;
    if (x < -24 || x > W + 24) continue;
    ctx.fillText(i === 0 ? "0m" : `${i > 0 ? "+" : ""}${i * tickStride}m`, x, baselineY - 7);
  }
  ctx.textAlign = "left"; ctx.textBaseline = "middle";
  const tickHeight = tickUnit * zoom;
  const firstHeight = Math.max(1, Math.floor((baselineY - H) / tickHeight));
  const lastHeight = Math.ceil(baselineY / tickHeight);
  for (let i = firstHeight; i <= lastHeight; i++) {
    const y = baselineY - i * tickHeight;
    if (y > 8 && y < H - 8) ctx.fillText(`${i * tickStride}m`, 8, y);
  }
}
function drawGhosts() {
  if (!$("#showGhosts").checked) return;
  state.archive.slice(-4).forEach((g, n, arr) => { ctx.globalAlpha = .08 + n / arr.length * .12; ctx.strokeStyle = "#ff7657"; ctx.lineWidth = 4; state.body.links.forEach(l => { const endpoints = linkEndpoints(l, g.ghost); if (!endpoints) return; const a = worldToScreen(endpoints[0]), b = worldToScreen(endpoints[1]); ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke(); }); }); ctx.globalAlpha = 1;
}
function drawBody() {
  if ($("#showTrail").checked && state.trail.length > 1) { ctx.strokeStyle = "#ff765777"; ctx.lineWidth = 2; ctx.beginPath(); state.trail.forEach((p, i) => { const s = worldToScreen(p); i ? ctx.lineTo(s.x, s.y) : ctx.moveTo(s.x, s.y); }); ctx.stroke(); }
  drawGhosts(); let mi = 0;
  state.body.links.forEach((l, index) => {
    const endpoints = linkEndpoints(l, state.body.points); if (!endpoints) return; const a = worldToScreen(endpoints[0]), b = worldToScreen(endpoints[1]), output = l.type === "muscle" ? state.activations.outputs[mi++] || 0 : 0;
    if (l.wing && state.view !== "xray") { ctx.fillStyle = "#63d3df88"; ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.lineTo((a.x + b.x) / 2, (a.y + b.y) / 2 - 34); ctx.closePath(); ctx.fill(); }
    ctx.lineCap = "round"; ctx.lineWidth = state.view === "xray" ? 3 : l.type === "muscle" ? 9 : 6;
    if (state.view === "activity" && l.type === "muscle") ctx.strokeStyle = output > 0 ? `rgb(255,${120 - output * 70},64)` : `rgb(80,${190 - output * 30},220)`;
    else ctx.strokeStyle = l.type === "muscle" ? "#c9f45b" : l.wing ? "#5cd9e8" : "#dbe5e3";
    ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    if (l.type === "muscle") [a, b].forEach(anchor => { ctx.fillStyle = "#c9f45b"; ctx.strokeStyle = "#0b1117"; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.arc(anchor.x, anchor.y, 4, 0, Math.PI * 2); ctx.fill(); ctx.stroke(); });
    if ((state.selected?.kind === "link" && state.selected.index === index) || (state.tool === "muscle" && state.linkStart === l.id)) { ctx.strokeStyle = "#fff"; ctx.lineWidth = 2; ctx.stroke(); }
  });
  state.body.points.forEach((p, i) => { const s = worldToScreen(p); ctx.beginPath(); ctx.arc(s.x, s.y, state.view === "xray" ? 6 : p.radius + p.mass * 2, 0, Math.PI * 2); ctx.fillStyle = state.selected?.kind === "point" && state.selected.index === i ? "#c9f45b" : "#ff7657"; ctx.fill(); ctx.strokeStyle = "#090d12"; ctx.lineWidth = 2; ctx.stroke(); if (state.view === "xray") { ctx.fillStyle = "#dbe5e3"; ctx.font = "9px DM Mono"; ctx.fillText(i, s.x + 9, s.y - 8); } });
}
function drawPopulationOverview(leader) {
  const palette = ["#ff7657", "#5cd9e8", "#c9f45b", "#ffbd5c", "#d590ff", "#7aa7ff"];
  state.simulations.forEach(sim => drawSimulationCreature(sim, palette[sim.index % palette.length], sim === leader ? .95 : .42, sim === leader));
}
function drawSimulationCreature(sim, color, alpha = 1, highlighted = false, ghost = false) {
  ctx.save(); ctx.globalAlpha = alpha; if (ghost) ctx.setLineDash([7, 6]); let muscleIndex = 0;
  state.body.links.forEach(l => {
    const endpoints = linkEndpoints(l, sim.points); if (!endpoints) return; const a = worldToScreen(endpoints[0]), b = worldToScreen(endpoints[1]);
    const output = l.type === "muscle" ? sim.activations.outputs[muscleIndex++] || 0 : 0;
    if (l.wing && state.view !== "xray") { ctx.fillStyle = color + "44"; ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.lineTo((a.x + b.x) / 2, (a.y + b.y) / 2 - 34); ctx.fill(); }
    ctx.lineCap = "round"; ctx.lineWidth = highlighted ? (l.type === "muscle" ? 7 : 5) : (l.type === "muscle" ? 5 : 3);
    if (state.view === "activity" && l.type === "muscle") ctx.strokeStyle = output > 0 ? "#ff7657" : "#5cd9e8";
    else ctx.strokeStyle = l.type === "muscle" ? color : l.wing ? "#5cd9e8" : "#d8e1df";
    ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
    if (l.type === "muscle" && !ghost) [a, b].forEach(anchor => { ctx.fillStyle = color; ctx.beginPath(); ctx.arc(anchor.x, anchor.y, 3, 0, Math.PI * 2); ctx.fill(); });
  });
  sim.points.forEach(p => { const s = worldToScreen(p); ctx.fillStyle = ghost ? "#0d151c" : color; ctx.strokeStyle = color; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(s.x, s.y, highlighted ? 7 : 5, 0, Math.PI * 2); ctx.fill(); if (ghost) ctx.stroke(); });
  const c = worldToScreen(centerOf(sim.points)); ctx.setLineDash([]); ctx.fillStyle = color; ctx.textAlign = "center";
  ctx.font = ghost ? "8px DM Mono" : "500 16px DM Mono";
  const label = sim.generation === undefined
    ? `#${String(sim.index + 1).padStart(2, "0")}`
    : `GEN ${String(sim.generation).padStart(3, "0")}`;
  ctx.fillText(label, c.x, c.y - 55);
  ctx.restore();
}
function drawEvolutionGhosts() {
  if (!$("#showGhosts").checked || !state.ghostSimulations.length) return;
  const colors = ["#526f7b", "#648895", "#77a2ae", "#8fb8c6"];
  state.ghostSimulations.forEach((sim, index, all) => drawSimulationCreature(sim, colors[index + colors.length - all.length], .22 + index / all.length * .24, false, true));
}
function updateCamera(mode, subject, frameSeconds) {
  if (mode === "fixed" || state.tab !== "evolve") {
    state.cameraX = 0; state.cameraY = 0; state.cameraZoom = 1;
    return;
  }
  const tracked = mode === "overview" && subject && state.display === "population"
    ? state.simulations : [subject || state.body];
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
  for (const creature of tracked) {
    for (const p of creature.points) {
      const { x, y } = renderPosition(p);
      minX = Math.min(minX, x); maxX = Math.max(maxX, x);
      minY = Math.min(minY, y); maxY = Math.max(maxY, y);
    }
  }
  if (!Number.isFinite(minX) || W <= 0 || H <= 0) return;

  const marginX = Math.min(48, W / 4), marginY = Math.min(48, H / 4);
  const zoom = Math.min(1, (W - 2 * marginX) / (maxX - minX), (H - 2 * marginY) / (maxY - minY));
  const blend = 1 - Math.exp(-6 * frameSeconds);
  state.cameraZoom = Math.min(zoom, state.cameraZoom + (zoom - state.cameraZoom) * blend);
  const scale = state.cameraZoom;
  const targetX = (minX + maxX) / 2 - W * (mode === "follow" ? .4 : .5) / scale;
  const targetY = (minY + maxY) / 2 - H / (2 * scale);
  state.cameraX = clamp(state.cameraX + (targetX - state.cameraX) * blend,
    maxX - (W - marginX) / scale, minX - marginX / scale);
  state.cameraY = clamp(state.cameraY + (targetY - state.cameraY) * blend,
    maxY - (H - marginY) / scale, minY - marginY / scale);
}
function drawWorld(frameSeconds) {
  ctx.clearRect(0, 0, W, H);
  const showPopulation = state.evolving && state.display === "population";
  const leader = showPopulation && state.simulations.length
    ? state.simulations.reduce((best, sim) => sim.fitness > best.fitness ? sim : best)
    : null;
  const previousWinner = state.evolving && !showPopulation ? state.ghostSimulations.at(-1) : null;
  updateCamera($("#cameraMode").value, leader || previousWinner, frameSeconds);
  drawEnvironment();
  if (!state.evolving) {
    drawBody();
  } else if (showPopulation) {
    drawEvolutionGhosts();
    drawPopulationOverview(leader);
  } else if (previousWinner) {
    drawSimulationCreature(previousWinner, "#c9f45b", 1, true);
  } else {
    ctx.fillStyle = "#d8e1df";
    ctx.font = "500 14px DM Mono";
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.fillText("Waiting for the first generation to finish", W / 2, H / 2);
  }
}

function brainLayout() {
  const h = brainCanvas.clientHeight, w = brainCanvas.clientWidth, layer = (count, x) => Array.from({ length: count }, (_, i) => ({ x, y: (i + 1) * h / (count + 1) }));
  return { inputs: layer(inputNames.length, 100), hidden: layer(state.brain.hiddenCount, w * .5), outputs: layer(Math.max(1, state.brain.outputCount), w - 100) };
}
function connectionList(layout) {
  const out = [];
  state.brain.ih.forEach((row, i) => row.forEach((weight, j) => out.push({ layer: "ih", i, j, weight, a: layout.inputs[j], b: layout.hidden[i] })));
  state.brain.ho.forEach((row, i) => row.forEach((weight, j) => out.push({ layer: "ho", i, j, weight, a: layout.hidden[j], b: layout.outputs[i] })));
  return out;
}
function drawBrain() {
  if (!state.brain) return; const w = brainCanvas.clientWidth, h = brainCanvas.clientHeight, L = brainLayout();
  btx.fillStyle = "#0d151c"; btx.fillRect(0, 0, w, h);
  btx.fillStyle = "#27364155"; for (let x = 0; x < w; x += 40) btx.fillRect(x, 0, 1, h);
  connectionList(L).forEach(c => { const selected = state.selectedConnection && c.layer === state.selectedConnection.layer && c.i === state.selectedConnection.i && c.j === state.selectedConnection.j; btx.strokeStyle = selected ? "#c9f45b" : c.weight >= 0 ? `rgba(255,118,87,${.15 + Math.abs(c.weight) * .22})` : `rgba(92,217,232,${.15 + Math.abs(c.weight) * .22})`; btx.lineWidth = selected ? 5 : 1 + Math.abs(c.weight) * 1.4; btx.beginPath(); btx.moveTo(c.a.x, c.a.y); btx.lineTo(c.b.x, c.b.y); btx.stroke(); });
  const drawLayer = (nodes, values, color, labels) => nodes.forEach((n, i) => { const val = values[i] || 0; btx.beginPath(); btx.arc(n.x, n.y, 13, 0, Math.PI * 2); btx.fillStyle = $("#showValues").checked ? (val >= 0 ? `rgb(255,${180 - val * 80},95)` : `rgb(80,${190 + val * 50},210)`) : color; btx.fill(); btx.strokeStyle = "#071016"; btx.lineWidth = 2; btx.stroke(); btx.fillStyle = "#b8c5cb"; btx.font = "9px DM Mono"; if (labels) btx.fillText(labels[i], n.x + (n.x < w / 2 ? 21 : -75), n.y + 3); });
  drawLayer(L.inputs, state.activations.inputs, "#5cd9e8", inputNames); drawLayer(L.hidden, state.activations.hidden, "#293944"); drawLayer(L.outputs, state.activations.outputs, "#c9f45b", muscles().map((m, i) => `MUSCLE ${i + 1}`));
  btx.fillStyle = "#72838e"; btx.font = "500 10px DM Mono"; btx.fillText("SENSORS", 65, 28); btx.fillText("HIDDEN LAYER", w * .5 - 42, 28); btx.fillText("MOTOR OUTPUTS", w - 135, 28);
}

function distanceToSegment(p, a, b) { const dx = b.x - a.x, dy = b.y - a.y, t = clamp(((p.x - a.x) * dx + (p.y - a.y) * dy) / (dx * dx + dy * dy || 1), 0, 1); return Math.hypot(p.x - (a.x + t * dx), p.y - (a.y + t * dy)); }
function hitTest(x, y) {
  const wx = x + state.cameraX, wy = y + state.cameraY;
  let pointIndex = -1, pd = 20; state.body.points.forEach((p, i) => { const d = Math.hypot(p.x - wx, p.y - wy); if (d < pd) { pd = d; pointIndex = i; } });
  if (pointIndex >= 0) return { kind: "point", index: pointIndex };
  let linkIndex = -1, ld = 12; state.body.links.forEach((l, i) => { const endpoints = linkEndpoints(l, state.body.points); if (!endpoints) return; const d = distanceToSegment({ x: wx, y: wy }, endpoints[0], endpoints[1]); if (d < ld) { ld = d; linkIndex = i; } });
  return linkIndex >= 0 ? { kind: "link", index: linkIndex } : null;
}
function hitTestBone(x, y) {
  const p = { x: x + state.cameraX, y: y + state.cameraY }; let index = -1, nearest = 14;
  state.body.links.forEach((link, i) => { if (link.type !== "bone") return; const endpoints = linkEndpoints(link, state.body.points), distance = distanceToSegment(p, endpoints[0], endpoints[1]); if (distance < nearest) { nearest = distance; index = i; } });
  return index >= 0 ? { kind: "link", index } : null;
}
function pointerPosition(e, canvas = world) { const r = canvas.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; }
world.addEventListener("pointerdown", e => {
  if (state.tab !== "build" || state.running) return; const p = pointerPosition(e), hit = hitTest(p.x, p.y);
  if (state.tool === "joint") { state.body.points.push(point(p.x + state.cameraX, p.y + state.cameraY)); snapshotBody(); selectPart({ kind: "point", index: state.body.points.length - 1 }); }
  else if (state.tool === "erase") { if (hit) deletePart(hit); }
  else if (state.tool === "bone" && hit?.kind === "point") { if (state.linkStart === null) { state.linkStart = hit.index; setMessage("Select the second joint for this bone."); } else { addBone(state.linkStart, hit.index); state.linkStart = null; setMessage("Bone connected between two joints."); } }
  else if (state.tool === "muscle") { const boneHit = hitTestBone(p.x, p.y); if (boneHit) { const bone = state.body.links[boneHit.index]; if (state.linkStart === null) { state.linkStart = bone.id; setMessage("First bone selected. Select a second bone."); } else { addMuscle(state.linkStart, bone.id); state.linkStart = null; setMessage("Muscle connected between the two bone midpoints."); } } }
  else if (hit) { selectPart(hit); if (hit.kind === "point") { state.drag = hit.index; world.setPointerCapture(e.pointerId); } }
});
world.addEventListener("pointermove", e => { if (state.drag === null) return; const p = pointerPosition(e), q = state.body.points[state.drag]; q.x = p.x + state.cameraX; q.y = p.y + state.cameraY; q.px = q.x; q.py = q.y; q.lx = q.x; q.ly = q.y; snapshotBody(); updateLinkLengths(); });
world.addEventListener("pointerup", () => { state.drag = null; });
function updateLinkLengths() { state.body.links.forEach(l => { if (l.type !== "bone") return; const endpoints = linkEndpoints(l, state.body.points); if (endpoints) l.length = Math.hypot(endpoints[1].x - endpoints[0].x, endpoints[1].y - endpoints[0].y); }); }
function deletePart(hit) {
  if (hit.kind === "link") {
    const link = state.body.links[hit.index];
    state.body.links = link.type === "bone" ? state.body.links.filter(l => l !== link && !(l.type === "muscle" && (l.boneA === link.id || l.boneB === link.id))) : state.body.links.filter(l => l !== link);
  } else {
    const removedBones = new Set(state.body.links.filter(l => l.type === "bone" && (l.a === hit.index || l.b === hit.index)).map(l => l.id));
    state.body.points.splice(hit.index, 1);
    state.body.links = state.body.links.filter(l => l.type === "bone" ? !removedBones.has(l.id) : !removedBones.has(l.boneA) && !removedBones.has(l.boneB)).map(l => l.type === "bone" ? { ...l, a: l.a > hit.index ? l.a - 1 : l.a, b: l.b > hit.index ? l.b - 1 : l.b } : l);
  }
  state.selected = null; syncBrain(); snapshotBody(); renderPartProperties();
}
function selectPart(hit) { state.selected = hit; renderPartProperties(); }
function renderPartProperties() {
  const box = $("#partProperties"), s = state.selected;
  if (!s) { box.innerHTML = "<h3>NO PART SELECTED</h3><p>Select a joint, bone, or muscle to edit its properties.</p>"; return; }
  if (s.kind === "point") {
    const p = state.body.points[s.index]; box.innerHTML = `<h3>JOINT ${s.index + 1}</h3><label class="range">MASS <output>${p.mass.toFixed(1)}</output><input id="massEdit" type="range" min="0.5" max="3" step="0.1" value="${p.mass}"></label><div class="minirow"><button id="duplicatePart">DUPLICATE</button><button id="deleteSelected">DELETE</button></div>`;
    $("#massEdit").oninput = e => { p.mass = Number(e.target.value); e.target.previousElementSibling.textContent = p.mass.toFixed(1); snapshotBody(); };
  } else {
    const l = state.body.links[s.index], title = l.type.toUpperCase();
    const controls = l.type === "bone"
      ? `<label class="range">STIFFNESS <output>${Math.round(l.stiffness * 100)}%</output><input id="stiffEdit" type="range" min="0.2" max="1" step="0.05" value="${l.stiffness}"></label><label class="check"><input id="wingEdit" type="checkbox" ${l.wing ? "checked" : ""}> Act as aerodynamic wing</label>`
      : `<p>Direct actuator: red pushes, blue pulls.</p><label class="field">MUSCLE GROUP<input id="groupEdit" type="number" min="1" step="1" value="${l.group}"></label><button class="wide quiet" id="newGroup">ASSIGN NEW GROUP</button>`;
    box.innerHTML = `<h3>${title} ${s.index + 1}</h3>${controls}<button class="wide" id="deleteSelected">DELETE PART</button>`;
    if ($("#stiffEdit")) $("#stiffEdit").oninput = e => { l.stiffness = Number(e.target.value); e.target.previousElementSibling.textContent = Math.round(l.stiffness * 100) + "%"; };
    if ($("#wingEdit")) $("#wingEdit").onchange = e => l.wing = e.target.checked;
    if ($("#groupEdit")) $("#groupEdit").onchange = e => { l.group = Math.max(1, Math.floor(Number(e.target.value) || 1)); e.target.value = l.group; };
    if ($("#newGroup")) $("#newGroup").onclick = () => { l.group = nextMuscleGroup(); $("#groupEdit").value = l.group; };
  }
  if ($("#duplicatePart")) $("#duplicatePart").onclick = () => { const p = state.body.points[s.index]; state.body.points.push(point(p.x + 35, p.y + 20, p.mass)); snapshotBody(); };
  $("#deleteSelected").onclick = () => deletePart(s);
}

brainCanvas.addEventListener("click", e => {
  const p = pointerPosition(e, brainCanvas), list = connectionList(brainLayout()); let closest = null, d = 10;
  list.forEach(c => { const q = distanceToSegment(p, c.a, c.b); if (q < d) { d = q; closest = c; } });
  if (closest) { state.selectedConnection = { layer: closest.layer, i: closest.i, j: closest.j }; renderConnectionEditor(); }
});
function renderConnectionEditor() {
  const c = state.selectedConnection, box = $("#connectionEditor");
  if (!c) { box.innerHTML = "<h3>SELECT A CONNECTION</h3><p>Click a neural connection in the workspace to inspect it.</p>"; return; }
  const value = state.brain[c.layer][c.i][c.j], from = c.layer === "ih" ? inputNames[c.j] : `Hidden ${c.j + 1}`, to = c.layer === "ih" ? `Hidden ${c.i + 1}` : `Muscle ${c.i + 1}`;
  box.innerHTML = `<h3>${from} → ${to}</h3><label class="range">WEIGHT <output>${value.toFixed(2)}</output><input id="weightEdit" type="range" min="-3" max="3" step="0.05" value="${value}"></label><button class="wide" id="invertWeight">INVERT SIGNAL</button>`;
  $("#weightEdit").oninput = e => { state.brain[c.layer][c.i][c.j] = Number(e.target.value); e.target.previousElementSibling.textContent = Number(e.target.value).toFixed(2); };
  $("#invertWeight").onclick = () => { state.brain[c.layer][c.i][c.j] *= -1; renderConnectionEditor(); };
}

function switchEditor(editor) {
  state.editor = editor;
  $$("[data-editor]").forEach(b => b.classList.toggle("active", b.dataset.editor === editor));
  $$("[data-editor-content]").forEach(p => p.hidden = p.dataset.editorContent !== editor);
  const brainVisible = state.tab === "build" && editor === "brain";
  brainCanvas.hidden = !brainVisible; world.hidden = brainVisible;
  $("#helpText").textContent = brainVisible ? "CLICK A CONNECTION TO EDIT ITS WEIGHT" : "SELECT: drag joints or click parts to edit";
  resize();
}
function switchTab(tab) {
  if (tab === "build" && (state.running || state.evolving)) { saveTaskProgress(); state.evolving = false; state.running = false; resetPhysics(); $("#playPause").textContent = "▶ PLAY"; setMessage("Simulation stopped. Body editing is unlocked."); }
  state.tab = tab;
  $$(".panel").forEach(p => p.classList.toggle("active", p.dataset.panelContent === tab));
  $("#evolutionHud").hidden = tab !== "evolve"; $("#populationSwitch").hidden = tab !== "evolve";
  $(".sim-controls").hidden = tab !== "evolve";
  if (tab === "build") { switchEditor(state.editor); setStatus("BUILD MODE"); }
  else { brainCanvas.hidden = true; world.hidden = false; $("#helpText").textContent = "WATCH THE POPULATION IMPROVE · SPACE PAUSES"; setStatus(state.evolving ? "EVOLUTION RUNNING" : "EVOLVE MODE"); refreshHistoryLabel(); resize(); }
  const transition = $("#modeTransition");
  transition.dataset.panel = tab === "build" ? "evolve" : "build";
  transition.innerHTML = tab === "build" ? "<small>NEXT STEP</small>EVOLVE THIS CREATURE →" : "<small>EDIT BODY</small>← RETURN TO BUILD";
}
$$('.tab').forEach(b => b.onclick = () => {
  const target = b.dataset.panel;
  if (target === "evolve" && state.tab === "build") { switchTab("evolve"); startEvolution(); }
  else switchTab(target);
});
$$('[data-editor]').forEach(b => b.onclick = () => switchEditor(b.dataset.editor));
$$('.tool').filter(b => b.dataset.tool).forEach(b => b.onclick = () => { state.tool = b.dataset.tool; state.linkStart = null; $$(".tool[data-tool]").forEach(x => x.classList.toggle("active", x === b)); setMessage(state.tool === "select" ? "Drag joints or select a part to edit." : state.tool === "bone" ? "Select two joints to add a bone." : state.tool === "muscle" ? "Select two bones to connect their midpoints with a muscle." : `Tool: ${state.tool}.`); });
$$('.view').forEach(b => b.onclick = () => { state.view = b.dataset.view; $$(".view").forEach(x => x.classList.toggle("active", x === b)); if (state.view === "brain") { switchTab("build"); switchEditor("brain"); } });
$$('[data-display]').forEach(b => b.onclick = () => { state.display = b.dataset.display; $$("[data-display]").forEach(x => x.classList.toggle("active", x === b)); });

function centerBody() { const c = center(), dx = W * .35 + state.cameraX - c.x, dy = H * .55 + state.cameraY - c.y; state.body.points.forEach(p => { p.x += dx; p.y += dy; p.px = p.x; p.py = p.y; p.lx = p.x; p.ly = p.y; }); snapshotBody(); }
$("#centerBody").onclick = centerBody; $("#example").onclick = setHopper; $("#randomBody").onclick = randomCreature;
$("#reset").onclick = () => { state.body = { points: [], links: [] }; state.brain = randomBrain(0); state.selected = null; resetLearning(); snapshotBody(); renderPartProperties(); setMessage("New creature. Place joints to begin."); };
$("#randomBrain").onclick = () => { state.brain = randomBrain(muscles().length); state.selectedConnection = null; renderConnectionEditor(); setMessage("Brain weights randomized."); };
$("#zeroBrain").onclick = () => { state.brain.ih = state.brain.ih.map(r => r.map(() => 0)); state.brain.ho = state.brain.ho.map(r => r.map(() => 0)); state.brain.hb.fill(0); state.brain.ob.fill(0); };
$("#startEvolution").onclick = startEvolution;
$("#testCreature").onclick = () => { resetPhysics(); state.evolving = false; state.running = true; state.display = "focus"; $$("[data-display]").forEach(b => b.classList.toggle("active", b.dataset.display === state.display)); setStatus("TESTING BRAIN"); };
$("#playPause").onclick = () => { if (state.tab !== "evolve") return; state.running = !state.running; $("#playPause").textContent = state.running ? "Ⅱ PAUSE" : "▶ PLAY"; setStatus(state.running ? (state.evolving ? "EVOLUTION RUNNING" : "SIMULATION RUNNING") : "PAUSED"); };
$("#restart").onclick = () => state.evolving ? resetPopulationSimulations() : resetPhysics();
$("#step").onclick = () => { if (!state.running) for (let i = 0; i < 5; i++) state.evolving ? physicsStepPopulation(FIXED_STEP) : physicsStep(FIXED_STEP); };
$("#task").onchange = e => switchTask(e.target.value);
function bindRange(id, output, suffix) { $(id).oninput = e => $(output).textContent = e.target.value + suffix; }
bindRange("#mutation", "#mutOut", "%"); bindRange("#simSpeed", "#speedOut", "×");
[["#population", 12, 500], ["#genTime", 4, 3600]].forEach(([selector, fallback, maximum]) => { $(selector).onchange = () => positiveIntegerValue(selector, fallback, maximum); });

function serializable() { saveTaskProgress(); return { version: 8, body: state.body, initial: state.initial, brain: state.brain, task: state.task, generation: state.generation, best: state.best, archive: state.archive, taskProfiles: state.taskProfiles, settings: { population: populationSize(), mutation: $("#mutation").value, genTime: generationSeconds() } }; }
function loadData(data) {
  if (!data?.body?.points || !data?.brain) throw new Error("Invalid creature file");
  state.body = normalizeBody(data.body); state.initial = data.initial || data.body.points.map(p => ({ x: p.x, y: p.y, mass: p.mass }));
  const loadedTask = data.task || "run";
  state.taskProfiles = data.taskProfiles ? deep(data.taskProfiles) : { [loadedTask]: { brain: deep(data.brain), generation: data.generation || 0, best: data.best || 0, archive: deep(data.archive || []) } };
  if ((data.version || 0) < 5) {
    const oldDuration = Math.max(.001, Number(data.settings?.genTime) || 4);
    Object.values(state.taskProfiles).forEach(profile => {
      profile.best = (profile.best || 0) / oldDuration;
      profile.archive = (profile.archive || []).map(entry => ({ ...entry, fitness: (entry.fitness || 0) / oldDuration }));
    });
  }
  if ((data.version || 0) < 6 && state.taskProfiles.jump) { state.taskProfiles.jump.best = 0; state.taskProfiles.jump.archive = []; }
  if ((data.version || 0) < 7 && state.taskProfiles.jump) {
    const oldDuration = Math.max(.001, Number(data.settings?.genTime) || 4), profile = state.taskProfiles.jump;
    profile.best = (profile.best || 0) * oldDuration;
    profile.archive = (profile.archive || []).map(entry => ({ ...entry, fitness: (entry.fitness || 0) * oldDuration }));
  }
  if ((data.version || 0) < 8 && state.taskProfiles.climb) { state.taskProfiles.climb.best = 0; state.taskProfiles.climb.archive = []; }
  restoreTaskProgress(loadedTask);
  $("#task").value = state.task; if (data.settings) Object.entries(data.settings).forEach(([k, v]) => { const el = $("#" + k); if (el) el.value = v; }); populationSize(); generationSeconds(); resetPhysics(); renderPartProperties(); setMessage("Creature and simulation loaded.");
}
$("#saveLocal").onclick = () => { localStorage.setItem("evolve-lab-save", JSON.stringify(serializable())); setMessage("Saved to this browser."); };
$("#loadLocal").onclick = () => { try { const raw = localStorage.getItem("evolve-lab-save"); if (!raw) throw new Error("No browser save found"); loadData(JSON.parse(raw)); } catch (e) { setMessage(e.message); } };
$("#exportData").onclick = () => { const blob = new Blob([JSON.stringify(serializable(), null, 2)], { type: "application/json" }), a = document.createElement("a"); a.href = URL.createObjectURL(blob); a.download = `evolve-creature-g${state.generation}.json`; a.click(); URL.revokeObjectURL(a.href); };
$("#importData").onclick = () => $("#fileInput").click(); $("#fileInput").onchange = e => { const reader = new FileReader(); reader.onload = () => { try { loadData(JSON.parse(reader.result)); } catch (err) { setMessage(err.message); } }; if (e.target.files[0]) reader.readAsText(e.target.files[0]); };
function refreshHistoryLabel() { const item = state.archive[state.historyIndex]; $("#historyLabel").textContent = item ? `GEN ${item.generation} · ${item.fitness.toFixed(3)} ${fitnessUnit()}` : "CURRENT"; }
$("#prevGen").onclick = () => { if (state.archive.length) state.historyIndex = state.historyIndex < 0 ? state.archive.length - 1 : Math.max(0, state.historyIndex - 1); refreshHistoryLabel(); };
$("#nextGen").onclick = () => { if (state.historyIndex >= state.archive.length - 1) state.historyIndex = -1; else state.historyIndex++; refreshHistoryLabel(); };
$("#restoreGeneration").onclick = () => { const item = state.archive[state.historyIndex]; if (item) { state.brain = deep(item.brain); state.evolving = false; saveTaskProgress(); resetPhysics(); setMessage(`Restored generation ${item.generation} brain.`); } };

function updateChart() {
  const svg = $("#fitnessChart"), values = state.archive.map(a => a.fitness), max = Math.max(1, ...values), w = 230, h = 116;
  const points = values.map((v, i) => `${8 + i / Math.max(1, values.length - 1) * (w - 16)},${h - 8 - v / max * (h - 20)}`).join(" ");
  svg.innerHTML = `<path d="M0 ${h - 8}H${w}" stroke="#273440"/><polyline points="${points}" fill="none" stroke="#c9f45b" stroke-width="3"/><circle cx="${values.length ? w - 8 : 8}" cy="${values.length ? h - 8 - values.at(-1) / max * (h - 20) : h - 8}" r="3" fill="#ff7657"/>`;
}
function updateUI() {
  const visibleGeneration = state.evolving ? state.generation + 1 : state.generation;
  const candidateTotal = state.population.length || populationSize();
  const candidateText = state.evolving ? `${candidateTotal} / ${candidateTotal}` : `0 / ${candidateTotal}`;
  const liveFitness = state.evolving && state.simulations.length ? Math.max(...state.simulations.map(sim => sim.fitness)) : state.fitness;
  const unit = fitnessUnit();
  $("#generation").textContent = String(visibleGeneration).padStart(3, "0"); $("#candidate").textContent = candidateText; $("#fitness").textContent = `${liveFitness.toFixed(3)} ${unit}`; $("#best").textContent = `${state.best.toFixed(3)} ${unit}`;
  $("#hudGeneration").textContent = String(visibleGeneration || 1).padStart(3, "0");
  $("#hudCandidate").textContent = state.evolving ? `${candidateTotal} ACTIVE` : `00 / ${String(candidateTotal).padStart(2, "0")}`;
  const duration = generationSeconds();
  $("#hudTime").textContent = state.evolving ? Math.max(0, duration - state.elapsed / 1000).toFixed(1) + "s" : duration.toFixed(1) + "s";
  $("#hudBest").textContent = `${state.best.toFixed(3)} ${unit}`;
  const bones = state.body.links.filter(l => l.type === "bone").length; $("#parts").textContent = `${state.body.points.length}J · ${bones}B · ${muscles().length}M`;
  const generationProgress = state.elapsed / (duration * 1000);
  $("#progressBar").style.width = state.evolving ? `${Math.min(100, generationProgress * 100)}%` : "0%";
  $("#startEvolution").textContent = state.evolving ? "RESTART EVOLUTION" : `START GENERATION ${String(state.generation + 1).padStart(3, "0")}`;
  updateChart();
}
function setStatus(text) { $("#statusText").textContent = text; }
window.addEventListener("keydown", e => {
  if (e.code === "Space" && state.tab === "evolve") { e.preventDefault(); $("#playPause").click(); }
  if (e.key === "Delete" && state.selected) deletePart(state.selected);
  if (e.key.toLowerCase() === "r") resetPhysics();
  if (e.key === "1") switchTab("build");
  if (e.key === "2" && state.tab === "build") { switchTab("evolve"); startEvolution(); }
});

let simulationPrevious = Date.now();
function simulationBudget(background = false) {
  const speed = Number($("#simSpeed").value);
  const base = background ? BACKGROUND_BASE_BUDGET_MS : FOREGROUND_BASE_BUDGET_MS;
  const maximum = background ? BACKGROUND_MAX_BUDGET_MS : FOREGROUND_MAX_BUDGET_MS;
  return Math.min(maximum, base + (speed - 1) * 3);
}
function advanceSimulation(now, background = false) {
  const elapsed = Math.min(MAX_CLOCK_GAP_MS, Math.max(0, now - simulationPrevious)); simulationPrevious = now;
  if (state.running) {
    physicsAccumulator += elapsed * Number($("#simSpeed").value);
    physicsAccumulator = Math.min(physicsAccumulator, MAX_SIMULATION_BACKLOG_MS);
    const deadline = performance.now() + simulationBudget(background);
    while (physicsAccumulator >= FIXED_STEP && performance.now() < deadline) {
      state.evolving ? physicsStepPopulation(FIXED_STEP) : physicsStep(FIXED_STEP);
      physicsAccumulator -= FIXED_STEP;
    }
    renderAlpha = clamp(physicsAccumulator / FIXED_STEP, 0, 1);
  } else { physicsAccumulator = 0; renderAlpha = 1; }
}
function backgroundTick() {
  if (!document.hidden) return;
  advanceSimulation(Date.now(), true);
  updateUI();
}
let previousFrame = null;
function loop(frameTime) {
  const frameSeconds = previousFrame === null ? 0 : (frameTime - previousFrame) / 1000;
  previousFrame = frameTime;
  advanceSimulation(Date.now());
  drawWorld(frameSeconds); drawBrain(); updateUI(); requestAnimationFrame(loop);
}

let backgroundClock = null, fallbackClock = null;
function startFallbackClock() {
  if (fallbackClock === null) fallbackClock = setInterval(backgroundTick, 250);
}
try {
  backgroundClock = new Worker("simulation-clock.js");
  backgroundClock.onmessage = backgroundTick;
  backgroundClock.onerror = () => { backgroundClock.terminate(); backgroundClock = null; startFallbackClock(); };
} catch {
  startFallbackClock();
}
function resumeSimulationDisplay() {
  simulationPrevious = Date.now();
  physicsAccumulator = Math.min(physicsAccumulator, FIXED_STEP);
  updateUI();
}
document.addEventListener("visibilitychange", () => { if (!document.hidden) resumeSimulationDisplay(); });
window.addEventListener("focus", resumeSimulationDisplay);
window.addEventListener("pageshow", resumeSimulationDisplay);

resize(); setHopper(); renderPartProperties(); renderConnectionEditor(); requestAnimationFrame(loop);
