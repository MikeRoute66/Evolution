# Evolve

A browser-based creature construction and neuroevolution sandbox inspired by Keiwan's *Evolution*.

Open `index.html` directly, or serve the folder locally:

```bash
python3 -m http.server 8000
```

Then visit `http://localhost:8000`.

## Workspace

- **Build:** switch between Body Editor and Brain Editor. Bones connect two joints; muscles connect the midpoints of two selected bones. Every new muscle receives its own group, while assigning the same unrestricted group number synchronizes muscles.
- **Evolve:** choose running, jumping, climbing, or flying. Every candidate runs concurrently in the same environment; switch between a replay of the previous generation?s winner and the overlaid live population. The replay becomes available after the first generation finishes.
- **Background evolution:** training follows elapsed wall time through a background clock, so switching to another application does not pause evolution.
- **Mode switching:** the header shows one contextual action. Starting Evolution locks construction; returning to Build stops and resets the simulation before tools are enabled.
- **History & Save:** expand the drawer in Evolve mode to browse winning generations, restore an earlier brain, and save or import the simulation.
- **Task profiles:** Run, Jump, Climb, and Fly keep independent brains, generation counts, best scores, and archives when switching goals.
- **Fitness:** Run scores center-of-mass forward speed. Climb scores the average furthest horizontal progress of every joint, preserving useful stair-reaching behavior without rewarding vertical motion. Fly scores combined forward and spawn-relative upward speed, and Jump scores maximum height above the floor in meters without time normalization.
- **Views:** switch between body, X-ray, muscle activity, and brain modes. In Whole Population mode, optional ghosts replay the last four winning brains in sync with the current generation.
- **Physics:** simulation runs at a fixed 120 Hz timestep and rendered joints are interpolated between physics states for smooth motion across varying display frame rates.
- **Muscles:** brain outputs directly apply bounded push or pull forces between bone midpoints; muscles have no target length or stiffness.
- **Traction:** joints and bones use tangential kinetic and low-speed static friction against floors, stair treads, and stair risers, allowing muscle forces to push against terrain instead of sliding freely.

Keyboard shortcuts: `Space` plays or pauses, `R` restarts the current test, `Delete` removes the selected body part, `1` opens Build, and `2` opens Evolve.
