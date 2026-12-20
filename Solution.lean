/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GekhtmanPursuit.Defs
public import GekhtmanPursuit.Metric
public import GekhtmanPursuit.GeodesicBVP
public import GekhtmanPursuit.InjRadius
public import GekhtmanPursuit.Dynamics

/-!
# Palomar Solution: Refutation of Gekhtman's Cyclic Pursuit Conjecture 4.1

Exports all five compared theorems declared in `Challenge.lean` via `GekhtmanPursuit`:
1. `GekhtmanPursuit.gekhtman_metric_smooth_and_ge_one`
2. `GekhtmanPursuit.unique_shortest_fiber_geodesic`
3. `GekhtmanPursuit.pursuit_velocity_asymptotic`
4. `GekhtmanPursuit.cyclic_pursuit_infinite_winding`
5. `GekhtmanPursuit.refutation_gekhtman_conjecture_4_1`
-/
