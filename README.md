# Refutation of Gekhtman's Cyclic Geodesic Pursuit Conjecture 4.1 (Lean 4)

This pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) package proves a counterexample to Conjecture 4.1 of Dmitri Gekhtman (*Cyclic Pursuit on Compact Manifolds*, arXiv:1602.03259v5, §4) on a smooth (`C^∞`) compact warped-product 3-torus `(T³, dx² + dy² + a(x, y)² dz²)`. Lean proves that consecutive distances stay below a positive radius `r` of unique shortest geodesics. Outside Lean, Bishop’s theorem on the density of ordinary cut points gives `r ≤ inj(T³, M)`, as needed for Gekhtman’s hypothesis.

## Modules

- `GekhtmanPursuit/Defs.lean` & `Challenge.lean` — Core definitions (`WarpedMetric`, `gNorm`, `curveLength`, `IsShortestGeodesic`, `IsUniqueShortestGeodesic`, `t3Dist`, `HasInjRadius`, `IsClosedGeodesic`, `IsCyclicPursuit`, `pursuitLoop`, `IsT3Loop`, `ConvergesModRot`, `chiCutoff`, `wrapPi`, `gekhtmanWarp`, `baseGrad`) and the 5 compared theorem specifications.
- `GekhtmanPursuit/Metric.lean` — Smoothness (`C^∞`), `2π`-periodicity, values in `[1, 2]`, fiber closed geodesics along `x = 0` (`gekhtman_metric_smooth_and_ge_one`), exact local base gradient, strip Lipschitz bound, and global `C²` uniform metric bounds.
- `GekhtmanPursuit/GeodesicBVP.lean` — Dirichlet Green's operator Banach contraction for the fiber-shifted geodesic BVP, global energy/length minimization and strict uniqueness across all homotopy classes for all sufficiently large `N ≥ 3` with `h = 2π / N` (`unique_shortest_fiber_geodesic`), the estimate `V(b) = -(h/2) ∇a(b) + o(exp(-1/x))` for the base components of the initial unit tangent as `x ↓ 0`, uniformly in `y` and `z`, for `a = M.warp = gekhtmanWarp`, `b = (x, y)` and every fixed sufficiently large `N ≥ 3` with `h = 2π / N` (`pursuit_velocity_asymptotic`), and global Lipschitz continuity of the unit pursuit velocity field for `h > 0` satisfying the BVP contraction, energy-coercivity, and short-segment smallness conditions (`pursuitVel_lipschitz`).
- `GekhtmanPursuit/InjRadius.lean` — General-endpoint Dirichlet Green's operator BVP contraction, energy minimization, and strict uniqueness for all pairs at Riemannian distance `t3Dist M p q < r`, proving a positive shortest-geodesic uniqueness radius `exists_hasInjRadius` (`HasInjRadius M r`; see the docstring of `HasInjRadius`).
- `GekhtmanPursuit/Dynamics.lean` — Global Picard–Lindelöf autonomous flow, exact trigonometric margins on `[5π/4, 17π/12]`, trapping of the constructed trajectory in the phase strip, consecutive distances staying below a shortest-geodesic uniqueness radius `r` (`HasInjRadius M r`), infinite winding `y(t) → +∞` and `x(t) → 0⁺` (`cyclic_pursuit_infinite_winding`), equal consecutive segment lengths at each `t ≥ 0`, piecewise constant speed and lattice-matching joints of `pursuitLoop` (`pursuitLoop_piecewise_constant_speed`), circle projection lower bound `distS1 ≤ t3Dist`, subsequential uniform convergence along every base level `y*` to a fiber closed geodesic, and non-convergence modulo rotations to any loop on `T³` (`refutation_gekhtman_conjecture_4_1`).
- `GekhtmanPursuit/Sanity.lean` — Non-vacuity witnesses, affirmative tests, and negative/boundary checks against the specification definitions (including positive and negative `HasInjRadius` tests).
- `GekhtmanPursuit/Verify.lean` — Explicit `#print axioms` audit for 122 explicitly listed declarations (5 compared, 117 supporting; excluding `Sanity.lean` and unqueried internal helpers).
- `Solution.lean` & `comparator.json` — Palomar comparator entrypoint exporting all 5 compared theorems (`propext`, `Classical.choice`, `Quot.sound` only).

## Verification Commands

Run from the directory containing `lakefile.toml` with Lean 4 (`v4.35.0`) installed:

```bash
lake build GekhtmanPursuit Solution
lake env lean GekhtmanPursuit/Verify.lean
lake env lean GekhtmanPursuit/Sanity.lean
```

## Prior Work and Antecedents

The five compared theorems formalize Theorems 1–5 of Tyler B. Hughes, [*A Smooth Three-Torus Counterexample to Gekhtman's Cyclic Geodesic Pursuit Conjecture*](https://doi.org/10.5281/zenodo.25467619).

- R. L. Bishop, *Decomposition of cut loci*, *Proc. Amer. Math. Soc.* **65** (1977), no. 1, 133–136, DOI `10.1090/s0002-9939-1977-0478066-x`. The paper applies Bishop’s density of ordinary cut points outside Lean to deduce `r ≤ inj(T³, M)` from `HasInjRadius M r`. The theorem is used as quoted in Mitrea, Remark 2.9. Of the original article only the Crossref abstract was read.
- Octavian Mitrea, *Geodesic Convexity Types in Riemannian Manifolds*, arXiv:1611.08643v1 (2016). Remark 2.9 states Bishop’s theorem for complete metrics, and Lemma 2.10 uses it to exclude cut points from open sets with unique shortest geodesics.
- Dmitri Gekhtman, *Cyclic Pursuit on Compact Manifolds*, `arXiv:1602.03259v5` (§4, eqs. (2)–(3), and Conjecture 4.1) and *Pacific Journal of Mathematics* **289** (2017), no. 1, 153–168, DOI `10.2140/pjm.2017.289.153`.
- Brian White, *Nonunique tangent maps at isolated singularities of harmonic maps*, *Bull. Amer. Math. Soc. (N.S.)* **26** (1992), no. 1, 125–130, `arXiv:math/9201270` (Theorem 2: a warped metric $dx^2+dy^2+(2-V)dz^2$ on $S^1 \times \mathbb{R} \times S^2$ with $z \in S^2$ and flat potential $V=-\exp(-1/y^2)\sin(x+1/y)$ gives a continuum of tangent maps). The construction of `gekhtmanWarp` adapts this flat oscillating potential to cyclic pursuit.
- Johan Markdahl, "Synchronization on Riemannian manifolds: Multiply connected implies multistable" ([arXiv:1906.07452](https://arxiv.org/abs/1906.07452)).
- Shrey Aryan, Tang-Kai Lee, "Non-uniqueness of geodesic limits and a question of Grayson and Gage" ([arXiv:2608.04855](https://arxiv.org/abs/2608.04855)).
- Aprameya Girish Hebbar, Guanhua Shao, Qi Sun, "Immortal Curve Shortening Flow on Analytic Surfaces" ([arXiv:2609.10197](https://arxiv.org/abs/2609.10197)).
- Ruiwu Niu, "When Does Loop Topology Determine Synchronization?" ([arXiv:2612.23868](https://arxiv.org/abs/2612.23868)).

## Scope & Disclosure

This `C^∞` counterexample makes no claim about the real-analytic (`C^ω`) case and leaves Gekhtman's nonpositive-curvature convergence theorem unaffected.

In the statement audit, 5 of 6 graded claims are exact in Lean (5 of 5 compared theorems). The sixth claim, passing from `HasInjRadius M r` (every pair of points at distance `< r` has a unique shortest constant-speed geodesic) to the Riemannian injectivity-radius bound `r ≤ inj(T³, M)` in Gekhtman's hypothesis, is not formalized and rests on the cited theorem of R. L. Bishop (*Decomposition of cut loci*, 1977), not on Lean.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
