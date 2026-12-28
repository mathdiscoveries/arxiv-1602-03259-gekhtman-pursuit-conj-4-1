# Refutation of Gekhtman's Cyclic Geodesic Pursuit Conjecture 4.1 (Lean 4)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization refuting Conjecture 4.1 of Dmitri Gekhtman (*Cyclic Pursuit on Compact Manifolds*, arXiv:1602.03259v5, §4) on a smooth (`C^∞`) compact warped-product 3-torus `(T³, dx² + dy² + a(x, y)² dz²)`.

## Modules

- `GekhtmanPursuit/Defs.lean` & `Challenge.lean` — Core definitions (`WarpedMetric`, `gNorm`, `curveLength`, `IsShortestGeodesic`, `IsUniqueShortestGeodesic`, `t3Dist`, `HasInjRadius`, `IsClosedGeodesic`, `IsCyclicPursuit`, `pursuitLoop`, `IsT3Loop`, `ConvergesModRot`, `chiCutoff`, `wrapPi`, `gekhtmanWarp`, `baseGrad`) and the 5 compared theorem specifications.
- `GekhtmanPursuit/Metric.lean` — Smoothness (`C^∞`), `2π`-periodicity, range `[1, 2]`, fiber closed geodesics along `x = 0` (`gekhtman_metric_smooth_and_ge_one`), exact local base gradient, strip Lipschitz bound, and global `C²` uniform metric bounds.
- `GekhtmanPursuit/GeodesicBVP.lean` — Dirichlet Green's operator Banach contraction for the fiber-shifted geodesic BVP, global energy/length minimization and strict uniqueness across all homotopy classes (`unique_shortest_fiber_geodesic`), uniform base velocity asymptotic `V(b) = -(h/2) ∇a(b) + o(exp(-1/x))` (`pursuit_velocity_asymptotic`), and global Lipschitz continuity of the unit pursuit velocity field.
- `GekhtmanPursuit/InjRadius.lean` — General-endpoint Dirichlet Green's operator BVP contraction, energy minimization, and strict uniqueness for all pairs at Riemannian distance `t3Dist M p q < r`, proving a positive global injectivity-radius lower bound `exists_hasInjRadius` (`HasInjRadius M r`).
- `GekhtmanPursuit/Dynamics.lean` — Global Picard–Lindelöf autonomous flow, exact trigonometric margins on `[5π/4, 17π/12]`, positive invariance of the phase strip, global injectivity-radius admissibility (`2h < r_inj`), infinite winding `y(t) → +∞` and `x(t) → 0⁺` (`cyclic_pursuit_infinite_winding`), equal segment lengths certifying constant speed on `pursuitLoop`, circle projection lower bound `distS1 ≤ t3Dist`, subsequential uniform convergence along every base level `y*` to a fiber closed geodesic, and non-convergence modulo rotations to any loop on `T³` (`refutation_gekhtman_conjecture_4_1`).
- `GekhtmanPursuit/Sanity.lean` — Non-vacuity witnesses, affirmative tests, and negative/boundary checks against the specification definitions (including positive and negative `HasInjRadius` tests).
- `GekhtmanPursuit/Verify.lean` — Explicit `#print axioms` audit for 121 explicitly listed public theorems and lemmas (5 compared, 116 supporting; excluding `Sanity.lean` and unqueried internal helpers).
- `Solution.lean` & `comparator.json` — Palomar comparator entrypoint exporting all 5 compared theorems (`propext`, `Classical.choice`, `Quot.sound` only).

## Verification Commands

Run from this `lean/` directory with Lean 4 (`v4.35.0`) installed:

```bash
lake build GekhtmanPursuit Solution
lake env lean GekhtmanPursuit/Verify.lean
lake env lean GekhtmanPursuit/Sanity.lean
```

## Prior Work and Antecedents

- Dmitri Gekhtman, *Cyclic Pursuit on Compact Manifolds*, `arXiv:1602.03259v5` (§4, eqs. (2)–(3), and Conjecture 4.1) and *Pacific Journal of Mathematics* **289** (2017), no. 1, 153–168, DOI `10.2140/pjm.2017.289.153`.
- Brian White, *Nonunique tangent maps at isolated singularities of harmonic maps*, *Bull. Amer. Math. Soc. (N.S.)* **26** (1992), no. 1, 125–130, `arXiv:math/9201270` (Theorem 2: a warped metric $dx^2+dy^2+(2-V)dz^2$ with flat potential $V=-\exp(-1/y^2)\sin(x+1/y)$ gives a continuum of limits; geometric precedent for the flat spiral mechanism used here).
- Johan Markdahl, "Synchronization on Riemannian manifolds: Multiply connected implies multistable" ([arXiv:1906.07452](https://arxiv.org/abs/1906.07452)).
- Shrey Aryan, Tang-Kai Lee, "Non-uniqueness of geodesic limits and a question of Grayson and Gage" ([arXiv:2608.04855](https://arxiv.org/abs/2608.04855)).
- Aprameya Girish Hebbar, Guanhua Shao, Qi Sun, "Immortal Curve Shortening Flow on Analytic Surfaces" ([arXiv:2609.10197](https://arxiv.org/abs/2609.10197)).
- Ruiwu Niu, "When Does Loop Topology Determine Synchronization?" ([arXiv:2612.23868](https://arxiv.org/abs/2612.23868)).
- R. L. Bishop, *Decomposition of cut loci*, *Proc. Amer. Math. Soc.* **65** (1977), no. 1, 133–136, DOI `10.1090/s0002-9939-1977-0478066-x`. The paper applies Bishop’s density of ordinary cut points outside Lean to deduce `r ≤ inj(T³, M)` from `HasInjRadius M r`. The theorem is used as quoted in Mitrea, Remark 2.9. Of the original article only the Crossref abstract was read.

## Scope & Disclosure

This `C^∞` counterexample makes no claim about the real-analytic (`C^ω`) case and leaves Gekhtman's nonpositive-curvature convergence theorem unaffected.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
