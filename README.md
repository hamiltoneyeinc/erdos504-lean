# Erdős Problem #504 (Blumenthal's Minimax Angle Problem) — Partial Pure-Kernel Lean 4 Formalization

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24760130.svg)](https://doi.org/10.5281/zenodo.24760130)

This repository contains a pure-kernel **Lean 4.33.1** and **Mathlib v4.33.1** partial formalization (`v0.2.0`, 40 declaration-bearing modules) for **Erdős Problem #504** (Blumenthal's minimax-angle problem, `FormalConjectures/ErdosProblems/504.lean`, `JSP-000404`).

> **Honest completeness notice:** **No `JSP-000404` award claim is made.** Every theorem in this repository compiles without `sorry`, `admit`, custom axioms, `native_decide`, or `bv_decide`. Every exported declaration depends strictly on `[propext, Classical.choice, Quot.sound]` and passes module-by-module `lake env leanchecker` replay.
>
> As documented in [`TheJustinSunPrize/awards#5656`](https://github.com/TheJustinSunPrize/awards/issues/5656), Sendov's 1995 lower bound for general non-dyadic $N \ge 17$ has an unresolved gap in Lemma 4.1. This repository proves **all 5 classical theorems** of `504.lean`, **all of Sendov's Band 1** for every $n \ge 3$, **the upper part of Band 2 down to `uniformStrideCap n`** ($\mathrm{uniformStrideCap}(n) < N \le 2^n$, which covers $2^{n+1} \le 3N \le 3 \cdot 2^n$ and tightens the coarse $3 \cdot 2^{n-2}$ half-band bound), **complete Sendov for every $N \le 64$** ($n = 3, 4, 5, 6$), **the sharp-apex bound for all $n$** ($3 \cdot 2^{n-3} + 1$), and **unconditional site-weight caps through six sites**. It isolates the sole remaining open band ($5 \cdot 2^{n-3} < N \le \mathrm{uniformStrideCap}(n) < \frac{2^{n+1}}{3}$, $n \ge 7$; e.g., $81 \le N \le 84$ at $n = 7$) via combinatorial, planar-window, and site-weight conditional bridges (`Erdos504.sendov_of_tb_bound`, `Erdos504.sendov_all_n_of_rotatedHalving`, `Erdos504.PlanarWindow.sendov_of_no_base`, `Erdos504.SiteWeight.sendov_all_n_of_no_min_counterexample`). **It does not claim the full Sendov theorem for all $n \ge 7$.**

---

## Verified Theorems

Every declaration below compiles in pure-kernel Lean 4.33.1 with strictly `[propext, Classical.choice, Quot.sound]`:

### 1. Verbatim `FormalConjectures/ErdosProblems/504.lean` Theorems
| Declaration | Statement |
|---|---|
| `Erdos504.erdos_504` | For all $n \ge 3$, $\mathrm{minimaxAngle}(2^n) = (1 - 1/n)\pi$ |
| `Erdos504.erdos_504.variants.endpoint` | For all $n \ge 3$, $\mathrm{minimaxAngle}(2^n - 1) = (1 - 1/n)\pi$ |
| `Erdos504.erdos_504.variants.erdos_szekeres_1960` | Strict Erdős–Szekeres lower bound at $N = 2^n$ ($n \ge 3$) |
| `Erdos504.erdos_504.variants.szekeres_lower` | Szekeres strict lower bound for $N > 2^n$ ($n \ge 1$) |
| `Erdos504.erdos_504.variants.szekeres_upper` | Szekeres $\varepsilon$-sharp upper construction for $N = 2^t$ ($t \ge 1$) |

### 2. Sendov Band Theorems (All $n \ge 3$) and Complete Small Cases ($N \le 64$)
| Declaration | Statement |
|---|---|
| `Erdos504.sendov_band_one` | **Band 1 (all $n \ge 3$):** $2^{n-1} < N \le 5 \cdot 2^{n-3} \implies \mathrm{minimaxAngle}(N) = (1 - \frac{2}{2n-1})\pi$ |
| `Erdos504.sendov_band_two_upper_half` | **Band 2 upper half (all $n \ge 3$):** $3 \cdot 2^{n-2} < N \le 2^n \implies \mathrm{minimaxAngle}(N) = (1 - \frac{1}{n})\pi$ |
| `Erdos504.sendov_band_two_of_uniform_stride`, `sendov_band_two_of_two_pow_div_three` | **Tighter Band 2 range (all $n \ge 3$):** $\mathrm{uniformStrideCap}(n) < N \le 2^n$ (and hence $2^{n+1} \le 3N \le 3 \cdot 2^n$, e.g., $85 \le N \le 128$ at $n = 7$) $\implies \mathrm{minimaxAngle}(N) = (1 - \frac{1}{n})\pi$ |
| `Erdos504.sendov_n3`, `Erdos504.sendov_n4` | Complete Sendov formula for $n = 3$ ($5 \le N \le 8$) and $n = 4$ ($9 \le N \le 16$) |
| `Erdos504.sendov_n5`, `Erdos504.sendov_n5_ge_22` | Complete pure-kernel Sendov formula for $n = 5$ ($17 \le N \le 32$, closing $N = 21$) |
| `Erdos504.sendov_n6`, `Erdos504.sendov_n6_ge_42` | Complete pure-kernel Sendov formula for $n = 6$ ($33 \le N \le 64$, closing $N = 41$) |
| `Erdos504.alpha_three`, `Erdos504.alpha_four` | Exact small cases $\alpha_3 = \pi/3$, $\alpha_4 = \pi/2$ |
| `Erdos504.minimaxAngle_eq_minimaxAngleR2` | Linear isometry bridge $\mathbb{C} \simeq_{\ell_i} \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ preserving `minimaxAngle` |

### 3. Exact Reductions and Structural Theorems for the Open Band ($n \ge 7$)
| Declaration | Statement |
|---|---|
| `Erdos504.sendov_of_tb_bound` | Exact reduction from the upstream `FormalConjectures` Sendov target (`erdos_504.variants.sendov`, reserved for an unconditional proof) to `TBConfig K (2*n - 1) → K ≤ 5 * 2^(n-3)` |
| `Erdos504.sendov_all_n_of_rotatedHalving` | Master conditional bridge (all $n$) from rotated `C2` halving to full Sendov |
| `Erdos504.Crossing.tbConfig_three_mul_card_lt_two_pow` | Uniform stride bound (all $n$): `TBConfig K (2*n - 1) → 3 * K < 2^(n+1)` |
| `Erdos504.Crossing.tbConfig_card_le_twenty` | Pure-kernel $n = 5$ bound: `TBConfig K 9 → K ≤ 20` |
| `Erdos504.Crossing.tbConfig_card_le_forty` | Pure-kernel $n = 6$ bound: `TBConfig K 11 → K ≤ 40` |
| `Erdos504.Crossing.tbConfig_bWindow_compress` | Cyclic rotation and `C1` gap-2 $B_s$ compression for all odd $M \ge 7$ |
| `Erdos504.Crossing.tbConfig_of_potentials` | Exact `C2` polarity-relabeling compression via `CompressionPotentials` for all odd $M$ |
| `Erdos504.Crossing.exists_critical_winding_one` | For $k \ge 1$, $\alpha > 0$, $2\pi \le (2k + 2)\alpha$, `StrictAngleBound α S`, and $\lvert S \rvert > 2^k$, there is a closed saturated winding-one walk of weight $2k + 1$ |
| `Erdos504.Crossing.exists_separated_critical_winding_one` | Under the same hypotheses ($k \ge 1$, $\alpha > 0$, $2\pi \le (2k + 2)\alpha$, `StrictAngleBound α S`, $\lvert S \rvert > 2^k$), the closed walk's piecewise-sine trace satisfies $Y(t) \ne -Y(t + \pi)$ for all $t \in [\mathrm{crossAng}(v),\, \mathrm{crossAng}(v) + \pi]$ |
| `Erdos504.Crossing.TBConfig.card_le_three_mul_two_pow` | Odd-circumference bound: `TBConfig N (2*n - 1) → N ≤ 3 * 2^(n-2)` (all $n \ge 2$) |
| `Erdos504.Crossing.TBConfig.card_le_two_pow_add_transversal` | Three-label triangle-transversal bound: $N \le 2^{n-1} + \lvert T \rvert$ (all $n \ge 3$) |
| `Erdos504.Crossing.TBConfig.card_le_two_pow_add_forced` | Forced-flip bound: $N \le 2^{n-1} + \lvert T_0^+ \rvert + \lvert T_0^- \rvert$ with $\lvert T_0^\pm \rvert \le 2^{n-3}$ |
| `Erdos504.Crossing.TBConfig.card_le_sendov_of_one_sided_forced` | Forced Case 1 theorem: $T_0^+ = \emptyset \lor T_0^- = \emptyset \implies N \le 5 \cdot 2^{n-3}$ |
| `Erdos504.card_le_three_mul_add_one_of_sharp_apex` | Sharp-apex planar bound (all $n \ge 3$): a valid set with a strictly $\pi/n$-sharp apex has $\lvert Q \rvert \le 3 \cdot 2^{n-3} + 1$ |
| `Erdos504.SiteWeight.siteWeight_card_five`, `siteWeight_card_six_ge6`, `card_high_le_four_ge6` | Unconditional site-weight caps ($\le 5 \cdot 2^{n-3}$) for $\lvert Q \rvert \le 6$ ($n \ge 6$) and at most 4 high sites |
| `Erdos504.SiteWeight.sendov_all_n_of_no_min_counterexample` | Conditional Sendov bridge (all $n$) from excluding minimum site-weight counterexamples at $n \ge 7$ |
| `Erdos504.PlanarWindow.sendov_of_no_base`, `sendov_of_wt3` | Conditional Sendov bridges (all $n$) at the longest hull-edge $+\varepsilon$ cell |
| `Erdos504.PlanarWindow.sendov_all_n_of_LH1_ge7`, `sendov_all_n_of_P_ge7`, `sendov_all_n_of_T3`, `sendov_all_n_of_A19` | Conditional Sendov bridges (all $n$) from planar window `LH1`, north-wedge `(P)`, butterfly cut `T3`, and anchor chart `A19` |
| `Erdos504.sendov_conditional_of_arc_cover_ge7`, `sendov_conditional_of_ma221_ge7` | Conditional $n \ge 7$ Sendov adapters from multi-arc / $(2,2,1)$ covers |

---

## Architecture (40 Modules)

### Core, Classical Theorems, and Root Exports
- [`Erdos504.lean`](Erdos504.lean): Root barrel importing all 40 declaration-bearing modules.
- [`Erdos504/Defs.lean`](Erdos504/Defs.lean): `minimaxAngle` definition matching `FormalConjectures/ErdosProblems/504.lean`.
- [`Erdos504/Angles.lean`](Erdos504/Angles.lean): Planar direction angles, sine waves $y_p(t) = \operatorname{Re}(p e^{-it})$, and crossing-angle identities.
- [`Erdos504/SmallCases.lean`](Erdos504/SmallCases.lean): Exact values for $N = 3, 4$.
- [`Erdos504/Upper.lean`](Erdos504/Upper.lean): Szekeres ($2^t$) and Sendov ($5 \cdot 2^{n-3}$) $\varepsilon$-sharp constructions.
- [`Erdos504/ErdosSzekeresStrict.lean`](Erdos504/ErdosSzekeresStrict.lean): Strict Erdős–Szekeres bound at $N = 2^n$ ($n \ge 3$).
- [`Erdos504/SemanticBridge.lean`](Erdos504/SemanticBridge.lean): Isometry invariance of `minimaxAngle` between $\mathbb{C}$ and $\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$.
- [`Erdos504/Main.lean`](Erdos504/Main.lean): Verbatim public theorem exports and `sendov_of_tb_bound`.

### Combinatorial `TBConfig`, Compression, and Complete $N \le 64$ Proofs
- [`Erdos504/CrossingPotential.lean`](Erdos504/CrossingPotential.lean): Directed crossing graph, Bellman–Ford antipodal potential, `TBConfig` extraction, `first_band_lower`, `second_band_to_tb`, and `exists_separated_critical_winding_one`.
- [`Erdos504/TransversalReduction.lean`](Erdos504/TransversalReduction.lean): Three-label triangle-transversal bound, forced-flip classes $T_0^\pm$, and Forced Case 1 for all $n \ge 3$.
- [`Erdos504/BooleanProjection.lean`](Erdos504/BooleanProjection.lean): Anti-periodic Boolean projection proving `TBConfig K 5 → K ≤ 5` and `TBConfig K 7 → K ≤ 10`.
- [`Erdos504/UniformStrideBound.lean`](Erdos504/UniformStrideBound.lean): Uniform stride bound $3N < 2^{n+1}$ (all $n$) and Band 2 corollaries for $N = 22..24$ and $N = 42..48$.
- [`Erdos504/RotationAndCompression.lean`](Erdos504/RotationAndCompression.lean): Cyclic `TBConfig` rotation equivariance and `C1` gap-2 $B_s$ compression (all $n$).
- [`Erdos504/ChartCompression.lean`](Erdos504/ChartCompression.lean): Exact `C2` polarity-relabeling equivalence (all odd $M$) and `sendov_all_n_of_rotatedHalving`.
- [`Erdos504/TBFlipBound.lean`](Erdos504/TBFlipBound.lean): One-step flip bounds and empty-flip closure for `TBConfig N (2*n - 1)`.
- [`Erdos504/SendovN5.lean`](Erdos504/SendovN5.lean): Complete pure-kernel proof of `Erdos504.sendov_n5` ($16 < N \le 32$).
- [`Erdos504/SendovN6Data.lean`](Erdos504/SendovN6Data.lean) and [`Erdos504/SendovN6.lean`](Erdos504/SendovN6.lean): Complete pure-kernel proof of `Erdos504.sendov_n6` ($32 < N \le 64$).
- [`Erdos504/OneSharpBound.lean`](Erdos504/OneSharpBound.lean): Weighted crossing-graph proof of `card_le_three_mul_add_one_of_sharp_apex` ($\lvert Q \rvert \le 3 \cdot 2^{n-3} + 1$).

### Planar Window, Arc-Cover, and Conditional $n \ge 7$ Bridges
- [`Erdos504/PlanarWindow.lean`](Erdos504/PlanarWindow.lean): Open-window bound and `sendov_of_anydir`.
- [`Erdos504/PlanarAdapters.lean`](Erdos504/PlanarAdapters.lean): Conditional bridges from `LH1` / `LH2R` / `LH3R` and planar 2-coloring to Sendov.
- [`Erdos504/PlanarCore.lean`](Erdos504/PlanarCore.lean): Window $k$-core, quadrant Kraft bounds (`Q10`, `Q01`), turn splits, and `sendov_of_RL`.
- [`Erdos504/PlanarStar.lean`](Erdos504/PlanarStar.lean): Far cubes, butterfly bridge, `STAR` / `H3U` Mirsky bounds, and Sendov wrappers for all $n$.
- [`Erdos504/PlanarTheoremX.lean`](Erdos504/PlanarTheoremX.lean): North-wedge peak bound (Theorem X / X+) and conditional bridge `sendov_all_n_of_P_ge7`.
- [`Erdos504/PlanarPivotDepth.lean`](Erdos504/PlanarPivotDepth.lean): Saturated real pivot counting closure and depth-2 bridges.
- [`Erdos504/PlanarRankAndValley.lean`](Erdos504/PlanarRankAndValley.lean): Universal rank identity, bad-bound bridge, and full-grid planar charge identity.
- [`Erdos504/PlanarHighestLens.lean`](Erdos504/PlanarHighestLens.lean): Highest-lens $5U$ theorem and adjacent-shift bound.
- [`Erdos504/PlanarArcCover.lean`](Erdos504/PlanarArcCover.lean): Arc-cover double count and window split $\lvert S \rvert \le 4U + \lvert P_\theta \cup V_\theta \rvert$.
- [`Erdos504/PlanarKraft.lean`](Erdos504/PlanarKraft.lean): Multi-arc Kraft bound, $(2, 2, 1)$ cover bound, and $u$-cone chain covers.
- [`Erdos504/Track3Scope.lean`](Erdos504/Track3Scope.lean): Hull-edge $+\varepsilon$ cell definitions, butterfly cut accounting, and `sendov_all_n_of_T3` / `sendov_all_n_of_A19`.
- [`Erdos504/NoBaseBridges.lean`](Erdos504/NoBaseBridges.lean): Longest hull-edge $+\varepsilon$ cell existence, wing bounds, and `sendov_of_no_base` / `sendov_of_wt3`.
- [`Erdos504/Sendov504.lean`](Erdos504/Sendov504.lean): Unified conditional $n \ge 7$ Sendov adapters.

### Site-Weight Cluster Collapse and Minimum-Counterexample Stack
- [`Erdos504/SiteWeight.lean`](Erdos504/SiteWeight.lean): Site slot counts, site weight, and cluster collapse conditional on packing.
- [`Erdos504/SiteWeightPacking.lean`](Erdos504/SiteWeightPacking.lean): Fixed-pencil packing and unconditional cluster collapse.
- [`Erdos504/SiteWeightSharp.lean`](Erdos504/SiteWeightSharp.lean): Unconditional two-sharp site cap (`two_sharp_cap`) and sharp-wedge angle bounds.
- [`Erdos504/SiteWeightSix.lean`](Erdos504/SiteWeightSix.lean): Deletion monotonicity, five-site cap framework, and zero-sharp six-site reduction.
- [`Erdos504/SiteWeightPolar.lean`](Erdos504/SiteWeightPolar.lean): Polar internal high sides and unconditional five-site cap (`siteWeight_card_five`).
- [`Erdos504/SiteWeightReduce.lean`](Erdos504/SiteWeightReduce.lean): Hereditary high-count and six-/seven-site reduction wrappers.
- [`Erdos504/SiteWeightEndpoint.lean`](Erdos504/SiteWeightEndpoint.lean): Polar high endpoint theorem and sharp-plus-high / seven-site caps.
- [`Erdos504/SiteWeightSixProof.lean`](Erdos504/SiteWeightSixProof.lean): Five-high exclusion for $n \ge 6$, unconditional six-site cap (`siteWeight_card_six_ge6`), and `card_high_le_four_ge6`.
- [`Erdos504/SiteWeightInsMinScope.lean`](Erdos504/SiteWeightInsMinScope.lean): Minimum counterexample package (`insMinPackage`) and `sendov_all_n_of_no_min_counterexample`.

### Research Frontier Notes & Checksums
- [`RESEARCH_NOTES.md`](RESEARCH_NOTES.md): Open Band 2 frontier ($n \ge 7$), verified refutations, and open research directions.
- [`MANIFEST.sha256`](MANIFEST.sha256): SHA-256 checksums for all tracked source and documentation files.

---

## Build and Verification

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`.

1. Verify file checksums:
   ```bash
   sha256sum -c --strict MANIFEST.sha256
   ```
2. Build all 40 modules:
   ```bash
   lake build
   ```
3. Replay the external Lean kernel checker module-by-module across all 40 declaration-bearing modules (checking the empty root barrel `Erdos504` monolithically loads the full transitive Mathlib environment into one process; per-module replay checks every declaration at $\approx 3.2\;\text{GiB}$ peak RAM):
   ```bash
   for f in Erdos504/*.lean; do
     lake env leanchecker "Erdos504.$(basename "$f" .lean)" || exit 1
   done
   ```

Every exported theorem across all 40 modules depends exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## Citation and Contact

- **Author:** Christopher Hamilton, O.D. — [Overview & Write-Ups](https://hamiltoneyeinc.github.io/) · `christopherhamiltonresearch@gmail.com`
- **Zenodo Concept DOI:** [`10.5281/zenodo.24760130`](https://doi.org/10.5281/zenodo.24760130) (`v0.1.0`: [`10.5281/zenodo.24760131`](https://doi.org/10.5281/zenodo.24760131)) — see [`CITATION.cff`](CITATION.cff) and [`AUTHORS.md`](AUTHORS.md).

```bibtex
@software{hamilton2026erdos504lean,
  author       = {Hamilton, Christopher},
  title        = {erdos504-lean: Partial Pure-Kernel Lean 4 Formalization toward Erd\H{o}s Problem \#504},
  version      = {0.2.0},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.24760130},
  url          = {https://github.com/hamiltoneyeinc/erdos504-lean}
}
```
