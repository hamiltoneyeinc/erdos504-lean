# Erdős Problem #504 (Blumenthal's Minimax Angle Problem) — Partial Pure-Kernel Lean 4 Formalization

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24760130.svg)](https://doi.org/10.5281/zenodo.24760130)

Pure-kernel **Lean 4.33.1** + **Mathlib v4.33.1** partial formalization toward **Erdős Problem #504** (Blumenthal's minimax-angle problem, `FormalConjectures/ErdosProblems/504.lean`, `JSP-000404`).

> **Honest completeness notice:** **No `JSP-000404` award claim is made.** Every theorem in this repository is proved without `sorry`, `admit`, custom axioms, `native_decide`, or `bv_decide`, depending strictly on `[propext, Classical.choice, Quot.sound]` and independently replayed by `leanchecker`.
>
> As documented in [`TheJustinSunPrize/awards#5656`](https://github.com/TheJustinSunPrize/awards/issues/5656), Sendov's 1995 lower bound for general non-dyadic $N \ge 17$ has an unresolved gap in Lemma 4.1. This repository proves **all 5 classical theorems** of `504.lean` (including the $2^n - 1$ endpoint), **all of Sendov's Band 1 for every $n \ge 3$**, **the entire upper half of Band 2 ($3 \cdot 2^{n-2} < N \le 2^n$) for every $n \ge 3$**, **complete Sendov for $N \le 16$**, and isolates the sole remaining open band ($5 \cdot 2^{n-3} < N \le 3 \cdot 2^{n-2}$, $n \ge 5$) to a single finite combinatorial theorem via `Erdos504.sendov_of_tb_bound` alongside new planar and transversal reductions. **It does not claim the full Sendov theorem for all $N$ ($n \ge 5$) and is published strictly as a partial open-research formalization and verified milestone.**

---

## Verified Theorems

All exported declarations below are in pure-kernel Lean 4.33.1 with strictly `[propext, Classical.choice, Quot.sound]`:

### 1. Verbatim `FormalConjectures/ErdosProblems/504.lean` Theorems
| Declaration | Statement |
|---|---|
| `Erdos504.erdos_504` | For all $n \ge 3$, $\mathrm{minimaxAngle}(2^n) = (1 - 1/n)\pi$ |
| `Erdos504.erdos_504.variants.endpoint` | For all $n \ge 3$, $\mathrm{minimaxAngle}(2^n - 1) = (1 - 1/n)\pi$ |
| `Erdos504.erdos_504.variants.erdos_szekeres_1960` | Strict Erdős–Szekeres lower bound at $N = 2^n$ ($n \ge 3$) |
| `Erdos504.erdos_504.variants.szekeres_lower` | Szekeres strict lower bound for $N > 2^n$ ($n \ge 1$) |
| `Erdos504.erdos_504.variants.szekeres_upper` | Szekeres $\varepsilon$-sharp upper construction for $N = 2^t$ ($t \ge 1$) |

### 2. Sendov Band Theorems (All $n \ge 3$) & Small Cases
| Declaration | Statement |
|---|---|
| `Erdos504.sendov_band_one` | **Band 1 (all $n \ge 3$):** $2^{n-1} < N \le 2^{n-1} + 2^{n-3} \implies \mathrm{minimaxAngle}(N) = (1 - \frac{2}{2n-1})\pi$ |
| `Erdos504.sendov_band_two_upper_half` | **Band 2 upper half (all $n \ge 3$):** $3 \cdot 2^{n-2} < N \le 2^n \implies \mathrm{minimaxAngle}(N) = (1 - \frac{1}{n})\pi$ |
| `Erdos504.sendov_n3`, `Erdos504.sendov_n4` | Complete Sendov formula for $n = 3$ ($5 \le N \le 8$) and $n = 4$ ($9 \le N \le 16$) |
| `Erdos504.alpha_three`, `Erdos504.alpha_four` | Exact small cases $\alpha_3 = \pi/3$, $\alpha_4 = \pi/2$ |
| `Erdos504.minimaxAngle_eq_minimaxAngleR2` | Linear isometry bridge $`\mathbb{C} \simeq_{\ell_i} \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)`$ preserving `minimaxAngle` |

### 3. Exact Reductions & New Structural Theorems for the Remaining Open Band
| Declaration | Statement |
|---|---|
| `Erdos504.sendov_of_tb_bound` | Exact 1-line bridge reducing full `erdos_504.variants.sendov` to `TBConfig K (2*n - 1) → K ≤ 2^(n-1) + 2^(n-3)` |
| `Erdos504.Crossing.exists_critical_winding_one` | For $k \ge 1$ and $\lvert S \rvert > 2^k$ with strict angle deficit $\alpha$ ($2\pi \le (2k+2)\alpha$), the planar crossing graph has a saturated winding-one walk of weight $2k+1$ |
| `Erdos504.Crossing.exists_separated_critical_winding_one` | Under the same hypotheses ($k \ge 1$, $\lvert S \rvert > 2^k$, $2\pi \le (2k+2)\alpha$, strict angle bound $\alpha$), there is a saturated winding-one walk whose piecewise-sine trace $Y(t)$ never meets its antipodal image $-Y(t+\pi)$ |
| `Erdos504.Crossing.TBConfig.card_le_three_mul_two_pow` | Word-free odd-circumference bound: `TBConfig N (2*n - 1) → N ≤ 3 * 2^(n-2)` (all $n \ge 2$) |
| `Erdos504.Crossing.TBConfig.card_le_two_pow_add_transversal` | Three-label triangle-transversal bound: $N \le 2^{n-1} + \lvert T \rvert$ for any transversal $T$ of $\{0,1,2\}$-chains (all $n \ge 3$) |
| `Erdos504.Crossing.TBConfig.card_le_two_pow_add_forced` | Forced-flip bound: $`N \le 2^{n-1} + \lvert T_0^+ \rvert + \lvert T_0^- \rvert`$ with $`\lvert T_0^\pm \rvert \le 2^{n-3}`$ (all $n \ge 3$) |
| `Erdos504.Crossing.TBConfig.card_le_sendov_of_one_sided_forced` | Forced Case 1 theorem: if $`T_0^+ = \emptyset \lor T_0^- = \emptyset`$, then $N \le 2^{n-1} + 2^{n-3}$ (all $n \ge 3$) |

---

## Architecture

- [`Erdos504/Defs.lean`](Erdos504/Defs.lean): `minimaxAngle` definition matching `FormalConjectures/ErdosProblems/504.lean`.
- [`Erdos504/Angles.lean`](Erdos504/Angles.lean): Planar direction angles, sine waves $y_p(t) = \operatorname{Re}(p e^{-it})$, and crossing-angle identities.
- [`Erdos504/SmallCases.lean`](Erdos504/SmallCases.lean): Exact values for $N = 3, 4$.
- [`Erdos504/Upper.lean`](Erdos504/Upper.lean): Szekeres ($2^t$) and Sendov ($5 \cdot 2^{n-3}$) $\varepsilon$-sharp constructions.
- [`Erdos504/CrossingPotential.lean`](Erdos504/CrossingPotential.lean): Directed crossing graph, piecewise-sine-wave uncrossing, Bellman–Ford antipodal potential, `TBConfig` extraction, even-circumference bound, `first_band_lower`, `second_band_to_tb`, and `exists_separated_critical_winding_one`.
- [`Erdos504/TransversalReduction.lean`](Erdos504/TransversalReduction.lean): Three-label triangle-transversal bound, forced-flip classes $T_0^\pm$, and the Forced Case 1 theorem for all $n \ge 3$.
- [`Erdos504/ErdosSzekeresStrict.lean`](Erdos504/ErdosSzekeresStrict.lean): Strict Erdős–Szekeres bound at $N = 2^n$ ($n \ge 3$).
- [`Erdos504/BooleanProjection.lean`](Erdos504/BooleanProjection.lean): Anti-periodic Boolean projection proving `TBConfig K 5 → K ≤ 5` and `TBConfig K 7 → K ≤ 10`.
- [`Erdos504/SemanticBridge.lean`](Erdos504/SemanticBridge.lean): Isometry invariance of `minimaxAngle` between `ℂ` and `EuclideanSpace ℝ (Fin 2)`.
- [`Erdos504/Main.lean`](Erdos504/Main.lean): Verbatim public theorem exports and `sendov_of_tb_bound`.
- [`RESEARCH_NOTES.md`](RESEARCH_NOTES.md): Summary of the open Band 2 lower-half frontier, machine-checked vs. external exploratory notes, and structural reductions.

---

## Build & Verification

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`.

```bash
lake build
lake env lean Erdos504/Main.lean
lake env leanchecker Erdos504.Main
```

Every theorem in `Erdos504.Main`, `Erdos504.CrossingPotential`, `Erdos504.TransversalReduction`, and `Erdos504.SemanticBridge` depends exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## Citation & Contact

- **Author:** Christopher Hamilton, O.D. — [Overview & Write-Ups](https://hamiltoneyeinc.github.io/) · `christopherhamiltonresearch@gmail.com`
- **Zenodo Concept DOI (always resolves to latest version):** [`10.5281/zenodo.24760130`](https://doi.org/10.5281/zenodo.24760130) (`v0.1.0`: [`10.5281/zenodo.24760131`](https://doi.org/10.5281/zenodo.24760131)) — see [`CITATION.cff`](CITATION.cff) and [`AUTHORS.md`](AUTHORS.md).
