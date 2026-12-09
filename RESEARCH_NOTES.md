# Research Notes: The Remaining Open Band of Erdős Problem #504

This document records the verified frontier for the sole remaining open band of Erdős Problem #504 (`FormalConjectures/ErdosProblems/504.lean`, `TheJustinSunPrize/awards#5656`):

$$5 \cdot 2^{n-3} < N \le \mathrm{uniformStrideCap}(n) < \frac{2^{n+1}}{3} \qquad (n \ge 7;\ \text{e.g., } 81 \le N \le 84 \text{ at } n = 7),$$

strictly tightening the earlier coarse upper bound $3 \cdot 2^{n-2}$ (`sendov_band_two_of_uniform_stride` in `UniformStrideBound.lean` already settles $85 \le N \le 128$ at $n = 7$ and $2^{n+1} \le 3N \le 3 \cdot 2^n$ for all $n \ge 3$).

By `Erdos504.sendov_of_tb_bound`, proving

$$\forall n \ge 7,\ \forall K,\quad \mathrm{TBConfig}\; K\; (2n - 1) \implies K \le 5 \cdot 2^{n-3}$$

closes the entire Sendov classification for all $N$. A direct planar bound $\lvert S \rvert \le 5 \cdot 2^{n-3}$ under $\angle xzy < (1 - 1/n)\pi$ also closes the same band via `minimaxAngle_eq_of_bounds`.

---

## 1. Machine-Checked Results (Lean 4.33.1, Standard Axioms Only)

This repository proves every item below across 40 declaration-bearing modules with strictly `[propext, Classical.choice, Quot.sound]` and zero escape hatches:

- **Complete Sendov for $N \le 64$:** `sendov_n3` ($N \le 8$), `sendov_n4` ($N \le 16$), `sendov_n5` ($N \le 32$, `SendovN5.lean`), and `sendov_n6` ($N \le 64$, `SendovN6.lean`).
- **All $n \ge 3$, Band 1:** `sendov_band_one` ($2^{n-1} < N \le 5 \cdot 2^{n-3}$).
- **All $n \ge 3$, Band 2 upper range:** `sendov_band_two_upper_half` ($3 \cdot 2^{n-2} < N \le 2^n$), `tbConfig_three_mul_card_lt_two_pow` ($3N < 2^{n+1}$), and `sendov_band_two_of_uniform_stride` / `sendov_band_two_of_two_pow_div_three` ($\mathrm{uniformStrideCap}(n) < N \le 2^n$, `UniformStrideBound.lean`).
- **All $n \ge 3$, cyclic rotation and `C1` compression:** `TBConfig.rotate`, `bWord_rotate`, and `tbConfig_bWindow_compress` ($B_s$ gap-2 compression for all odd $M \ge 7$, `RotationAndCompression.lean`).
- **All odd $M \ge 5$, exact `C2` polarity relabeling and halving bridge:** `tbConfig_of_potentials` (`CompressionPotentials` iff) and `sendov_all_n_of_rotatedHalving` (`ChartCompression.lean`).
- **All $n \ge 3$, planar critical-walk separation and Forced Case 1:** `exists_separated_critical_winding_one` (`CrossingPotential.lean`), `card_le_sendov_of_one_sided_forced` (`TransversalReduction.lean`), and one-step flip bounds (`TBFlipBound.lean`).
- **All $n \ge 3$, sharp-apex planar bound:** `card_le_three_mul_add_one_of_sharp_apex` ($\lvert Q \rvert \le 3 \cdot 2^{n-3} + 1$, `OneSharpBound.lean`).
- **Site-weight cluster caps ($n \ge 6$) and minimum-counterexample reduction:** unconditional five- and six-site caps (`siteWeight_card_five`, `siteWeight_card_six_ge6`, `card_high_le_four_ge6`), two-sharp cap (`two_sharp_cap`), and `sendov_all_n_of_no_min_counterexample` (`SiteWeight*.lean`).
- **Planar-window and arc-cover conditional bridges ($n \ge 7$):** `sendov_of_no_base`, `sendov_of_wt3` (`NoBaseBridges.lean`), `sendov_all_n_of_LH1_ge7` (`PlanarStar.lean`), `sendov_all_n_of_P_ge7` (`PlanarTheoremX.lean`), `sendov_all_n_of_T3`, `sendov_all_n_of_A19` (`Track3Scope.lean`), and multi-arc / $(2,2,1)$ cover adapters (`PlanarKraft.lean`, `PlanarArcCover.lean`, `Sendov504.lean`).

---

## 2. Unformalized Off-Repo Research Notes (External Python / SAT / LRAT, Not Bundled Here)

The items in this section summarize separate external research calculations and proofs recorded outside this repository. They are **not** formalized in Lean and their SAT/LRAT proof files are **not** bundled in this repository; they are included solely as mathematical context for the open $n \ge 7$ frontier:

1. **Linear `C2`-obstruction witness bound ($3M + 3$ vertices):** In fixed chart `0` at any odd width $M \ge 5$, every failing `C2` subset contains an induced failing subset of at most $3M + 3$ vertices. Every equal-tag run $(u,v) \to \dots \to (u',v')$ collapses via threshold order $<_d$ to at most two arrows through $(u,v')$. Consequently, unrestricted fixed-chart splitting is equivalent to 2-coloring a hypergraph whose hyperedges have size at most $3M + 3$.
2. **Compactness for 2-bit XOR splitting (`H3`):** If `H3` ($\exists (s,t)$ such that $b_v(s) \oplus b_v(t)$ splits $V$ into two `C2`-valid halves in chart `0`) fails at width $M$, it fails on an induced subconfiguration of size at most $9(M+1)\binom{M}{2}$.
3. **LRAT proof for `H3` at $M = 7$ (all $K$):** Every `TBConfig K 7` admits a circular distance-2 XOR split in chart `0` (CaDiCaL UNSAT, 35,021 LRAT proof steps replayed). Across 760 rotated controls and 17,277 frontier matrices ($M = 7..21$, up to $N = 160$), `H3` passed 100% (`18,037/18,037`).
4. **Discrete `Lemma Omega` density range:** For every $n \ge 5$, canonical discrete `Lemma Omega` ($\exists t,\ \max(\lvert \mathrm{Flat}0_t \rvert, \lvert \mathrm{Flat}1_t \rvert) \ge N - 3 \cdot 2^{n-3}$) holds unconditionally whenever $1024N < 4875 \cdot 2^{n-3}$ (asymptotically $N \le (4.8 - \varepsilon) \cdot 2^{n-3}$).

---

## 3. Verified Refutations and Dead Ends (Do Not Retry)

Independent exact witnesses refute every strategy below:

- **Sean Hiseman's Partition Half Lemma ($\exists c,\ \chi(H_c) \le 2$) and Conjecture `(b)`:** Refuted at $K = 11, N = 19$ and $K = 21, N = 105$. Every class contains a 5-vertex complete $K_5^{(3)}$ flat-triple core.
- **Gate `G3` (fixed-cut and mixed-cut adjacent-pair seam repair):** Refuted at $M = 9, N = 16$.
- **Tag-only `H3` relabeling** ($`y(e) = F_c(a(e))`$): Refuted at $M = 9, N = 16$ (`0/36` XOR pairs admit tag-only maps on both sides, while `9/36` pass full edge-level `C2`).
- **Two-cut incompatibility:** For every odd $M \ge 7$ and every distinct pair $\{s, t\}$, there exists a `TBConfig` where both cuts $s$ and $t$ fail `C2`.
- **Single-loop obstruction `C3`:** Refuted at $M = 9, N = 6$.
- **Heavy-Walk Closure Conjecture converse:** Refuted on the $M = 11, N = 19$ witness at cut $s = 7$ (zero strict heavy walks, yet all 11 rotated charts fail `C2`).
- **Simple deterministic chart-0 coloring rules:** `0/231` fixed formulas and peeling rules hit 100% across the 17,277 frontier matrices.
- **Strong real-direction flip cut ($\lvert \mathrm{Flip}_\theta \rvert \le 2^{n-3}$):** Refuted on generic perturbed planar Sendov configurations at $n = 4, 5, 6$ ($\min_\theta \lvert \mathrm{Flip}_\theta \rvert = 3, 5, 9 > 2, 4, 8$).
- **Uniform averaging and 1-flip cut selection for `Lemma Omega`:** At $n = 8, N = 160$, the 15 cuts have larger flat class $64$ on 11 cuts and $56$ on 4 cuts (mean $928/15 < 64$). All 15 rotations share the same multiset of 1-flip words while the 4 bad cuts rotate through every position.
- **Bad-set monotonicity, common-bit or greedy Pascal pivots ($M = 45, N = 130$), and pure word-measure LPs without `(TB)`.**

---

## 4. Open Frontier Directions ($n \ge 7$)

1. **Unrestricted single-chart hypergraph 2-coloring and `H3` (primary combinatorial lead):** Prove that the $(\le 3M + 3)$-uniform chart-0 `C2`-obstruction hypergraph is 2-colorable for every `TBConfig` (or prove `H3` on configurations of size at most $9(M+1)\binom{M}{2}$). Either proof implies $F(M) \le 2 F(M - 2)$ and closes all $n \ge 7$ via `ChartCompression.lean`.
2. **Non-averaging cut selection for `Lemma Omega`:** Bridge the 4% gap between $4.8 \cdot 2^{n-3}$ and $5 \cdot 2^{n-3} + 1$ by choosing a cut using higher-flip or global structure (not cut averaging and not 1-flip counts).
3. **Direct planar geometry and site-weight exclusion in $\mathbb{C}$:** Exclude minimum site-weight counterexamples at $n \ge 7$ (`SiteWeightInsMinScope.lean`), prove the hull-edge pivot / `WT3` bound (`NoBaseBridges.lean`), or bound $\lvert S \rvert \le 5 \cdot 2^{n-3}$ directly from `exists_separated_critical_winding_one`.
