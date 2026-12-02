# Research Notes: The Remaining Open Band of Erdős Problem #504

This document records the exact mathematical frontier for the sole remaining open band of Erdős Problem #504 (`FormalConjectures/ErdosProblems/504.lean`, `TheJustinSunPrize/awards#5656`):

$$2^{n-1} + 2^{n-3} < N \le 3 \cdot 2^{n-2} \qquad (n \ge 5).$$

By `Erdos504.sendov_of_tb_bound`, a universal `TBConfig` bound

$$\forall n \ge 3,\ \forall K,\quad \mathrm{TBConfig}\; K\; (2n - 1) \implies K \le 5 \cdot 2^{n-3}$$

closes the entire Sendov classification for all $N$ (and a direct planar bound $\lvert S \rvert \le 5 \cdot 2^{n-3}$ under the strict angle hypothesis $\angle xzy < (1 - 1/n)\pi$ closes the same band directly via `minimaxAngle_eq_of_bounds`, without factoring through arbitrary `TBConfig`s).

---

## 1. Machine-Checked vs. Exploratory Status

### Machine-Checked in This Commit (Lean 4.33.1, Standard Axioms Only)
- **$n = 3$ ($M = 5$):** `TBConfig K 5 → K ≤ 5` (`BooleanProjection.lean`), closing `sendov_n3` ($5 \le N \le 8$).
- **$n = 4$ ($M = 7$):** `TBConfig K 7 → K ≤ 10` (`BooleanProjection.lean`), closing `sendov_n4` ($9 \le N \le 16$).
- **All $n \ge 3$, Band 1:** `sendov_band_one` via `Crossing.first_band_lower` ($2^{n-1} < N \le 5 \cdot 2^{n-3}$).
- **All $n \ge 3$, Band 2 upper half:** `sendov_band_two_upper_half` via `TBConfig.card_le_three_mul_two_pow` ($3 \cdot 2^{n-2} < N \le 2^n$).
- **All $n \ge 3$, planar critical-walk separation:** `Crossing.exists_critical_winding_one` and `Crossing.exists_separated_critical_winding_one` (for $k \ge 1$, $\lvert S \rvert > 2^k$, and `StrictAngleBound α S` with $2\pi \le (2k + 2)\alpha$).
- **All $n \ge 3$, fixed-window transversal and Forced Case 1:** `TransversalReduction.lean` proves, for the initial 3-label window $W_0 = \{0, 1, 2\}$ in the given vertex order:
  - `TBConfig.card_le_two_pow_add_transversal`: $N \le 2^{n-1} + \lvert T \rvert$ for any transversal $T$ of $\{0,1,2\}$-chains;
  - `TBConfig.forcedPos_card_le`, `TBConfig.forcedNeg_card_le`: $`\lvert T_0^+ \rvert \le 2^{n-3}`$ and $`\lvert T_0^- \rvert \le 2^{n-3}`$;
  - `TBConfig.card_le_two_pow_add_forced`: $`N \le 2^{n-1} + \lvert T_0^+ \rvert + \lvert T_0^- \rvert`$;
  - `TBConfig.card_le_sendov_of_one_sided_forced`: $`T_0^+ = \emptyset \lor T_0^- = \emptyset \implies N \le 2^{n-1} + 2^{n-3}`$.

### External Exploratory Notes (Not Machine-Checked by This Commit)
During off-repo computational exploration with external SAT/CP-SAT solvers (not bundled in this Lean commit and not relied upon by any theorem here):
- Exact `TBConfig K (2n - 1)` maxima observed across flip-count layers $V_f$ were $K \le 20$ at $n = 5$ ($M = 9$), $K \le 40$ at $n = 6$ ($M = 11$), and $K \le 80$ at $n = 7$ ($M = 13$), matching $`\lvert V_f \rvert \le 2\binom{n-1}{f} + \binom{n-2}{f-1}`$ across all 11 tested $(n, f)$ pairs (whereas Boolean projection without `(TB)` exceeded $5 \cdot 2^{n-3}$ starting at $M = 9$ with $21 > 20$).
- An external $M = 11, N = 33$ abstract `TBConfig` was found that has both forced turn signs nonempty at all 11 rotated cuts even at its all-rotations $+1$ fixed point, indicating that neither "Forced Case 2 $\implies N \le 2^{n-1}$" nor "fixed point above $2^{n-1} \implies$ Forced Case 1" holds for arbitrary abstract `TBConfig`s.

---

## 2. Structural Reductions Beyond This Commit (Hand-Proved Research Frontier)

The following reductions are not yet formalized in Lean and describe the sharpest open avenues:

1. **Cyclic Rotation Extension of `TransversalReduction`:**
   For any `C : TBConfig N M`, shifting antipodal directed labels $R(u,v) \in \mathbb{Z}/2M\mathbb{Z}$ by $-c$ and reordering vertices by the threshold linear order $\prec_c$ produces a rotated configuration `C_c : TBConfig N M`. Applying `TransversalReduction` to `C_c` yields the corresponding inequality $`N \le 2^{n-1} + \tau(W_c) \le 2^{n-1} + \lvert T_c^+ \rvert + \lvert T_c^- \rvert`$ at each cyclic 3-label window $W_c$ (note that the vertex order changes with $c$; keeping the original order without re-sorting is invalid).
2. **Locked-Triangle Transversal Refinement:**
   At a fixed rotation $c$, raising all even edges below $M - 1$ that cannot reach label $M - 1$ along tight weight-0/weight-2 arrows by $+1$ yields a valid relabeling whose remaining $\{0,1,2\}$-chains are precisely the locked window triangles $\mathcal{L}_c$, giving $`N \le 2^{n-1} + \tau(\mathcal{L}_c)`$ with $`\tau(\mathcal{L}_c) \le \min\{\tau(W_c), \nu(G_{\mathrm{low}}(c))\}`$.
3. **Balanced-Cycle All-Rotations Fixed Point:**
   Under lifted integer edge variables for palette size $M$, iterating all-rotations non-locked $+1$ pushes converges to the unique fixed point $`x^\infty_e = x_e + \operatorname{dist}_s(e, H)`$ iff the set $H$ of balanced-cycle edges (`2r = Mk`) is nonempty. For a planar point set $S \subset \mathbb{C}$ satisfying both $\lvert S \rvert > 2^{n-1}$ and the strict angle hypothesis $\forall x,z,y \in S\text{ distinct},\ \angle xzy < (1 - 1/n)\pi$, `Crossing.exists_separated_critical_winding_one` guarantees a saturated winding-one walk of weight $2n - 1$, yielding $H \ne \emptyset$.
4. **Exact Seam-Repair Criterion:**
   For odd $M = 2n - 1$, deleting $\{c, c+1\}$ from any $\{c, c+1\}$-independent subset $U$ admits a role-preserving valid relabeling into `TBConfig |U| (M - 2)` via $`y = x + \mathbf{1}_{\mathrm{Up}} - \mathbf{1}_{\mathrm{Down}}`$ iff $U$ contains no locked extreme triangle (no same-side locked-low / locked-high pair).

---

## 3. Undefeated Open Targets

1. **Combinatorial route (plugs directly into `Erdos504.sendov_of_tb_bound`):**
   - Prove that every `TBConfig N (2n - 1)` admits an allowable relabeling and rotated cut $c$ with $`\tau(\mathcal{L}_c) \le 2^{n-3}`$, **or**
   - Prove that every `TBConfig N (2n - 1)` admits a rotated cut $c$ where both canonical halves $`H_1(c), H_0(c)`$ avoid a locked extreme triangle (yielding $F(2n - 1) \le 2 F(2n - 3)$ by induction from $n = 3$).
2. **Direct planar geometry route (closes Band 2 directly via `minimaxAngle_eq_of_bounds`, bypassing `TBConfig`):**
   - Leverage `Crossing.exists_separated_critical_winding_one` directly in $\mathbb{C}$ to bound $\lvert S \rvert \le 5 \cdot 2^{n-3}$ under $\angle xzy < (1 - 1/n)\pi$, **or**
   - Prove the strict-band weighted inequality $`F(Q) = \sum_{q \in Q} 2^{\max(0, \lceil \theta_j/\lambda \rceil - 2)} \le 5 \cdot 2^{n-3}`$ for planar point sets $Q \subset \mathbb{C}$.
