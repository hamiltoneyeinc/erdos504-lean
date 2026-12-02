# Research Notes: The Remaining Open Band of Erdős Problem #504

This document records the exact mathematical and computational frontier for the sole remaining open band of Erdős Problem #504 (`FormalConjectures/ErdosProblems/504.lean`, `TheJustinSunPrize/awards#5656`):

$$2^{n-1} + 2^{n-3} < N \le 3 \cdot 2^{n-2} \qquad (n \ge 5).$$

By `Erdos504.sendov_of_tb_bound`, closing the entire all-$N$ Sendov classification reduces to proving:

$$\forall n \ge 3,\ \forall K,\quad \mathrm{TBConfig}\; K\; (2n - 1) \implies K \le 5 \cdot 2^{n-3}.$$

---

## 1. Exact Computational Receipts Through $n = 7$ ($M = 13$, $N \le 128$)

Using anti-periodic Boolean words partitioned by flip count $f \in \{1, 3, 5, \dots\}$ (`V_f`) together with exact lazy-core SAT/CP-SAT refinement under triangle betweenness `(TB)`:

- **$n = 3$ ($M = 5$):** $\max K = 5$ ($|V_1| \le 5$) — proved in Lean (`BooleanProjection.lean`).
- **$n = 4$ ($M = 7$):** $\max K = 10$ ($|V_1| \le 7, |V_3| \le 3$) — proved in Lean (`BooleanProjection.lean`).
- **$n = 5$ ($M = 9$):** $\max K = 20$ ($|V_1| \le 9, |V_3| \le 11$) — verified computationally (Boolean-only without `(TB)` allows $21$).
- **$n = 6$ ($M = 11$):** $\max K = 40$ ($|V_1| \le 11, |V_3| \le 26, |V_5| \le 3$) — verified computationally (Boolean-only allows $41$).
- **$n = 7$ ($M = 13$):** $\max K = 80$ ($|V_1| \le 13, |V_3| \le 50, |V_5| \le 17$) — verified computationally layer-by-layer (Boolean-only allows $\ge 87$).

Across all 11 tested $(n, f)$ pairs through $n = 7$, the exact flip-layer formula

$$|V_f| \le 2\binom{n-1}{f} + \binom{n-2}{f-1} = [x^f](2 + 3x)(1 + x)^{n-2}$$

holds with equality on Sendov's construction.

---

## 2. Structural Theorems & Reductions

1. **Planar Critical-Walk Separation (`Erdos504.Crossing.exists_separated_critical_winding_one`, proved in Lean):**
   Whenever $|S| > 2^{n-1}$ and every angle in $S \subset \mathbb{C}$ is $< (1 - 1/n)\pi$, the planar crossing graph contains a winding-one walk of weight $2n - 1$ whose piecewise-sine trace $Y(t)$ never meets its antipodal image $-Y(t + \pi)$.
2. **Three-Label Triangle-Transversal Bound (`Erdos504.TransversalReduction`, proved in Lean):**
   For every cyclic 3-label window $W_c = \{c, c+1, c+2\}$,
   $$N \le 2^{n-1} + \tau(W_c) \le 2^{n-1} + |T_c^+| + |T_c^-|,$$
   with $|T_c^+| \le 2^{n-3}$ and $|T_c^-| \le 2^{n-3}$ individually. In particular, **Forced Case 1** ($\exists c,\ T_c^+ = \emptyset \lor T_c^- = \emptyset$) immediately implies $N \le 5 \cdot 2^{n-3}$.
3. **Locked-Triangle Transversal Refinement (hand-proved):**
   At any fixed rotation $c$, applying the one-shot even-edge tight-closure push leaves only locked window triangles $\mathcal{L}_c$ (where the label-2 leg reaches label $M - 1$ along tight weight-0/weight-2 arrows), yielding
   $$N \le 2^{n-1} + \tau(\mathcal{L}_c), \qquad \tau(\mathcal{L}_c) \le \min\{\tau(W_c),\ \nu(G_{\mathrm{low}}(c))\}.$$
4. **Balanced-Cycle All-Rotations Fixed-Point Theorem (hand-proved):**
   Under the lifted difference constraints for palette size $M$, iterating all-rotations non-locked $+1$ pushes converges to the unique fixed point $x^\infty_e = x_e + \operatorname{dist}_s(e, H)$ if and only if the set $H$ of balanced-cycle edges (`2r = Mk`) is nonempty. By `exists_separated_critical_winding_one`, $H \ne \emptyset$ holds automatically for planar $S \subset \mathbb{C}$ with $|S| > 2^{n-1}$.
5. **Exact Seam-Repair Criterion (hand-proved):**
   For odd $M = 2n - 1$, deleting $\{c, c+1\}$ from any $\{c, c+1\}$-independent subset $U$ admits a role-preserving valid relabeling into `TBConfig |U| (M - 2)` via $y = x + \mathbf{1}_{\mathrm{Up}} - \mathbf{1}_{\mathrm{Down}}$ if and only if $U$ contains no locked extreme triangle (no same-side locked-low / locked-high pair).

---

## 3. Ruled-Out Shortcuts (Verified Counterexamples)

- **Boolean projection without `(TB)`:** fails at $M = 9$ ($21 > 20$), $M = 11$ ($41 > 40$), $M = 13$ ($\ge 87 > 80$).
- **Raw single-label matching $\min_s \nu(G_s) \le 2^{n-3}$:** fails on a regular 7-gon at $M = 7, N = 7$ ($\nu(G_s) = 3$ for all $s$).
- **Fixed-cut transversal $\tau(\mathcal{L}_0) \le 2^{n-3}$:** fails at $M = 7, N = 8$ ($\tau(\mathcal{L}_0) = 3 > 2$), so cut selection is necessary.
- **Uniform averaging of $|T_c|$ or $\tau(W_c)$ over all $c$:** fails on Sendov's construction (average approaches $1.25 \cdot 2^{n-3}$).
- **Abstract Forced-Case-2 bound $N \le 2^{n-1}$ and fixed-point Forced-Case-1 above $2^{n-1}$:** both refuted by a Lean-checked `M = 11, N = 33` `TBConfig` that remains in Forced Case 2 at its all-rotations $+1$ fixed point (while still satisfying $\min_c \tau(\mathcal{L}_c) = 5 \le 8 = 2^{n-3}$).

---

## 4. Undefeated Open Targets

Proving **any one** of the following for all odd $M = 2n - 1 \ge 5$ (for arbitrary `TBConfig` or for planar `S ⊂ ℂ`) plugs directly into `Erdos504.sendov_of_tb_bound` to complete `erdos_504.variants.sendov`:

1. **Locked-Triangle Transversal Existence:** $\exists c \in \mathbb{Z}/M\mathbb{Z},\ \tau(\mathcal{L}_c) \le 2^{n-3}$ (after an allowable relabeling).
2. **Canonical Seam-Repair Pair (`REPAIR_PAIR`):** $\exists c \in \mathbb{Z}/M\mathbb{Z}$ where both canonical halves $H_1(c), H_0(c)$ avoid a locked extreme triangle (zero counterexamples found across all tested configs through $M = 13$).
3. **Planar Separation to Transversal / Sendov `(W)`:** Leverage `exists_separated_critical_winding_one` (or Sendov's strict-band weighted inequality $F(Q) = \sum 2^{\max(0, \lceil \theta_j/\lambda \rceil - 2)} \le 5 \cdot 2^{n-3}$) directly in $\mathbb{C}$.
