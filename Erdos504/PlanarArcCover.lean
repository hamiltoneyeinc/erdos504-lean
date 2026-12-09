import Erdos504.PlanarCore

/-!
# Arc-cover double count and the window split `|S| ≤ 4U + |P_θ ∪ V_θ|`

Write `u = π / n` and `U = 2 ^ (n - 3)`.

* `card_mul_le_of_arc_cover`: if weighted arc-free subsets `F i` of a valid set `S` cover every
  point of `S` with total weight at least `D`, then `D * |S|` is at most the weighted sum of the
  arc-free bounds `2 ^ (n - 2 - j i)` (`card_le_of_arc_free`).
* `card_le_five_mul_of_arc_cover`: cost at most `5 * U * D` gives `|S| ≤ 5U`.
* `card_le_five_mul_of_tau_r_cover`: the same with widths `j i ≤ n - 4` and the cost written as
  `w i * 2 ^ (n - 4 - j i) * 4`, that is `c_j = 2 / 2 ^ j` in units of `U`.
* `PVSet`, `mem_PVSet`: the points with an incoming and an outgoing `J_θ` neighbour; this is the
  set `R` of `PlanarWindow`.
* `card_le_four_mul_add_pv`: `|S| ≤ 4U + |PVSet n S θ|` for every direction `θ`, from the
  banked window bound `planar_window_bound` (P6).
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing

/-- **Arc-cover double count.** Each `F i ⊆ S` avoids the open arc of width `(j i + 2) u` at
`θ i`, and the weights `w i` cover every point of `S` at least `D` times. -/
theorem card_mul_le_of_arc_cover {n : ℕ} {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {ι : Type*} (I : Finset ι) (D : ℕ) (j : ι → ℕ) (θ : ι → ℝ) (F : ι → Finset ℂ) (w : ι → ℕ)
    (hj : ∀ i ∈ I, j i + 3 ≤ n) (hFS : ∀ i ∈ I, F i ⊆ S)
    (hF : ∀ i ∈ I, ∀ p ∈ F i, ∀ q ∈ F i, p ≠ q → ¬ InArc n (j i) (θ i) (q - p))
    (hcov : ∀ x ∈ S, D ≤ ∑ i ∈ I, if x ∈ F i then w i else 0) :
    S.card * D ≤ ∑ i ∈ I, w i * 2 ^ (n - 2 - j i) :=
  calc S.card * D = ∑ _x ∈ S, D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, ∑ i ∈ I, if x ∈ F i then w i else 0 := Finset.sum_le_sum hcov
    _ = ∑ i ∈ I, w i * (F i).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hFS i hi), Finset.sum_const,
        smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ I, w i * 2 ^ (n - 2 - j i) := Finset.sum_le_sum fun i hi =>
      Nat.mul_le_mul_left _ (card_le_of_arc_free (hj i hi) (F i)
        (strictAngleBound_mono hB (hFS i hi)) (θ i) (hF i hi))

/-- **Arc-cover `5U` bound.** Total cost `∑ (w i / D) * 2 ^ (n - 2 - j i) ≤ 5U`, cleared of
denominators, gives `|S| ≤ 5U`. -/
theorem card_le_five_mul_of_arc_cover {n : ℕ} {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {ι : Type*} (I : Finset ι) {D : ℕ} (hD : 0 < D) (j : ι → ℕ) (θ : ι → ℝ)
    (F : ι → Finset ℂ) (w : ι → ℕ) (hj : ∀ i ∈ I, j i + 3 ≤ n) (hFS : ∀ i ∈ I, F i ⊆ S)
    (hF : ∀ i ∈ I, ∀ p ∈ F i, ∀ q ∈ F i, p ≠ q → ¬ InArc n (j i) (θ i) (q - p))
    (hcov : ∀ x ∈ S, D ≤ ∑ i ∈ I, if x ∈ F i then w i else 0)
    (hcost : ∑ i ∈ I, w i * 2 ^ (n - 2 - j i) ≤ 5 * 2 ^ (n - 3) * D) :
    S.card ≤ 5 * 2 ^ (n - 3) :=
  Nat.le_of_mul_le_mul_right ((card_mul_le_of_arc_cover hB I D j θ F w hj hFS hF hcov).trans hcost)
    hD

/-- **`τ_r` cover bound.** Widths `j i ≤ n - 4` with cost `c_j = 2 / 2 ^ j` (in units of `U`)
summing to at most `5` give `|S| ≤ 5U`; `j i = n - 4` is the cost `4 * w i`. -/
theorem card_le_five_mul_of_tau_r_cover {n : ℕ} {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {ι : Type*} (I : Finset ι) {D : ℕ} (hD : 0 < D)
    (j : ι → ℕ) (θ : ι → ℝ) (F : ι → Finset ℂ) (w : ι → ℕ) (hj : ∀ i ∈ I, j i + 4 ≤ n)
    (hFS : ∀ i ∈ I, F i ⊆ S)
    (hF : ∀ i ∈ I, ∀ p ∈ F i, ∀ q ∈ F i, p ≠ q → ¬ InArc n (j i) (θ i) (q - p))
    (hcov : ∀ x ∈ S, D ≤ ∑ i ∈ I, if x ∈ F i then w i else 0)
    (hcost : ∑ i ∈ I, w i * 2 ^ (n - 4 - j i) * 4 ≤ 5 * 2 ^ (n - 3) * D) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  refine card_le_five_mul_of_arc_cover hB I hD j θ F w (fun i hi => by have := hj i hi; omega)
    hFS hF hcov (le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) hcost)
  rw [show n - 2 - j i = n - 4 - j i + 2 by have := hj i hi; omega, pow_add, mul_assoc]
  rfl

/-- `P_θ ∪ V_θ`: the points with an incoming and an outgoing `J_θ` neighbour. It is the set `R`
of points with both a down event and an up event. -/
noncomputable abbrev PVSet (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Finset ℂ := R S n θ

lemma mem_PVSet {n : ℕ} {S : Finset ℂ} {θ : ℝ} {x : ℂ} :
    x ∈ PVSet n S θ ↔ x ∈ S ∧ (∃ a ∈ S, a ≠ x ∧ InWindow n θ (x - a)) ∧
      ∃ b ∈ S, b ≠ x ∧ InWindow n θ (b - x) := by
  rw [mem_R, UpEvent, DownEvent, and_comm (a := ∃ _ ∈ S, _)]

/-- **Window split** (`T6`). For every direction `θ`, the points without an incoming `J_θ`
neighbour and the points with only an incoming one are `J_θ`-free, so `|S| ≤ 4U + |P_θ ∪ V_θ|`. -/
theorem card_le_four_mul_add_pv {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    S.card ≤ 4 * 2 ^ (n - 3) + (PVSet n S θ).card :=
  (Nat.le_add_right _ _).trans (planar_window_bound hn S hB θ)

end PlanarWindow

end Erdos504
