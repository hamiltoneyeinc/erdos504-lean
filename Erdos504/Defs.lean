import Mathlib

/-!
# Erdős Problem #504 (Blumenthal's Minimax Angle Problem) — Core Definitions

Defines `Erdos504.minimaxAngle` verbatim as in `FormalConjectures/ErdosProblems/504.lean`,
together with elementary supremum and monotonicity helpers.
-/

open Real EuclideanGeometry

namespace Erdos504

/--
The minimax angle $\alpha_N$: the supremum of all $\alpha \in [0, \pi]$ such
that every set of $N$ points of the plane contains three pairwise distinct
points $x, z, y$ with $\angle x z y \ge \alpha$ (angle taken at the middle
point $z$).
-/
noncomputable def minimaxAngle (N : ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc 0 π ∧
    ∀ S : Finset ℂ, S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        α ≤ EuclideanGeometry.angle x z y}

/-- Lower and approximate upper bounds pin down `minimaxAngle N`. -/
lemma minimaxAngle_eq_of_bounds {N : ℕ} {v : ℝ} (hv0 : 0 ≤ v) (hvπ : v ≤ π)
    (hLower : ∀ S : Finset ℂ, S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        v ≤ EuclideanGeometry.angle x z y)
    (hUpper : ∀ ε : ℝ, 0 < ε →
      ∃ S : Finset ℂ, N ≤ S.card ∧
        ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
          EuclideanGeometry.angle x z y < v + ε) :
    minimaxAngle N = v := by
  unfold minimaxAngle
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨hv0, hvπ⟩, hLower⟩, ?_⟩
  rintro α ⟨-, hα⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨S, hcard, hS⟩ := hUpper (α - v) (by linarith)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨x, hx, z, hz, y, hy, hxz, hyz, hxy, hle⟩ := hα T hTcard
  have hlt' := hS x (hTS hx) z (hTS hz) y (hTS hy) hxz hyz hxy
  linarith

/-- Exact upper configuration pins down `minimaxAngle N` when the supremum is attained. -/
lemma minimaxAngle_eq_of_exact {N : ℕ} {v : ℝ} (hv0 : 0 ≤ v) (hvπ : v ≤ π)
    (hLower : ∀ S : Finset ℂ, S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        v ≤ EuclideanGeometry.angle x z y)
    (hExact : ∃ S : Finset ℂ, S.card = N ∧
      ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
        EuclideanGeometry.angle x z y ≤ v) :
    minimaxAngle N = v := by
  apply minimaxAngle_eq_of_bounds hv0 hvπ hLower
  intro ε hε
  obtain ⟨S, hcard, hS⟩ := hExact
  exact ⟨S, le_of_eq hcard.symm, fun x hx z hz y hy hxz hyz hxy =>
    lt_of_le_of_lt (hS x hx z hz y hy hxz hyz hxy) (by linarith)⟩

lemma neg_one_le_inner_div_norm (u v : ℂ) :
    -1 ≤ @inner ℝ ℂ _ u v / (‖u‖ * ‖v‖) := by
  by_cases h : ‖u‖ * ‖v‖ = 0
  · rw [h, div_zero]; norm_num
  · have hpos : 0 < ‖u‖ * ‖v‖ := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [le_div_iff₀ hpos]
    have hcs := (abs_le.mp (abs_real_inner_le_norm u v)).1
    linarith

lemma inner_div_norm_le_one (u v : ℂ) :
    @inner ℝ ℂ _ u v / (‖u‖ * ‖v‖) ≤ 1 := by
  by_cases h : ‖u‖ * ‖v‖ = 0
  · rw [h, div_zero]; norm_num
  · have hpos : 0 < ‖u‖ * ‖v‖ := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_iff₀ hpos]
    have hcs := (abs_le.mp (abs_real_inner_le_norm u v)).2
    linarith

/-- Inner product non-positivity implies angle at least `π / 2`. -/
lemma pi_div_two_le_angle_of_inner_nonpos {x z y : ℂ}
    (h : @inner ℝ ℂ _ (x - z) (y - z) ≤ 0) :
    π / 2 ≤ EuclideanGeometry.angle x z y := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub]
  rw [← Real.arccos_zero]
  exact Real.arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg h (by positivity))

/-- Strict angle `< π / 2` implies strictly positive real inner product. -/
lemma inner_pos_of_angle_lt_pi_div_two {x z y : ℂ}
    (h : EuclideanGeometry.angle x z y < π / 2) :
    0 < @inner ℝ ℂ _ (x - z) (y - z) := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt h (pi_div_two_le_angle_of_inner_nonpos hle)

end Erdos504
