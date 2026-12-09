import Erdos504.PlanarTheoremX

/-!
# Saturated real pivots: counting closure and depth bridges

Write `u = π / n` and `U = 2 ^ (n - 3)`. A saturated real pivot is a site `v ∈ S` with two wings
`A`, `B` of exactly `2U` sites each, `v - a ∈ J_φ` for `a ∈ A` and `b - v ∈ J_φ` for `b ∈ B`.
`E = S \ (A ∪ B)` is the residual.

Scope. This file proves the counting closure of the Astra-1f §1 argument. It does not prove the
geometric core (upper common tangent, saturation at the tangent, valley residuals, the two
chord cones and the colouring step). The geometric core enters only as the explicit hypothesis
`SatPivotSplit` or as an explicit arc-free residual hypothesis.

* `hasButterfly_of_sat_pivot`: a saturated real pivot is a `2U`-butterfly.
* `one_le_of_hasDepthLe`: closed half-plane depth of a site of `S` is at least `1`.
* `card_le_five_mul_of_sat_pivot_arc_free`: a residual that avoids an open `3u`-arc gives
  `|S| ≤ 5U` (closure of the hull case and of the outside-wing-hull case).
* `card_le_of_sat_real_pivot_depth_of_split`: inequality (1) `|F| + ⌈|H|/2⌉ ≤ U` and
  `|H| + 1 ≤ td(v)` give `|S| ≤ 5U + ⌊(d - 1)/2⌋` for every depth bound `d`.
* `card_le_five_mul_of_hull_sat_pivot_of_split`, `card_le_five_mul_of_depth2_sat_pivot_of_split`:
  the cases `d = 1` and `d = 2`.
* `sendov_all_n_of_arc_free_sat_pivot_ge7`, `sendov_all_n_of_depth2_sat_pivot_ge7_of_split`:
  all-`n` Sendov bridges at levels `n ≥ 7`.
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing Classical

/-- Saturated real pivot `v` with wings `A < v < B` of exactly `2U` sites each. -/
def HasSatRealPivot (n : ℕ) (S : Finset ℂ) (φ : ℝ) (v : ℂ) (A B : Finset ℂ) : Prop :=
  v ∈ S ∧ A ⊆ S ∧ B ⊆ S ∧ A.card = 2 * 2 ^ (n - 3) ∧ B.card = 2 * 2 ^ (n - 3) ∧
    (∀ a ∈ A, a ≠ v ∧ InWindow n φ (v - a)) ∧ (∀ b ∈ B, b ≠ v ∧ InWindow n φ (b - v))

/-- Closed half-plane depth of `v` is at most `d`: some closed half-plane bounded by a line
through `v` holds at most `d` sites of `S` (`v` included). -/
def HasDepthLe (S : Finset ℂ) (v : ℂ) (d : ℕ) : Prop :=
  ∃ θ : ℝ, (S.filter (fun p => coneL θ (p - v) ≤ 0)).card ≤ d

/-- Output of the geometric core of Astra-1f §1 (not proved in this file): the residual splits
as `F ∪ H` with `|F| + ⌈|H|/2⌉ ≤ U`, and every depth bound `d` of `v` satisfies `|H| + 1 ≤ d`. -/
def SatPivotSplit (n : ℕ) (S : Finset ℂ) (v : ℂ) (A B : Finset ℂ) : Prop :=
  ∃ F H : Finset ℂ, S \ (A ∪ B) ⊆ F ∪ H ∧ F.card + (H.card + 1) / 2 ≤ 2 ^ (n - 3) ∧
    ∀ d : ℕ, HasDepthLe S v d → H.card + 1 ≤ d

/-- A saturated real pivot is a `2U`-butterfly centred at the pivot. -/
theorem hasButterfly_of_sat_pivot {n : ℕ} {S : Finset ℂ} {φ : ℝ} {v : ℂ} {A B : Finset ℂ}
    (hP : HasSatRealPivot n S φ v A B) : HasButterfly n (2 * 2 ^ (n - 3)) S φ v := by
  obtain ⟨-, hAS, hBS, hA, hB, hAw, hBw⟩ := hP
  exact ⟨A, B, hAS, hBS, hA.ge, hB.ge, hAw, hBw⟩

/-- Every closed half-plane through `v ∈ S` contains `v`, so a depth bound is at least `1`. -/
lemma one_le_of_hasDepthLe {S : Finset ℂ} {v : ℂ} {d : ℕ} (hv : v ∈ S)
    (h : HasDepthLe S v d) : 1 ≤ d := by
  obtain ⟨θ, hθ⟩ := h
  have hmem : v ∈ S.filter (fun p => coneL θ (p - v) ≤ 0) :=
    Finset.mem_filter.mpr ⟨hv, by simp [coneL]⟩
  have := Finset.card_pos.mpr ⟨v, hmem⟩
  omega

/-- `|S| ≤ |S \ (A ∪ B)| + 4U` for a saturated real pivot. -/
lemma card_le_residual_add {n : ℕ} {S : Finset ℂ} {φ : ℝ} {v : ℂ} {A B : Finset ℂ}
    (hP : HasSatRealPivot n S φ v A B) :
    S.card ≤ (S \ (A ∪ B)).card + 4 * 2 ^ (n - 3) := by
  obtain ⟨-, -, -, hA, hB, -, -⟩ := hP
  have h1 : S.card ≤ (S \ (A ∪ B)).card + (A ∪ B).card := Finset.card_le_card_sdiff_add_card
  have h2 := Finset.card_union_le A B
  omega

/-- **Arc-free closure.** If the residual of a saturated real pivot avoids an open `3u`-arc,
then `|S| ≤ 5U`. -/
theorem card_le_five_mul_of_sat_pivot_arc_free {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {v : ℂ} {A B : Finset ℂ}
    (hP : HasSatRealPivot n S φ v A B) {θ : ℝ}
    (hE : ∀ p ∈ S \ (A ∪ B), ∀ q ∈ S \ (A ∪ B), p ≠ q → ¬ InArc n 1 θ (q - p)) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  have hc := card_le_of_arc_free (j := 1) (by omega) (S \ (A ∪ B))
    (strictAngleBound_mono hB Finset.sdiff_subset) θ hE
  rw [show n - 2 - 1 = n - 3 by omega] at hc
  have h := card_le_residual_add hP
  omega

/-- **Depth-sensitive closure.** Inequality (1) and `|H| + 1 ≤ td(v)` give
`|S| ≤ 5U + ⌊(d - 1)/2⌋` for every depth bound `d` of the pivot. -/
theorem card_le_of_sat_real_pivot_depth_of_split {n : ℕ} {S : Finset ℂ} {φ : ℝ} {v : ℂ}
    {A B : Finset ℂ} {d : ℕ} (hP : HasSatRealPivot n S φ v A B) (hD : HasDepthLe S v d)
    (hC : SatPivotSplit n S v A B) :
    S.card ≤ 5 * 2 ^ (n - 3) + (d - 1) / 2 := by
  obtain ⟨F, H, hsub, hFH, hHd⟩ := hC
  have hd := hHd d hD
  have h1 := card_le_residual_add hP
  have h3 : (S \ (A ∪ B)).card ≤ (F ∪ H).card := Finset.card_le_card hsub
  have h4 := Finset.card_union_le F H
  omega

/-- Hull case `d = 1`. -/
theorem card_le_five_mul_of_hull_sat_pivot_of_split {n : ℕ} {S : Finset ℂ} {φ : ℝ} {v : ℂ}
    {A B : Finset ℂ} (hP : HasSatRealPivot n S φ v A B) (hD : HasDepthLe S v 1)
    (hC : SatPivotSplit n S v A B) : S.card ≤ 5 * 2 ^ (n - 3) := by
  have h := card_le_of_sat_real_pivot_depth_of_split hP hD hC
  omega

/-- Depth-two case `d = 2`. -/
theorem card_le_five_mul_of_depth2_sat_pivot_of_split {n : ℕ} {S : Finset ℂ} {φ : ℝ} {v : ℂ}
    {A B : Finset ℂ} (hP : HasSatRealPivot n S φ v A B) (hD : HasDepthLe S v 2)
    (hC : SatPivotSplit n S v A B) : S.card ≤ 5 * 2 ^ (n - 3) := by
  have h := card_le_of_sat_real_pivot_depth_of_split hP hD hC
  omega

/-- An arc-free residual gives the split with `F = E`, `H = ∅`. -/
theorem satPivotSplit_of_arc_free {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {v : ℂ} {A B : Finset ℂ}
    (hP : HasSatRealPivot n S φ v A B) {θ : ℝ}
    (hE : ∀ p ∈ S \ (A ∪ B), ∀ q ∈ S \ (A ∪ B), p ≠ q → ¬ InArc n 1 θ (q - p)) :
    SatPivotSplit n S v A B := by
  have hc := card_le_of_arc_free (j := 1) (by omega) (S \ (A ∪ B))
    (strictAngleBound_mono hB Finset.sdiff_subset) θ hE
  rw [show n - 2 - 1 = n - 3 by omega] at hc
  refine ⟨S \ (A ∪ B), ∅, by simp, by simpa using hc, fun d hD => ?_⟩
  simpa using one_le_of_hasDepthLe hP.1 hD

/-- **All-`n` Sendov from arc-free saturated pivots at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_arc_free_sat_pivot_ge7
    (hP : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ (φ : ℝ) (v : ℂ) (A B : Finset ℂ) (θ : ℝ),
        HasSatRealPivot n S φ v A B ∧
        ∀ p ∈ S \ (A ∪ B), ∀ q ∈ S \ (A ∪ B), p ≠ q → ¬ InArc n 1 θ (q - p))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_butterfly_ge7 (fun m hm S hS hc => by
    obtain ⟨φ, v, A, B, θ, hPv, hE⟩ := hP m hm S hS (by omega)
    have h := card_le_five_mul_of_sat_pivot_arc_free (by omega) hS hPv hE
    exact absurd hc (by omega)) hn h1 h2

/-- **All-`n` Sendov from depth-two saturated pivots with the split, at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_depth2_sat_pivot_ge7_of_split
    (hP : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ (φ : ℝ) (v : ℂ) (A B : Finset ℂ),
        HasSatRealPivot n S φ v A B ∧ HasDepthLe S v 2 ∧ SatPivotSplit n S v A B)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_butterfly_ge7 (fun m hm S hS hc => by
    obtain ⟨φ, v, A, B, hPv, hD, hC⟩ := hP m hm S hS (by omega)
    have h := card_le_five_mul_of_depth2_sat_pivot_of_split hPv hD hC
    exact absurd hc (by omega)) hn h1 h2

/-- Cardinal form at levels `n ≥ 7`. -/
theorem card_le_five_mul_of_depth2_sat_pivot_ge7_of_split
    (hP : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ (φ : ℝ) (v : ℂ) (A B : Finset ℂ),
        HasSatRealPivot n S φ v A B ∧ HasDepthLe S v 2 ∧ SatPivotSplit n S v A B)
    {n : ℕ} (hn : 7 ≤ n) (S : Finset ℂ) (hB : StrictAngleBound (π / n) S) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  by_contra hlt
  obtain ⟨φ, v, A, B, hPv, hD, hC⟩ := hP n hn S hB (by omega)
  exact hlt (card_le_five_mul_of_depth2_sat_pivot_of_split hPv hD hC)

end PlanarWindow

end Erdos504
