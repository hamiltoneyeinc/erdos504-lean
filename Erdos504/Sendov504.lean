import Erdos504.PlanarArcCover
import Erdos504.PlanarHighestLens
import Erdos504.PlanarRankAndValley
import Erdos504.PlanarKraft
import Erdos504.TBFlipBound

/-!
# Conditional Sendov adapters at levels `n ≥ 7`

Each `sendov_conditional_of_*` theorem has the exact conclusion of the upstream Sendov statement
(`FormalConjectures/ErdosProblems/504.lean:144-148`) for every `n ≥ 3` and
`2 ^ (n - 1) < N ≤ 2 ^ n`, and takes one explicit open hypothesis at the levels `n ≥ 7` only.
Levels `3` to `6` are the banked `sendov_n3` to `sendov_n6`. None of these theorems is the
unconditional statement; its upstream name stays reserved for the closing theorem.

Open hypotheses (all at `n ≥ 7`, for valid sets `S`, that is `StrictAngleBound (π / n) S`):

* `sendov_conditional_of_card_le_five_mul_ge7`: no valid set has exactly `5 * 2 ^ (n - 3) + 1`
  points.
* `sendov_conditional_of_nhl_cap_ge7`: a valid set with no highest lens has at most
  `5 * 2 ^ (n - 3)` points.
* `sendov_conditional_of_highest_lens_ge7`: a valid set with more than `5 * 2 ^ (n - 3)` points
  has a highest lens.
* `sendov_conditional_of_P_ge7`: property `(P)`, a generic direction with `N2U ⊆ RR`.
* `sendov_conditional_of_bad_bound_ge7`: the bad bound at a generic direction.
* `sendov_conditional_of_arc_cover_ge7`: a weighted cover by arc-free subsets with total cost at
  most `5 * 2 ^ (n - 3)`.
* `sendov_conditional_of_min_pv_ge7`: a direction `θ` with `|P_θ ∪ V_θ| ≤ 2 ^ (n - 3)`.
* `sendov_conditional_of_tb_min_nf_ge7`: a `TBConfig` step with at most `2 ^ (n - 3)` non-flat
  vertices (TB-MIN-NF).
* `sendov_conditional_of_tb_empty_b_ge7`: a `TBConfig` step with no `F → T` flipper
  (TB-EMPTY-B).
* `sendov_conditional_of_ma221_ge7`: a cover `S ⊆ A ∪ B ∪ C` whose parts have their chords in
  `n - 2`, `n - 2` and `n - 3` closed projective arcs of width `π / n` (MA-221).
* `sendov_conditional_of_u_cone_cover_ge7`: a cover by at most `5 * 2 ^ (n - 4)` chains of the
  open `u`-cone relation at one direction (W1).
-/

open Real EuclideanGeometry

namespace Erdos504

/-- **Exact-threshold cardinal bound at levels `n ≥ 7`.** If no valid set has exactly
`5 * 2 ^ (n - 3) + 1` points, then every valid set has at most `5 * 2 ^ (n - 3)` points. -/
theorem card_le_five_mul_of_no_card_eq_ge7
    (hNo : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      S.card = 5 * 2 ^ (n - 3) + 1 → False)
    {n : ℕ} (hn : 7 ≤ n) {S : Finset ℂ} (hB : Crossing.StrictAngleBound (π / n) S) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  by_contra hc
  obtain ⟨T, hTS, hT⟩ :=
    Finset.exists_subset_card_eq (show 5 * 2 ^ (n - 3) + 1 ≤ S.card by omega)
  exact hNo n hn T (PlanarWindow.strictAngleBound_mono hB hTS) hT

/-- **Conditional Sendov from the exact threshold at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_card_le_five_mul_ge7
    (hNo : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      S.card = 5 * 2 ^ (n - 3) + 1 → False)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7 (fun _ _ hm h1 h2 =>
    PlanarWindow.sendov_of_card_le (by omega) h1 h2 fun _ hB =>
      card_le_five_mul_of_no_card_eq_ge7 hNo hm hB) hn h1 h2

/-- **Conditional Sendov from the no-highest-lens cap at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_nhl_cap_ge7
    (hNHL : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      (¬ ∃ (φ : ℝ) (a b c : ℂ), PlanarWindow.HighestLens n S φ a b c) →
        S.card ≤ 5 * 2 ^ (n - 3))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_highest_lens_ge7 (fun m hm S hB hc => by
    by_contra hno
    exact absurd (hNHL m hm S hB hno) (by omega)) hn h1 h2

/-- **Conditional Sendov from highest lenses at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_highest_lens_ge7
    (hHL : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ (φ : ℝ) (a b c : ℂ), PlanarWindow.HighestLens n S φ a b c)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_highest_lens_ge7 hHL hn h1 h2

/-- **Conditional Sendov from `(P)` at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_P_ge7
    (hP : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, PlanarWindow.GenericDir n S φ ∧
        PlanarWindow.N2U n S φ ⊆ PlanarWindow.RR S n φ)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_P_ge7 hP hn h1 h2

/-- **Conditional Sendov from the bad bound at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_bad_bound_ge7
    (hBad : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, PlanarWindow.GenericDir n S φ ∧
        ∀ x ∈ S, x ∉ PlanarWindow.RR S n φ →
          (PlanarWindow.SouthCone n S φ x).card +
              min (PlanarWindow.inNeighbors n S φ x).card
                (PlanarWindow.outNeighbors n S φ x).card <
            2 * 2 ^ (n - 3))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_bad_bound_ge7 hBad hn h1 h2

/-- **Conditional Sendov from arc covers at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_arc_cover_ge7
    (hCov : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card →
      ∃ (k D : ℕ) (j : Fin k → ℕ) (θ : Fin k → ℝ) (F : Fin k → Finset ℂ) (w : Fin k → ℕ),
        0 < D ∧ (∀ i, j i + 3 ≤ n) ∧ (∀ i, F i ⊆ S) ∧
        (∀ i, ∀ p ∈ F i, ∀ q ∈ F i, p ≠ q → ¬ PlanarWindow.InArc n (j i) (θ i) (q - p)) ∧
        (∀ x ∈ S, D ≤ ∑ i, if x ∈ F i then w i else 0) ∧
        ∑ i, w i * 2 ^ (n - 2 - j i) ≤ 5 * 2 ^ (n - 3) * D)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7 (fun m _ hm h1 h2 =>
    PlanarWindow.sendov_of_anydir (by omega) h1 h2 fun S hB hc => by
      obtain ⟨k, D, j, θ, F, w, hD, hj, hFS, hF, hcov, hcost⟩ := hCov m hm S hB (by omega)
      exact absurd (PlanarWindow.card_le_five_mul_of_arc_cover hB Finset.univ hD j θ F w
        (fun i _ => hj i) (fun i _ => hFS i) (fun i _ => hF i) hcov hcost) (by omega)) hn h1 h2

/-- **Conditional Sendov from a small `P_θ ∪ V_θ` at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_min_pv_ge7
    (hPV : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ θ : ℝ, (PlanarWindow.PVSet n S θ).card ≤ 2 ^ (n - 3))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7 (fun m _ hm h1 h2 =>
    PlanarWindow.sendov_of_anydir (by omega) h1 h2 fun S hB hc => by
      obtain ⟨θ, hθ⟩ := hPV m hm S hB (by omega)
      exact ⟨θ, hθ.trans (Nat.le_add_right _ _)⟩) hn h1 h2

/-- **Conditional Sendov from a small non-flat `TBConfig` step (TB-MIN-NF) at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_tb_min_nf_ge7
    (hNF : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ (C : Crossing.TBConfig S.card (2 * n - 1)) (t : ℕ),
        (Crossing.nonflat C t).card ≤ 2 ^ (n - 3))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7 (fun m _ hm h1 h2 =>
    PlanarWindow.sendov_of_card_le (by omega) h1 h2 fun S hB => by
      by_contra hc
      obtain ⟨C, t, ht⟩ := hNF m hm S hB (by omega)
      exact hc (Crossing.card_le_five_mul_of_nonflat_le (by omega) C ⟨t, ht⟩)) hn h1 h2

/-- **Conditional Sendov from a one-way `TBConfig` step (TB-EMPTY-B) at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_tb_empty_b_ge7
    (hEB : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ (C : Crossing.TBConfig S.card (2 * n - 1)) (t : ℕ),
        Crossing.flipFT C t = ∅)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7 (fun m _ hm h1 h2 =>
    PlanarWindow.sendov_of_card_le (by omega) h1 h2 fun S hB => by
      by_contra hc
      obtain ⟨C, t, ht⟩ := hEB m hm S hB (by omega)
      exact hc (Crossing.card_le_five_mul_of_flipFT_empty (by omega) C ⟨t, ht⟩)) hn h1 h2

/-- **Conditional Sendov from a `(2, 2, 1)` multi-arc cover (MA-221) at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_ma221_ge7
    (hMA : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ A B C : Finset ℂ, A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ S ⊆ A ∪ B ∪ C ∧
        PlanarWindow.MultiArcCovered n (n - 2) A ∧ PlanarWindow.MultiArcCovered n (n - 2) B ∧
        PlanarWindow.MultiArcCovered n (n - 3) C)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7 (fun m _ hm h1 h2 =>
    PlanarWindow.sendov_of_card_le (by omega) h1 h2 fun S hB => by
      by_contra hc
      obtain ⟨A, B, C, hAS, hBS, hCS, hcov, hA, hB', hC⟩ := hMA m hm S hB (by omega)
      exact hc (PlanarWindow.card_le_five_mul_of_ma221 (by omega) hB hAS hBS hCS hcov hA hB' hC))
    hn h1 h2

/-- **Conditional Sendov from a `u`-cone chain cover (W1) at levels `n ≥ 7`.** -/
theorem sendov_conditional_of_u_cone_cover_ge7
    (hU : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ (θ : ℝ) (k : ℕ) (P : Fin k → Finset ℂ), (∀ i, P i ⊆ S) ∧
        (∀ i, PlanarWindow.UConeChain n θ (P i)) ∧ S ⊆ Finset.univ.biUnion P ∧
        k ≤ 5 * 2 ^ (n - 4))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7 (fun m _ hm h1 h2 =>
    PlanarWindow.sendov_of_card_le (by omega) h1 h2 fun S hB => by
      by_contra hc
      obtain ⟨θ, k, P, hPS, hP, hcov, hk⟩ := hU m hm S hB (by omega)
      exact hc (PlanarWindow.card_le_five_mul_of_u_cone_chain_cover (by omega) hB θ P hPS hP
        hcov hk)) hn h1 h2

end Erdos504
