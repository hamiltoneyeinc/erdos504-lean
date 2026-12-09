import Erdos504.PlanarWindow
import Erdos504.SendovN5
import Erdos504.SendovN6

/-!
# Planar adapters: conditional bridges from open planar statements to Sendov's theorem

Every theorem here is unconditional or takes its open geometric input as an explicit hypothesis.
Write `U = 2 ^ (n - 3)` and let `R`, `Tplus`, `Tminus`, `Z` be the window classes of
`Erdos504.PlanarWindow` for a direction `θ`.

* `card_eq_R_add_Tplus_add_Tminus_add_Z`: the four classes partition `S`.
* `LH1At`, `LH2RAt`, `LH3RAt`: three candidate local inequalities at one direction, with
  `LH3RAt → LH2RAt → LH1At → S.card ≤ 5 * U` for valid `S`.
* `sendov_of_card_le`: the cardinal bound `S.card ≤ 5 * U` for valid sets gives Sendov's
  determination on `2 ^ (n - 1) < N ≤ 2 ^ n`.
* `sendov_of_LH1`, `sendov_of_LH2R`, `sendov_of_LH3R`: the same conclusion from a direction
  satisfying the local inequality for every valid set with at least `5 * U + 1` points.
* `sendov_all_n_of_planar_two_color`: if every valid level-`n` set (`n ≥ 7`) is covered by two
  valid level-`(n - 1)` sets, Sendov's determination holds for every `n ≥ 3`.
-/

open scoped Real EuclideanGeometry

namespace Erdos504

namespace PlanarWindow

open Crossing

/-- **Partition identity.** `R`, `T+`, `T-`, `Z` are pairwise disjoint with union `S`. -/
theorem card_eq_R_add_Tplus_add_Tminus_add_Z (S : Finset ℂ) (n : ℕ) (θ : ℝ) :
    S.card = (R S n θ).card + (Tplus S n θ).card + (Tminus S n θ).card + (Z S n θ).card := by
  have h1 : Disjoint (R S n θ) (Tplus S n θ) :=
    Finset.disjoint_left.mpr fun v hR hT => (mem_Tplus.mp hT).2.2 (mem_R.mp hR).2.2
  have h2 : Disjoint (R S n θ ∪ Tplus S n θ) (Tminus S n θ) :=
    Finset.disjoint_left.mpr fun v hv hT => by
      simp only [Finset.mem_union, mem_R, mem_Tplus] at hv
      have := mem_Tminus.mp hT
      tauto
  have h3 : Disjoint (R S n θ ∪ Tplus S n θ ∪ Tminus S n θ) (Z S n θ) :=
    Finset.disjoint_left.mpr fun v hv hZ => by
      simp only [Finset.mem_union, mem_R, mem_Tplus, mem_Tminus] at hv
      have := mem_Z.mp hZ
      tauto
  have hU : R S n θ ∪ Tplus S n θ ∪ Tminus S n θ ∪ Z S n θ = S := by
    ext v
    simp only [Finset.mem_union, mem_R, mem_Tplus, mem_Tminus, mem_Z]
    tauto
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2,
    ← Finset.card_union_of_disjoint h3, hU]

/-- Flat side without a down event, in additive form: `|T+| + |Z| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_Tplus_add_card_Z_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    (Tplus S n θ).card + (Z S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hdisj : Disjoint (Tplus S n θ) (Z S n θ) :=
    Finset.disjoint_left.mpr fun v hT hZ => (mem_Z.mp hZ).2.1 (mem_Tplus.mp hT).2.1
  have h := card_Tplus_union_Z_le hn S hB θ
  rwa [Finset.card_union_of_disjoint hdisj] at h

/-- Flat side without an up event, in additive form: `|T-| + |Z| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_Tminus_add_card_Z_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    (Tminus S n θ).card + (Z S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hdisj : Disjoint (Tminus S n θ) (Z S n θ) :=
    Finset.disjoint_left.mpr fun v hT hZ => (mem_Z.mp hZ).2.2 (mem_Tminus.mp hT).2.2
  have h := card_Tminus_union_Z_le hn S hB θ
  rwa [Finset.card_union_of_disjoint hdisj] at h

/-- `LH1` at direction `θ`: `|R| + min |T+| |T-| ≤ 3 * 2 ^ (n - 3)`. -/
def LH1At (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Prop :=
  (R S n θ).card + min (Tplus S n θ).card (Tminus S n θ).card ≤ 3 * 2 ^ (n - 3)

/-- `LH2R` at direction `θ`: `|S| + 2 * |R| ≤ 7 * 2 ^ (n - 3)`. -/
def LH2RAt (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Prop :=
  S.card + 2 * (R S n θ).card ≤ 7 * 2 ^ (n - 3)

/-- `LH3R` at direction `θ`: `3 * |R| + min |T+| |T-| ≤ 5 * 2 ^ (n - 3)`. -/
def LH3RAt (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Prop :=
  3 * (R S n θ).card + min (Tplus S n θ).card (Tminus S n θ).card ≤ 5 * 2 ^ (n - 3)

/-- `LH1` at one direction bounds a valid set: `|S| ≤ 5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_LH1At {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {θ : ℝ} (h : LH1At n S θ) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  have hP := card_eq_R_add_Tplus_add_Tminus_add_Z S n θ
  have hA := card_Tplus_add_card_Z_le hn hB θ
  have hD := card_Tminus_add_card_Z_le hn hB θ
  unfold LH1At at h
  rcases min_choice (Tplus S n θ).card (Tminus S n θ).card with hm | hm <;> rw [hm] at h <;> omega

/-- For a valid set, `LH2R` at `θ` gives `LH1` at `θ`. -/
theorem LH1At_of_LH2RAt {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {θ : ℝ} (h : LH2RAt n S θ) : LH1At n S θ := by
  have hP := card_eq_R_add_Tplus_add_Tminus_add_Z S n θ
  have hA := card_Tplus_add_card_Z_le hn hB θ
  have hD := card_Tminus_add_card_Z_le hn hB θ
  unfold LH2RAt at h
  unfold LH1At
  rcases min_choice (Tplus S n θ).card (Tminus S n θ).card with hm | hm <;> rw [hm] <;>
    have hl := min_le_left (Tplus S n θ).card (Tminus S n θ).card <;>
    have hr := min_le_right (Tplus S n θ).card (Tminus S n θ).card <;> omega

/-- For a valid set, `LH3R` at `θ` gives `LH2R` at `θ`. -/
theorem LH2RAt_of_LH3RAt {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {θ : ℝ} (h : LH3RAt n S θ) : LH2RAt n S θ := by
  have hP := card_eq_R_add_Tplus_add_Tminus_add_Z S n θ
  have hA := card_Tplus_add_card_Z_le hn hB θ
  have hD := card_Tminus_add_card_Z_le hn hB θ
  unfold LH3RAt at h
  unfold LH2RAt
  rcases min_choice (Tplus S n θ).card (Tminus S n θ).card with hm | hm <;> rw [hm] at h <;> omega

/-- **Cardinal bridge.** If every valid level-`n` set has at most `5 * 2 ^ (n - 3)` points,
Sendov's determination holds on the whole range `2 ^ (n - 1) < N ≤ 2 ^ n`. -/
theorem sendov_of_card_le {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hCard : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S → S.card ≤ 5 * 2 ^ (n - 3)) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_anydir hn h1 h2 fun S hB hcard => absurd (hCard S hB) (by omega)

/-- **Conditional Sendov bridge from `LH1`.** -/
theorem sendov_of_LH1 {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hLH1 : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, LH1At n S θ) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_card_le hn h1 h2 fun S hB => by
    by_contra hlt
    obtain ⟨θ, hθ⟩ := hLH1 S hB (by omega)
    exact hlt (card_le_five_mul_of_LH1At hn hB hθ)

/-- **Conditional Sendov bridge from `LH2R`.** -/
theorem sendov_of_LH2R {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hLH2R : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, LH2RAt n S θ) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_LH1 hn h1 h2 fun S hB hc => (hLH2R S hB hc).imp fun _ => LH1At_of_LH2RAt hn hB

/-- **Conditional Sendov bridge from `LH3R`.** -/
theorem sendov_of_LH3R {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hLH3R : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, LH3RAt n S θ) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_LH2R hn h1 h2 fun S hB hc => (hLH3R S hB hc).imp fun _ => LH2RAt_of_LH3RAt hn hB

/-- A valid level-`n` set carries a `TBConfig` on `2 * n - 1` phases. -/
theorem nonempty_tbConfig_of_strictAngleBound {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) : Nonempty (TBConfig S.card (2 * n - 1)) :=
  second_band_to_tb n hn S fun x hx z hz y hy hxz hyz hxy => by
    have hid : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
    rw [hid]
    exact hB x hx z hz y hy hxz hyz hxy

/-- **Planar two-colouring induction, cardinal form.** If every valid level-`n` set (`n ≥ 7`) is
covered by two valid level-`(n - 1)` sets, then every valid level-`n` set (`n ≥ 6`) has at most
`5 * 2 ^ (n - 3)` points. The base `n = 6` is the banked bound `tbConfig_card_le_forty`. -/
theorem card_le_five_mul_of_planar_two_color
    (hSplit : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
      ∃ A B : Finset ℂ, S ⊆ A ∪ B ∧ StrictAngleBound (π / (n - 1 : ℕ)) A ∧
        StrictAngleBound (π / (n - 1 : ℕ)) B)
    {n : ℕ} (hn : 6 ≤ n) (S : Finset ℂ) (hB : StrictAngleBound (π / n) S) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    obtain ⟨C⟩ := nonempty_tbConfig_of_strictAngleBound (n := 6) (by omega) hB
    exact (tbConfig_card_le_forty C).trans (by norm_num)
  | succ m hm ih =>
    obtain ⟨A, B, hS, hA, hB'⟩ := hSplit (m + 1) (by omega) S hB
    rw [Nat.add_sub_cancel] at hA hB'
    have hcA := ih A hA
    have hcB := ih B hB'
    have hle := (Finset.card_le_card hS).trans (Finset.card_union_le A B)
    have hpow : 2 ^ (m + 1 - 3) = 2 * 2 ^ (m - 3) := by
      have h : m + 1 - 3 = (m - 3) + 1 := by omega
      rw [h, pow_succ']
    omega

/-- **Planar two-colouring adapter.** If every valid level-`n` set (`n ≥ 7`) is covered by two
valid level-`(n - 1)` sets, Sendov's determination holds for every `n ≥ 3` and every
`2 ^ (n - 1) < N ≤ 2 ^ n`. Levels `3` to `6` are the banked `sendov_n3` to `sendov_n6`. -/
theorem sendov_all_n_of_planar_two_color
    (hSplit : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      ∃ A B : Finset ℂ, S ⊆ A ∪ B ∧ Crossing.StrictAngleBound (π / (n - 1 : ℕ)) A ∧
        Crossing.StrictAngleBound (π / (n - 1 : ℕ)) B)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  by_cases h7 : 7 ≤ n
  · exact sendov_of_card_le hn h1 h2
      (card_le_five_mul_of_planar_two_color hSplit (by omega))
  · have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact_mod_cast sendov_n3 h1 h2
    · exact_mod_cast sendov_n4 h1 h2
    · exact_mod_cast sendov_n5 h1 h2
    · exact_mod_cast sendov_n6 h1 h2

/-- `sendov_all_n_of_planar_two_color` with the level-`(n - 1)` scale written as the real
`π / (n - 1)`. -/
theorem sendov_all_n_of_planar_two_color_real
    (hSplit : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      ∃ A B : Finset ℂ, S ⊆ A ∪ B ∧ Crossing.StrictAngleBound (π / ((n : ℝ) - 1)) A ∧
        Crossing.StrictAngleBound (π / ((n : ℝ) - 1)) B)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_planar_two_color (fun m hm S hB => by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast]
    exact hSplit m hm S hB) hn h1 h2

end PlanarWindow

end Erdos504
