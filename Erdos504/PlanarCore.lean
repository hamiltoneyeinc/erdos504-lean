import Erdos504.PlanarAdapters

/-!
# Planar window cores: conditional `LH1` from a bipartite `k`-core

Write `u = π / n` and `U = 2 ^ (n - 3)`. Fix a direction `φ` and two subsets `A`, `B` of a valid
set `S`. Join `p ∈ A` to `q ∈ B` when `q ≠ p` and the bearing of `q - p` lies in the open window
`(φ - u, φ + u)`. A `k`-core is the case where every `p ∈ A` has at least `k` such neighbours in
`B` and every `q ∈ B` has at least `k` such neighbours in `A`.

* `not_short_turn`: two consecutive steps `p → q → r` of a valid set never have lifted bearings
  within `u` of each other.
* `exists_lh1_of_window_core`: a `k`-core with `S.card ≤ 3 * U + k` gives a direction with `LH1`.
* `card_le_five_mul_of_window_core`, `sendov_of_window_core`: the cardinal and Sendov corollaries.
* `card_le_of_arc_free`: a valid set avoiding an open arc of width `(j + 2) u` has at most
  `2 ^ (n - 2 - j)` points.
* `R_eq_RL_union_RR` (Lemma B): every point of `R` is a valley (`RL`) or a peak (`RR`);
  `card_RL_union_Z_le`, `card_RR_union_Z_le`: `|R_L ∪ Z|, |R_R ∪ Z| ≤ 2 * U`.
* `card_RL_le_of_gap` (L5): a valley gap `M - m ≥ u` gives `|R_L| ≤ U`.
* `exists_lh1_of_RL`, `sendov_of_RL`: route `RL` gives `LH1` and Sendov's determination.
* `card_RR_add_Z_add_Q10_le`, `card_RL_add_Z_add_Q01_le` (Lemma Q): quadrant Kraft bounds.
-/

open scoped Real EuclideanGeometry

namespace Erdos504

namespace PlanarWindow

open Crossing

/-- **No short turn.** In a valid set, two steps `p → q → r` whose bearings have lifts `α`, `β`
with `|α - β| ≤ π / n` would make the angle at `q` at least `π - π / n`. -/
theorem not_short_turn {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {p q r : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hqr : q ≠ r)
    {α β : ℝ} (hα : Cong2Pi α (Complex.arg (q - p))) (hβ : Cong2Pi β (Complex.arg (r - q)))
    (hαβ : |α - β| ≤ π / n) : False := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu_lt : π / (n : ℝ) < π := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hpolar : ∀ {z : ℂ} {γ : ℝ}, z ≠ 0 → Cong2Pi γ (Complex.arg z) →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ = ‖z‖ ∧ z = (ρ : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) := by
    intro z γ hz hγ
    refine ⟨‖z‖, norm_pos_iff.mpr hz, rfl, ?_⟩
    rw [cong2Pi_iff_exp_eq.mp hγ]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  obtain ⟨r1, hr1, hn1, h1⟩ := hpolar (sub_ne_zero.mpr hpq.symm) hα
  obtain ⟨r2, hr2, hn2, h2⟩ := hpolar (sub_ne_zero.mpr hqr.symm) hβ
  have h3 : p - q = -(q - p) := by ring
  rw [abs_le] at hαβ
  by_cases hpr : p = r
  · subst hpr
    have hr12 : r2 = r1 := by rw [hn1, hn2, norm_sub_rev]
    subst hr12
    have hexp : Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp (((α + π : ℝ) : ℂ) * Complex.I) := by
      have hne : (r2 : ℂ) ≠ 0 := by exact_mod_cast hr2.ne'
      apply mul_left_cancel₀ hne
      rw [← h2, h3, h1]
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    obtain ⟨m, hm⟩ := cong2Pi_iff_exp_eq.mpr hexp
    rcases le_or_gt 0 m with hm0 | hm0
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [Real.pi_pos]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith [Real.pi_pos]
  · have hang : π - π / (n : ℝ) ≤ EuclideanGeometry.angle p q r := by
      have h1' : p - q = (r1 : ℂ) * Complex.exp ((↑(α + π) : ℂ) * Complex.I) := by
        rw [h3, h1]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have h1'' : p - q = (r1 : ℂ) * Complex.exp ((↑(α - π) : ℂ) * Complex.I) := by
        rw [h3, h1]; push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
      rcases le_total α β with hle | hle
      · have := ErdosSzekeresStrict.angle_of_polar_abs hr1 hr2 h1' h2
          (by rw [abs_le]; constructor <;> linarith)
        rw [this, abs_of_nonpos (by linarith)]; linarith
      · have := ErdosSzekeresStrict.angle_of_polar_abs hr1 hr2 h1'' h2
          (by rw [abs_le]; constructor <;> linarith)
        rw [this, abs_of_nonneg (by linarith)]; linarith
    have := hB p hp q hq r hr hpq hqr.symm hpr
    linarith

/-- Lift of a bearing into `[φ - π, φ + π)`. -/
noncomputable def windowLift (φ : ℝ) (z : ℂ) : ℝ :=
  toIcoMod Real.two_pi_pos (φ - π) (Complex.arg z)

lemma cong2Pi_windowLift (φ : ℝ) (z : ℂ) : Cong2Pi (windowLift φ z) (Complex.arg z) :=
  cong2Pi_toIcoMod _ _

/-- A bearing in the window `J_φ` lifts into `(φ - π / n, φ + π / n)`. -/
lemma windowLift_mem {n : ℕ} (hn : 1 ≤ n) {φ : ℝ} {z : ℂ} (h : InWindow n φ z) :
    φ - π / n < windowLift φ z ∧ windowLift φ z < φ + π / n := by
  obtain ⟨k, hk1, hk2⟩ := h
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : π / (n : ℝ) ≤ π := by rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (φ - π) (Complex.arg z)
  have hc : Cong2Pi (windowLift φ z) (Complex.arg z + (k : ℝ) * (2 * π)) :=
    cong2Pi_trans (cong2Pi_windowLift φ z) ⟨-k, by push_cast; ring⟩
  have heq := eq_of_cong2Pi_of_abs_lt hc (by
    unfold windowLift
    rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2])
  rw [heq]; exact ⟨hk1, hk2⟩

/-- Out-neighbours of `p` in `B` through the window `J_φ`. -/
noncomputable def outNbrs (n : ℕ) (φ : ℝ) (B : Finset ℂ) (p : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun q => q ≠ p ∧ InWindow n φ (q - p)) (Classical.decPred _) B

/-- In-neighbours of `q` in `A` through the window `J_φ`. -/
noncomputable def inNbrs (n : ℕ) (φ : ℝ) (A : Finset ℂ) (q : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => p ≠ q ∧ InWindow n φ (q - p)) (Classical.decPred _) A

lemma mem_outNbrs {n : ℕ} {φ : ℝ} {B : Finset ℂ} {p q : ℂ} :
    q ∈ outNbrs n φ B p ↔ q ∈ B ∧ q ≠ p ∧ InWindow n φ (q - p) := by
  simp only [outNbrs, Finset.mem_filter]

lemma mem_inNbrs {n : ℕ} {φ : ℝ} {A : Finset ℂ} {p q : ℂ} :
    p ∈ inNbrs n φ A q ↔ p ∈ A ∧ p ≠ q ∧ InWindow n φ (q - p) := by
  simp only [inNbrs, Finset.mem_filter]

/-- Right endpoint of the out-bearings of `p` into `B`. -/
noncomputable def outRight (n : ℕ) (φ : ℝ) (B : Finset ℂ) (p : ℂ) : ℝ :=
  if h : (outNbrs n φ B p).Nonempty then (outNbrs n φ B p).sup' h (fun q => windowLift φ (q - p))
  else 0

/-- Right endpoint of the in-bearings of `q` from `A`. -/
noncomputable def inRight (n : ℕ) (φ : ℝ) (A : Finset ℂ) (q : ℂ) : ℝ :=
  if h : (inNbrs n φ A q).Nonempty then (inNbrs n φ A q).sup' h (fun p => windowLift φ (q - p))
  else 0

lemma le_outRight {n : ℕ} {φ : ℝ} {B : Finset ℂ} {p q : ℂ} (hq : q ∈ B) (hqp : q ≠ p)
    (hw : InWindow n φ (q - p)) : windowLift φ (q - p) ≤ outRight n φ B p := by
  have hmem : q ∈ outNbrs n φ B p := mem_outNbrs.mpr ⟨hq, hqp, hw⟩
  unfold outRight
  rw [dif_pos ⟨q, hmem⟩]
  exact Finset.le_sup' (fun q => windowLift φ (q - p)) hmem

lemma exists_outRight {n : ℕ} {φ : ℝ} {B : Finset ℂ} {p q : ℂ} (hq : q ∈ B) (hqp : q ≠ p)
    (hw : InWindow n φ (q - p)) : ∃ q' ∈ B, q' ≠ p ∧ InWindow n φ (q' - p) ∧
      windowLift φ (q' - p) = outRight n φ B p := by
  have hne : (outNbrs n φ B p).Nonempty := ⟨q, mem_outNbrs.mpr ⟨hq, hqp, hw⟩⟩
  obtain ⟨q', hq', heq⟩ := Finset.exists_mem_eq_sup' hne (fun q => windowLift φ (q - p))
  obtain ⟨h1, h2, h3⟩ := mem_outNbrs.mp hq'
  refine ⟨q', h1, h2, h3, ?_⟩
  unfold outRight
  rw [dif_pos hne, heq]

lemma le_inRight {n : ℕ} {φ : ℝ} {A : Finset ℂ} {p q : ℂ} (hp : p ∈ A) (hpq : p ≠ q)
    (hw : InWindow n φ (q - p)) : windowLift φ (q - p) ≤ inRight n φ A q := by
  have hmem : p ∈ inNbrs n φ A q := mem_inNbrs.mpr ⟨hp, hpq, hw⟩
  unfold inRight
  rw [dif_pos ⟨p, hmem⟩]
  exact Finset.le_sup' (fun p => windowLift φ (q - p)) hmem

lemma exists_inRight {n : ℕ} {φ : ℝ} {A : Finset ℂ} {p q : ℂ} (hp : p ∈ A) (hpq : p ≠ q)
    (hw : InWindow n φ (q - p)) : ∃ p' ∈ A, p' ≠ q ∧ InWindow n φ (q - p') ∧
      windowLift φ (q - p') = inRight n φ A q := by
  have hne : (inNbrs n φ A q).Nonempty := ⟨p, mem_inNbrs.mpr ⟨hp, hpq, hw⟩⟩
  obtain ⟨p', hp', heq⟩ := Finset.exists_mem_eq_sup' hne (fun p => windowLift φ (q - p))
  obtain ⟨h1, h2, h3⟩ := mem_inNbrs.mp hp'
  refine ⟨p', h1, h2, h3, ?_⟩
  unfold inRight
  rw [dif_pos hne, heq]

/-- A lifted window bearing `γ` near `t`, with `a ≤ t ≤ b` two lifted bearings of width
`< 2 * (π / n)`, lies within `π / n` of `a` or of `b`. -/
lemma near_endpoint {u a b t γ : ℝ} (hab : b - a < 2 * u) (hat : a ≤ t) (htb : t ≤ b)
    (h1 : t - u < γ) (h2 : γ < t + u) : |γ - a| ≤ u ∨ |γ - b| ≤ u := by
  by_cases hγ : γ ≤ a + u
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

/-- **Window `k`-core gives `LH1`** (Astra-1 core lemma). The node with least right endpoint `t`
has at least `k` neighbours, all flat on one side of the window at `t`. The hypothesis `0 < k`
of the paper statement is kept for interface stability; the proof does not use it. -/
theorem exists_lh1_of_window_core {n k : ℕ} (hn : 4 ≤ n) (_hk : 0 < k)
    (S : Finset ℂ) (hB : Crossing.StrictAngleBound (π / n) S)
    (φ : ℝ) (A B : Finset ℂ) (hA : A ⊆ S) (hD : B ⊆ S)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hout : ∀ p ∈ A, ∃ D : Finset ℂ, D ⊆ B ∧ k ≤ D.card ∧
      ∀ q ∈ D, q ≠ p ∧ InWindow n φ (q - p))
    (hin : ∀ q ∈ B, ∃ D : Finset ℂ, D ⊆ A ∧ k ≤ D.card ∧
      ∀ p ∈ D, p ≠ q ∧ InWindow n φ (q - p))
    (hN : S.card ≤ 3 * 2 ^ (n - 3) + k) :
    ∃ θ : ℝ, LH1At n S θ := by
  classical
  set u := π / (n : ℝ) with hu_def
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hP := card_eq_R_add_Tplus_add_Tminus_add_Z S n
  obtain ⟨p₀, hp₀, hp₀min⟩ := Finset.exists_min_image A (outRight n φ B) ha
  obtain ⟨q₀, hq₀, hq₀min⟩ := Finset.exists_min_image B (inRight n φ A) hb
  rcases le_total (outRight n φ B p₀) (inRight n φ A q₀) with hle | hle
  · -- A tail has the least right endpoint `t`; its out-neighbours have no up event at `t`.
    set t := outRight n φ B p₀
    obtain ⟨D, hDB, hDk, hDp⟩ := hout p₀ hp₀
    have hflat : D ⊆ Tminus S n t ∪ Z S n t := by
      intro w hw
      have hwS : w ∈ S := hD (hDB hw)
      obtain ⟨hwp, hwin⟩ := hDp w hw
      have hβ := le_outRight (hDB hw) hwp hwin
      obtain ⟨p', hp'A, hp'w, hp'win, hp'eq⟩ := exists_inRight hp₀ hwp.symm hwin
      have hbw : t ≤ inRight n φ A w := hle.trans (hq₀min w (hDB hw))
      have hrange1 := windowLift_mem hn1 hwin
      have hrange2 := windowLift_mem hn1 hp'win
      have hnoUp : ¬ UpEvent S n t w := by
        rintro ⟨s, hs, hsw, m, hm1, hm2⟩
        have hγ : Cong2Pi (Complex.arg (s - w) + (m : ℝ) * (2 * π)) (Complex.arg (s - w)) :=
          ⟨m, by ring⟩
        rcases near_endpoint (u := u) (a := windowLift φ (w - p₀))
            (b := inRight n φ A w) (t := t) (by linarith) hβ hbw hm1 hm2 with h | h
        · exact not_short_turn hn2 hB (hA hp₀) hwS hs hwp.symm hsw.symm
            (cong2Pi_windowLift φ _) hγ (by rw [abs_sub_comm]; exact h)
        · rw [← hp'eq] at h
          exact not_short_turn hn2 hB (hA hp'A) hwS hs hp'w hsw.symm
            (cong2Pi_windowLift φ _) hγ (by rw [abs_sub_comm]; exact h)
      by_cases hdn : DownEvent S n t w
      · exact Finset.mem_union_left _ (mem_Tminus.mpr ⟨hwS, hnoUp, hdn⟩)
      · exact Finset.mem_union_right _ (mem_Z.mpr ⟨hwS, hnoUp, hdn⟩)
    have hc := (Finset.card_le_card hflat).trans (Finset.card_union_le _ _)
    refine ⟨t, ?_⟩
    have hP' := hP t
    have := min_le_left (Tplus S n t).card (Tminus S n t).card
    unfold LH1At
    omega
  · -- A head has the least right endpoint `t`; its in-neighbours have no down event at `t`.
    set t := inRight n φ A q₀
    obtain ⟨D, hDA, hDk, hDp⟩ := hin q₀ hq₀
    have hflat : D ⊆ Tplus S n t ∪ Z S n t := by
      intro w hw
      have hwS : w ∈ S := hA (hDA hw)
      obtain ⟨hwq, hwin⟩ := hDp w hw
      have hβ := le_inRight (hDA hw) hwq hwin
      obtain ⟨q', hq'B, hq'w, hq'win, hq'eq⟩ := exists_outRight hq₀ hwq.symm hwin
      have hbw : t ≤ outRight n φ B w := hle.trans (hp₀min w (hDA hw))
      have hrange1 := windowLift_mem hn1 hwin
      have hrange2 := windowLift_mem hn1 hq'win
      have hnoDown : ¬ DownEvent S n t w := by
        rintro ⟨s, hs, hsw, m, hm1, hm2⟩
        have hγ : Cong2Pi (Complex.arg (w - s) + (m : ℝ) * (2 * π)) (Complex.arg (w - s)) :=
          ⟨m, by ring⟩
        rcases near_endpoint (u := u) (a := windowLift φ (q₀ - w))
            (b := outRight n φ B w) (t := t) (by linarith) hβ hbw hm1 hm2 with h | h
        · exact not_short_turn hn2 hB hs hwS (hD hq₀) hsw hwq hγ
            (cong2Pi_windowLift φ _) h
        · rw [← hq'eq] at h
          exact not_short_turn hn2 hB hs hwS (hD hq'B) hsw hq'w.symm hγ
            (cong2Pi_windowLift φ _) h
      by_cases hup : UpEvent S n t w
      · exact Finset.mem_union_left _ (mem_Tplus.mpr ⟨hwS, hup, hnoDown⟩)
      · exact Finset.mem_union_right _ (mem_Z.mpr ⟨hwS, hup, hnoDown⟩)
    have hc := (Finset.card_le_card hflat).trans (Finset.card_union_le _ _)
    refine ⟨t, ?_⟩
    have hP' := hP t
    have := min_le_right (Tplus S n t).card (Tminus S n t).card
    unfold LH1At
    omega

/-- A window `k`-core with `S.card ≤ 3 * 2 ^ (n - 3) + k` bounds a valid set by `5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_window_core {n k : ℕ} (hn : 4 ≤ n) (hk : 0 < k)
    (S : Finset ℂ) (hB : Crossing.StrictAngleBound (π / n) S)
    (φ : ℝ) (A B : Finset ℂ) (hA : A ⊆ S) (hD : B ⊆ S)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hout : ∀ p ∈ A, ∃ D : Finset ℂ, D ⊆ B ∧ k ≤ D.card ∧
      ∀ q ∈ D, q ≠ p ∧ InWindow n φ (q - p))
    (hin : ∀ q ∈ B, ∃ D : Finset ℂ, D ⊆ A ∧ k ≤ D.card ∧
      ∀ p ∈ D, p ≠ q ∧ InWindow n φ (q - p))
    (hN : S.card ≤ 3 * 2 ^ (n - 3) + k) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  obtain ⟨θ, hθ⟩ := exists_lh1_of_window_core hn hk S hB φ A B hA hD ha hb hout hin hN
  exact card_le_five_mul_of_LH1At (by omega) hB hθ

/-- **Conditional Sendov bridge from window cores.** If every valid set with at least
`5 * 2 ^ (n - 3) + 1` points carries a window `k`-core with `S.card ≤ 3 * 2 ^ (n - 3) + k`,
Sendov's determination holds on `2 ^ (n - 1) < N ≤ 2 ^ n`. -/
theorem sendov_of_window_core {n N : ℕ} (hn : 4 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hCore : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card →
      ∃ (k : ℕ) (φ : ℝ) (A B : Finset ℂ), 0 < k ∧ A ⊆ S ∧ B ⊆ S ∧ A.Nonempty ∧ B.Nonempty ∧
        (∀ p ∈ A, ∃ D : Finset ℂ, D ⊆ B ∧ k ≤ D.card ∧
          ∀ q ∈ D, q ≠ p ∧ InWindow n φ (q - p)) ∧
        (∀ q ∈ B, ∃ D : Finset ℂ, D ⊆ A ∧ k ≤ D.card ∧
          ∀ p ∈ D, p ≠ q ∧ InWindow n φ (q - p)) ∧
        S.card ≤ 3 * 2 ^ (n - 3) + k) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_LH1 (by omega) h1 h2 fun S hB hc => by
    obtain ⟨k, φ, A, B, hk, hA, hD, ha, hb, hout, hin, hN⟩ := hCore S hB hc
    exact exists_lh1_of_window_core hn hk S hB φ A B hA hD ha hb hout hin hN

/-- The direction of `z` lies in the open arc `(θ - π / n, θ + (j + 1) * π / n)` modulo `2π`. -/
def InArc (n j : ℕ) (θ : ℝ) (z : ℂ) : Prop :=
  ∃ k : ℤ, θ - π / (n : ℝ) < Complex.arg z + (k : ℝ) * (2 * π) ∧
    Complex.arg z + (k : ℝ) * (2 * π) < θ + ((j : ℝ) + 1) * (π / (n : ℝ))

/-- **Arc-free bound.** A valid set none of whose ordered pair directions lies in the open arc
`(θ - u, θ + (j + 1) u)` has at most `2 ^ (n - 2 - j)` points (`j = 0` is the flat-side bound). -/
theorem card_le_of_arc_free {n j : ℕ} (hn : j + 3 ≤ n) (F : Finset ℂ)
    (hB : StrictAngleBound (π / n) F) (θ : ℝ)
    (hF : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬ InArc n j θ (q - p)) :
    F.card ≤ 2 ^ (n - 2 - j) := by
  classical
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hnR : (j : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = π / (n : ℝ) := ⟨_, rfl⟩
  rw [← hu_def] at hB
  have hu : 0 < u := by rw [hu_def]; positivity
  have hnu : (n : ℝ) * u = π := by rw [hu_def]; field_simp
  have hu_lt : 2 * u < π := by nlinarith
  have hju : ((j : ℝ) + 1) * u = u + (j : ℝ) * u := by ring
  have hju0 : 0 ≤ (j : ℝ) * u := mul_nonneg hj0 hu.le
  let dir : F → F → ℝ := fun p q =>
    toIcoMod Real.two_pi_pos θ (Complex.arg ((q : ℂ) - (p : ℂ)))
  have hdir_lo : ∀ p q : F, θ ≤ dir p q := fun p q =>
    (toIcoMod_mem_Ico Real.two_pi_pos θ _).1
  have hdir_hi : ∀ p q : F, dir p q < θ + 2 * π := fun p q =>
    (toIcoMod_mem_Ico Real.two_pi_pos θ _).2
  have hdir_polar : ∀ {p q : F}, p ≠ q →
      ∃ r : ℝ, 0 < r ∧ (q : ℂ) - (p : ℂ) = (r : ℂ) * Complex.exp ((dir p q : ℂ) * Complex.I) := by
    intro p q hpq
    have hne : (q : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
    refine ⟨‖(q : ℂ) - (p : ℂ)‖, norm_pos_iff.mpr hne, ?_⟩
    rw [cong2Pi_iff_exp_eq.mp (cong2Pi_toIcoMod θ (Complex.arg ((q : ℂ) - (p : ℂ))))]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hdir_rev : ∀ {p q : F}, p ≠ q →
      dir q p = if dir p q < θ + π then dir p q + π else dir p q - π := by
    intro p q hpq
    obtain ⟨r1, hr1, hp1⟩ := hdir_polar hpq
    obtain ⟨r2, hr2, hp2⟩ := hdir_polar hpq.symm
    have hneg : (p : ℂ) - (q : ℂ) = -((q : ℂ) - (p : ℂ)) := by ring
    have hr12 : r2 = r1 := by
      have h1 := congrArg norm hp1
      have h2 := congrArg norm hp2
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr1.le, Real.norm_of_nonneg hr2.le] at h1 h2
      rw [hneg, norm_neg] at h2; linarith
    subst hr12
    have hexp : Complex.exp ((dir q p : ℂ) * Complex.I) =
        Complex.exp (((dir p q + π : ℝ) : ℂ) * Complex.I) := by
      have hrne : (r2 : ℂ) ≠ 0 := by exact_mod_cast hr2.ne'
      apply mul_left_cancel₀ hrne
      rw [← hp2, hneg, hp1]
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hc := cong2Pi_iff_exp_eq.mpr hexp
    have hlo1 := hdir_lo p q; have hhi1 := hdir_hi p q
    have hlo2 := hdir_lo q p; have hhi2 := hdir_hi q p
    split_ifs with hlt
    · exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
    · have hc' : Cong2Pi (dir q p) (dir p q - π) := cong2Pi_trans hc ⟨1, by ring⟩
      exact eq_of_cong2Pi_of_abs_lt hc' (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
  -- An arc-free direction, normalized into `[θ, θ + 2π)`, lies in `[θ + u + j u, θ + 2π - u]`.
  have hdir_out : ∀ {p q : F}, p ≠ q →
      θ + u + (j : ℝ) * u ≤ dir p q ∧ dir p q ≤ θ + 2 * π - u := by
    intro p q hpq
    have hnw := hF p p.2 q q.2 (fun h => hpq (Subtype.ext h))
    obtain ⟨m, hm⟩ := cong2Pi_toIcoMod θ (Complex.arg ((q : ℂ) - (p : ℂ)))
    have hlo := hdir_lo p q
    have hhi := hdir_hi p q
    change dir p q - _ = _ at hm
    constructor
    · by_contra hlt
      exact hnw ⟨m, by rw [← hu_def]; linarith, by rw [← hu_def, hju]; linarith [not_le.mp hlt]⟩
    · by_contra hgt
      exact hnw ⟨m - 1, by rw [← hu_def]; push_cast; linarith [not_le.mp hgt],
        by rw [← hu_def, hju]; push_cast; linarith⟩
  -- Closed arcs `[θ + u + j u + k u, θ + u + j u + (k + 1) u]`, `k < n - 2 - j`.
  let InFwd : Fin (n - 2 - j) → F → F → Prop := fun k p q =>
    p ≠ q ∧ θ + u + (j : ℝ) * u + (k.val : ℝ) * u ≤ dir p q ∧
      dir p q ≤ θ + u + (j : ℝ) * u + ((k.val : ℝ) + 1) * u
  have hno_path : ∀ (k : Fin (n - 2 - j)) (p q r : F), InFwd k p q → InFwd k q r → False := by
    intro k p q r ⟨hpq, h1lo, h1hi⟩ ⟨hqr, h2lo, h2hi⟩
    have hk : (k.val : ℝ) + 1 + (j : ℝ) ≤ (n : ℝ) - 2 := by
      have h := k.isLt
      have h' : k.val + 1 + j + 2 ≤ n := by omega
      have h'' : ((k.val + 1 + j + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h'
      push_cast at h''; linarith
    have hku : (j : ℝ) * u + ((k.val : ℝ) + 1) * u ≤ π - 2 * u := by
      have := mul_le_mul_of_nonneg_right hk hu.le
      nlinarith
    have hlt_pi : dir p q < θ + π := by linarith
    have hrev : dir q p = dir p q + π := by rw [hdir_rev hpq, if_pos hlt_pi]
    have hpr : p ≠ r := by
      intro hpr
      subst hpr
      linarith
    obtain ⟨r1, hr1, hp1⟩ := hdir_polar hpq.symm
    obtain ⟨r2, hr2, hp2⟩ := hdir_polar hqr
    have hang_ge : π - u ≤ EuclideanGeometry.angle (p : ℂ) (q : ℂ) (r : ℂ) := by
      by_cases hcmp : dir p q ≤ dir q r
      · have hang := ErdosSzekeresStrict.angle_of_polar_le_pi hr2 hr1 hp2 hp1
          (by rw [hrev]; linarith) (by rw [hrev]; linarith)
        rw [EuclideanGeometry.angle_comm, hang, hrev]
        linarith
      · have hang := ErdosSzekeresStrict.angle_of_polar_ge_pi hr2 hr1 hp2 hp1
          (by rw [hrev]; linarith) (by rw [hrev]; linarith [Real.pi_pos])
        rw [EuclideanGeometry.angle_comm, hang, hrev]
        linarith
    have hlt := hB (p : ℂ) p.2 (q : ℂ) q.2 (r : ℂ) r.2
      (fun h => hpq (Subtype.ext h)) (fun h => hqr (Subtype.ext h.symm))
      (fun h => hpr (Subtype.ext h))
    linarith
  -- A direction in `[θ + u + j u, θ + π - u]` lies in one of the `n - 2 - j` closed arcs.
  have harc : ∀ {x y : F}, x ≠ y → dir x y ≤ θ + π - u →
      ∃ k : Fin (n - 2 - j), InFwd k x y := by
    intro x y hxy hle
    have hlo := (hdir_out hxy).1
    have hnn : 0 ≤ (dir x y - θ - u - (j : ℝ) * u) / u := div_nonneg (by linarith) hu.le
    by_cases hlt : (dir x y - θ - u - (j : ℝ) * u) / u < ((n - 2 - j : ℕ) : ℝ)
    · refine ⟨⟨Nat.floor ((dir x y - θ - u - (j : ℝ) * u) / u), (Nat.floor_lt hnn).mpr hlt⟩,
        hxy, ?_, ?_⟩
      · have h := (le_div_iff₀ hu).mp (Nat.floor_le hnn)
        change θ + u + (j : ℝ) * u +
          ((Nat.floor ((dir x y - θ - u - (j : ℝ) * u) / u) : ℕ) : ℝ) * u ≤ dir x y
        linarith
      · have h := (div_lt_iff₀ hu).mp
          (Nat.lt_floor_add_one ((dir x y - θ - u - (j : ℝ) * u) / u))
        change dir x y ≤ θ + u + (j : ℝ) * u +
          (((Nat.floor ((dir x y - θ - u - (j : ℝ) * u) / u) : ℕ) : ℝ) + 1) * u
        linarith
    · have hcast2 : ((n - 2 - j : ℕ) : ℝ) = (n : ℝ) - 2 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      have hcast3 : ((n - 3 - j : ℕ) : ℝ) = (n : ℝ) - 3 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      have hge := (le_div_iff₀ hu).mp (not_lt.mp hlt)
      rw [hcast2] at hge
      refine ⟨⟨n - 3 - j, by omega⟩, hxy, ?_, ?_⟩
      · change θ + u + (j : ℝ) * u + ((n - 3 - j : ℕ) : ℝ) * u ≤ dir x y
        rw [hcast3]; nlinarith
      · change dir x y ≤ θ + u + (j : ℝ) * u + (((n - 3 - j : ℕ) : ℝ) + 1) * u
        rw [hcast3]; nlinarith
  have hpair_arc : ∀ {p q : F}, p ≠ q → ∃ k : Fin (n - 2 - j), InFwd k p q ∨ InFwd k q p := by
    intro p q hpq
    by_cases hlt : dir p q < θ + π
    · have hrev : dir q p = dir p q + π := by rw [hdir_rev hpq, if_pos hlt]
      have hout := (hdir_out hpq.symm).2
      obtain ⟨k, hk⟩ := harc hpq (by linarith)
      exact ⟨k, Or.inl hk⟩
    · have hrev : dir q p = dir p q - π := by rw [hdir_rev hpq, if_neg hlt]
      have hout := (hdir_out hpq).2
      obtain ⟨k, hk⟩ := harc hpq.symm (by linarith)
      exact ⟨k, Or.inr hk⟩
  -- Binary code: `c p k` records whether some arc-`k` step ends at `p`.
  let c : F → (Fin (n - 2 - j) → Bool) := fun p k => decide (∃ q : F, InFwd k q p)
  have hc_inj : Function.Injective c := by
    intro p q heq
    by_contra hpq
    obtain ⟨k, hfwd | hfwd⟩ := hpair_arc hpq
    · have hq : c q k = true := by simp only [c, decide_eq_true_eq]; exact ⟨p, hfwd⟩
      have hp : c p k = true := by rw [heq]; exact hq
      simp only [c, decide_eq_true_eq] at hp
      obtain ⟨w, hw⟩ := hp
      exact hno_path k w p q hw hfwd
    · have hp : c p k = true := by simp only [c, decide_eq_true_eq]; exact ⟨q, hfwd⟩
      have hq : c q k = true := by rw [← heq]; exact hp
      simp only [c, decide_eq_true_eq] at hq
      obtain ⟨w, hw⟩ := hq
      exact hno_path k w q p hw hfwd
  have hcard := Fintype.card_le_of_injective c hc_inj
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard

/-- Valleys `R_L`: points of `R` whose in-events lift into `(θ - u, θ)` and whose out-events lift
into `(θ, θ + u)`. -/
noncomputable def RL (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → windowLift θ (v - w) < θ) ∧
      (InWindow n θ (w - v) → θ < windowLift θ (w - v))) (Classical.decPred _) (R S n θ)

/-- Peaks `R_R`: points of `R` whose in-events lift into `(θ, θ + u)` and whose out-events lift
into `(θ - u, θ)`. -/
noncomputable def RR (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → θ < windowLift θ (v - w)) ∧
      (InWindow n θ (w - v) → windowLift θ (w - v) < θ)) (Classical.decPred _) (R S n θ)

lemma mem_RL {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ RL S n θ ↔ v ∈ R S n θ ∧ ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → windowLift θ (v - w) < θ) ∧
      (InWindow n θ (w - v) → θ < windowLift θ (w - v)) := by
  simp only [RL, Finset.mem_filter]

lemma mem_RR {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ RR S n θ ↔ v ∈ R S n θ ∧ ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → θ < windowLift θ (v - w)) ∧
      (InWindow n θ (w - v) → windowLift θ (w - v) < θ) := by
  simp only [RR, Finset.mem_filter]

/-- **Lemma B (turn split).** Every point of `R` is a valley or a peak. -/
theorem R_eq_RL_union_RR {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) : R S n θ = RL S n θ ∪ RR S n θ := by
  ext v
  simp only [Finset.mem_union, mem_RL, mem_RR]
  constructor
  · intro hv
    obtain ⟨hvS, ⟨q, hq, hqv, hwq⟩, ⟨p, hp, hpv, hwp⟩⟩ := mem_R.mp hv
    have hn1 : 1 ≤ n := by omega
    -- An in-event and an out-event of `v` are more than `u` apart.
    have hsep : ∀ p' ∈ S, p' ≠ v → InWindow n θ (v - p') → ∀ q' ∈ S, q' ≠ v →
        InWindow n θ (q' - v) → π / n < |windowLift θ (v - p') - windowLift θ (q' - v)| := by
      intro p' hp' hp'v hwp' q' hq' hq'v hwq'
      by_contra hle
      exact not_short_turn hn hB hp' hvS hq' hp'v hq'v.symm (cong2Pi_windowLift θ _)
        (cong2Pi_windowLift θ _) (not_lt.mp hle)
    have hβ := windowLift_mem hn1 hwp
    have hα := windowLift_mem hn1 hwq
    by_cases hlt : windowLift θ (v - p) < θ
    · -- Valley: every out-event lies above `θ`, so every in-event lies below `θ`.
      have hout : ∀ w ∈ S, w ≠ v → InWindow n θ (w - v) → θ < windowLift θ (w - v) := by
        intro w hw hwv hww
        have h := hsep p hp hpv hwp w hw hwv hww
        have hr := windowLift_mem hn1 hww
        rcases lt_abs.mp h with h | h <;> linarith
      have hαθ := hout q hq hqv hwq
      refine Or.inl ⟨hv, fun w hw hwv => ⟨fun hww => ?_, hout w hw hwv⟩⟩
      have h := hsep w hw hwv hww q hq hqv hwq
      have hr := windowLift_mem hn1 hww
      rcases lt_abs.mp h with h | h <;> linarith
    · -- Peak: every out-event lies below `θ`, so every in-event lies above `θ`.
      have hout : ∀ w ∈ S, w ≠ v → InWindow n θ (w - v) → windowLift θ (w - v) < θ := by
        intro w hw hwv hww
        have h := hsep p hp hpv hwp w hw hwv hww
        have hr := windowLift_mem hn1 hww
        rcases lt_abs.mp h with h | h <;> linarith
      have hαθ := hout q hq hqv hwq
      refine Or.inr ⟨hv, fun w hw hwv => ⟨fun hww => ?_, hout w hw hwv⟩⟩
      have h := hsep w hw hwv hww q hq hqv hwq
      have hr := windowLift_mem hn1 hww
      rcases lt_abs.mp h with h | h <;> linarith
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

/-- **Corollary B1, valleys:** `|R_L ∪ Z| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_RL_union_Z_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) : (RL S n θ ∪ Z S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  classical
  have hsub : RL S n θ ∪ Z S n θ ⊆ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact (mem_R.mp (mem_RL.mp h).1).1
    · exact (mem_Z.mp h).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) θ ?_
  intro p hp q hq hpq hw
  rcases Finset.mem_union.mp hq with hq' | hq'
  · rcases Finset.mem_union.mp hp with hp' | hp'
    · have h1 := ((mem_RL.mp hq').2 p (hsub hp) hpq).1 hw
      have h2 := ((mem_RL.mp hp').2 q (hsub hq) hpq.symm).2 hw
      linarith
    · exact (mem_Z.mp hp').2.1 ⟨q, hsub hq, hpq.symm, hw⟩
  · exact (mem_Z.mp hq').2.2 ⟨p, hsub hp, hpq, hw⟩

/-- **Corollary B1, peaks:** `|R_R ∪ Z| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_RR_union_Z_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) : (RR S n θ ∪ Z S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  classical
  have hsub : RR S n θ ∪ Z S n θ ⊆ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact (mem_R.mp (mem_RR.mp h).1).1
    · exact (mem_Z.mp h).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) θ ?_
  intro p hp q hq hpq hw
  rcases Finset.mem_union.mp hq with hq' | hq'
  · rcases Finset.mem_union.mp hp with hp' | hp'
    · have h1 := ((mem_RR.mp hq').2 p (hsub hp) hpq).1 hw
      have h2 := ((mem_RR.mp hp').2 q (hsub hq) hpq.symm).2 hw
      linarith
    · exact (mem_Z.mp hp').2.1 ⟨q, hsub hq, hpq.symm, hw⟩
  · exact (mem_Z.mp hq').2.2 ⟨p, hsub hp, hpq, hw⟩

/-- **L5 (valley exclusion).** If every valley has an in-event lifted at most `m` and an
out-event lifted at least `M`, with `M - m ≥ u`, then every pair direction inside `R_L` avoids
`(m - u, m + 2 u)`, so `|R_L| ≤ 2 ^ (n - 3)`. -/
theorem card_RL_le_of_gap {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {θ m M : ℝ} (hgap : m + π / n ≤ M)
    (hm : ∀ v ∈ RL S n θ, ∃ p ∈ S, p ≠ v ∧ InWindow n θ (v - p) ∧ windowLift θ (v - p) ≤ m)
    (hM : ∀ v ∈ RL S n θ, ∃ q ∈ S, q ≠ v ∧ InWindow n θ (q - v) ∧ M ≤ windowLift θ (q - v)) :
    (RL S n θ).card ≤ 2 ^ (n - 3) := by
  have hRS : RL S n θ ⊆ S := fun v hv => (mem_R.mp (mem_RL.mp hv).1).1
  have h := card_le_of_arc_free (j := 1) (by omega) (RL S n θ) (strictAngleBound_mono hB hRS) m ?_
  · rwa [show n - 2 - 1 = n - 3 by omega] at h
  rintro v hv w hw hvw ⟨k, hk1, hk2⟩
  simp only [Nat.cast_one] at hk2
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hd : Cong2Pi (Complex.arg (w - v) + (k : ℝ) * (2 * π)) (Complex.arg (w - v)) :=
    ⟨k, by ring⟩
  obtain ⟨p, hp, hpv, hpw, hpm⟩ := hm v hv
  obtain ⟨q, hq, hqw, hqw', hqM⟩ := hM w hw
  have hpr := windowLift_mem hn1 hpw
  have hqr := windowLift_mem hn1 hqw'
  have hvp := ((mem_RL.mp hv).2 p hp hpv).1 hpw
  have hwq := ((mem_RL.mp hw).2 q hq hqw).2 hqw'
  by_cases hlo : Complex.arg (w - v) + (k : ℝ) * (2 * π) ≤ θ - π / n
  · exact not_short_turn hn2 hB hp (hRS hv) (hRS hw) hpv hvw (cong2Pi_windowLift θ _) hd
      (by rw [abs_le]; constructor <;> linarith)
  by_cases hhi : θ + π / n ≤ Complex.arg (w - v) + (k : ℝ) * (2 * π)
  · exact not_short_turn hn2 hB (hRS hv) (hRS hw) hq hvw hqw.symm hd (cong2Pi_windowLift θ _)
      (by rw [abs_le]; constructor <;> linarith)
  have hin : InWindow n θ (w - v) := ⟨k, by linarith, by linarith⟩
  have h1 := ((mem_RL.mp hw).2 v (hRS hv) hvw).1 hin
  have h2 := ((mem_RL.mp hv).2 w (hRS hw) hvw.symm).2 hin
  linarith

/-- The open route condition `RL` of Opus-1 at direction `θ`: no peaks, and either no valleys
or a valley gap `M - m ≥ u`. -/
def RouteRL (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Prop :=
  RR S n θ = ∅ ∧ (RL S n θ = ∅ ∨ ∃ m M : ℝ, m + π / n ≤ M ∧
    (∀ v ∈ RL S n θ, ∃ p ∈ S, p ≠ v ∧ InWindow n θ (v - p) ∧ windowLift θ (v - p) ≤ m) ∧
    (∀ v ∈ RL S n θ, ∃ q ∈ S, q ≠ v ∧ InWindow n θ (q - v) ∧ M ≤ windowLift θ (q - v)))

/-- **`RL ⇒ LH1`.** Without peaks, `R = R_L`, and `|R_L| ≤ 2 ^ (n - 3)` with
`|T-| + |Z| ≤ 2 * 2 ^ (n - 3)` gives `LH1`. -/
theorem exists_lh1_of_RL {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {θ : ℝ} (h : RouteRL n S θ) : LH1At n S θ := by
  obtain ⟨hRR, hRL⟩ := h
  have hR : R S n θ = RL S n θ := by
    rw [R_eq_RL_union_RR (by omega) hB θ, hRR, Finset.union_empty]
  have hcard : (RL S n θ).card ≤ 2 ^ (n - 3) := by
    rcases hRL with h0 | ⟨m, M, hgap, hm, hM⟩
    · rw [h0, Finset.card_empty]; exact Nat.zero_le _
    · exact card_RL_le_of_gap hn hB hgap hm hM
  have hD := card_Tminus_add_card_Z_le (by omega) hB θ
  have := min_le_right (Tplus S n θ).card (Tminus S n θ).card
  unfold LH1At
  rw [hR]
  omega

/-- **Conditional Sendov bridge from route `RL`.** -/
theorem sendov_of_RL {n N : ℕ} (hn : 4 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hRL : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, RouteRL n S θ) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_LH1 (by omega) h1 h2 fun S hB hc =>
    (hRL S hB hc).imp fun _ => exists_lh1_of_RL hn hB

/-- `Q10`: points whose in-events all lift into `[θ, θ + u)` and whose out-events all lift into
`(θ - u, θ)`, i.e. sector labels `c0 ∈ {1, *}` and `c1 ∈ {0, *}` for `c0 = (θ - u, θ)`,
`c1 = [θ, θ + u)`. On `T+` this is `ℓ_c1 = *`; on `T-` it is `ℓ_c0 = *`. -/
noncomputable def Q10 (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → θ ≤ windowLift θ (v - w)) ∧
      (InWindow n θ (w - v) → windowLift θ (w - v) < θ)) (Classical.decPred _) S

/-- `Q01`: points whose in-events all lift into `(θ - u, θ)` and whose out-events all lift into
`[θ, θ + u)` (labels `c0 ∈ {0, *}`, `c1 ∈ {1, *}`). -/
noncomputable def Q01 (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → windowLift θ (v - w) < θ) ∧
      (InWindow n θ (w - v) → θ ≤ windowLift θ (w - v))) (Classical.decPred _) S

lemma mem_Q10 {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ Q10 S n θ ↔ v ∈ S ∧ ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → θ ≤ windowLift θ (v - w)) ∧
      (InWindow n θ (w - v) → windowLift θ (w - v) < θ) := by
  simp only [Q10, Finset.mem_filter]

lemma mem_Q01 {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ Q01 S n θ ↔ v ∈ S ∧ ∀ w ∈ S, w ≠ v →
      (InWindow n θ (v - w) → windowLift θ (v - w) < θ) ∧
      (InWindow n θ (w - v) → θ ≤ windowLift θ (w - v)) := by
  simp only [Q01, Finset.mem_filter]

/-- The four window classes cut any finset `X` into disjoint parts. -/
lemma card_classes_inter_le (S X : Finset ℂ) (n : ℕ) (θ : ℝ) :
    (X ∩ R S n θ).card + (X ∩ Tplus S n θ).card + (X ∩ Tminus S n θ).card +
      (X ∩ Z S n θ).card ≤ X.card := by
  have h1 : Disjoint (X ∩ R S n θ) (X ∩ Tplus S n θ) := Finset.disjoint_left.mpr fun v hv hT => by
    simp only [Finset.mem_inter, mem_R, mem_Tplus] at hv hT; tauto
  have h2 : Disjoint (X ∩ R S n θ ∪ X ∩ Tplus S n θ) (X ∩ Tminus S n θ) :=
    Finset.disjoint_left.mpr fun v hv hT => by
      simp only [Finset.mem_union, Finset.mem_inter, mem_R, mem_Tplus, mem_Tminus] at hv hT; tauto
  have h3 : Disjoint (X ∩ R S n θ ∪ X ∩ Tplus S n θ ∪ X ∩ Tminus S n θ) (X ∩ Z S n θ) :=
    Finset.disjoint_left.mpr fun v hv hT => by
      simp only [Finset.mem_union, Finset.mem_inter, mem_R, mem_Tplus, mem_Tminus, mem_Z] at hv hT
      tauto
  have hsub : X ∩ R S n θ ∪ X ∩ Tplus S n θ ∪ X ∩ Tminus S n θ ∪ X ∩ Z S n θ ⊆ X := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_inter] at hv
    tauto
  have h := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1] at h

/-- No pair direction of `Q10` lies in the window, so `|Q10| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_Q10_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) : (Q10 S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hsub : Q10 S n θ ⊆ S := fun v hv => (mem_Q10.mp hv).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) θ ?_
  intro p hp q hq hpq hw
  have h1 := ((mem_Q10.mp hq).2 p (hsub hp) hpq).1 hw
  have h2 := ((mem_Q10.mp hp).2 q (hsub hq) hpq.symm).2 hw
  linarith

/-- No pair direction of `Q01` lies in the window, so `|Q01| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_Q01_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) : (Q01 S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hsub : Q01 S n θ ⊆ S := fun v hv => (mem_Q01.mp hv).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) θ ?_
  intro p hp q hq hpq hw
  have h1 := ((mem_Q01.mp hq).2 p (hsub hp) hpq).1 hw
  have h2 := ((mem_Q01.mp hp).2 q (hsub hq) hpq.symm).2 hw
  linarith

/-- **Lemma Q (Q10).** `r_R + z + #T+⟨ℓ_c1 = *⟩ + #T-⟨ℓ_c0 = *⟩ ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_RR_add_Z_add_Q10_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    (RR S n θ).card + (Z S n θ).card + (Q10 S n θ ∩ Tplus S n θ).card +
      (Q10 S n θ ∩ Tminus S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hc := card_classes_inter_le S (Q10 S n θ) n θ
  have hQ := card_Q10_le hn hB θ
  have hRR : RR S n θ ⊆ Q10 S n θ ∩ R S n θ := fun v hv => by
    obtain ⟨hvR, hv'⟩ := mem_RR.mp hv
    exact Finset.mem_inter.mpr ⟨mem_Q10.mpr ⟨(mem_R.mp hvR).1, fun w hw hwv =>
      ⟨fun h => ((hv' w hw hwv).1 h).le, (hv' w hw hwv).2⟩⟩, hvR⟩
  have hZ : Z S n θ ⊆ Q10 S n θ ∩ Z S n θ := fun v hv => by
    obtain ⟨hvS, hnu, hnd⟩ := mem_Z.mp hv
    exact Finset.mem_inter.mpr ⟨mem_Q10.mpr ⟨hvS, fun w hw hwv =>
      ⟨fun h => absurd ⟨w, hw, hwv, h⟩ hnd, fun h => absurd ⟨w, hw, hwv, h⟩ hnu⟩⟩, hv⟩
  have h1 := Finset.card_le_card hRR
  have h2 := Finset.card_le_card hZ
  omega

/-- **Lemma Q (Q01).** `r_L + z + #T+⟨ℓ_c0 = *⟩ + #T-⟨ℓ_c1 = *⟩ ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_RL_add_Z_add_Q01_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    (RL S n θ).card + (Z S n θ).card + (Q01 S n θ ∩ Tplus S n θ).card +
      (Q01 S n θ ∩ Tminus S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hc := card_classes_inter_le S (Q01 S n θ) n θ
  have hQ := card_Q01_le hn hB θ
  have hRL : RL S n θ ⊆ Q01 S n θ ∩ R S n θ := fun v hv => by
    obtain ⟨hvR, hv'⟩ := mem_RL.mp hv
    exact Finset.mem_inter.mpr ⟨mem_Q01.mpr ⟨(mem_R.mp hvR).1, fun w hw hwv =>
      ⟨(hv' w hw hwv).1, fun h => ((hv' w hw hwv).2 h).le⟩⟩, hvR⟩
  have hZ : Z S n θ ⊆ Q01 S n θ ∩ Z S n θ := fun v hv => by
    obtain ⟨hvS, hnu, hnd⟩ := mem_Z.mp hv
    exact Finset.mem_inter.mpr ⟨mem_Q01.mpr ⟨hvS, fun w hw hwv =>
      ⟨fun h => absurd ⟨w, hw, hwv, h⟩ hnd, fun h => absurd ⟨w, hw, hwv, h⟩ hnu⟩⟩, hv⟩
  have h1 := Finset.card_le_card hRL
  have h2 := Finset.card_le_card hZ
  omega

end PlanarWindow

end Erdos504
