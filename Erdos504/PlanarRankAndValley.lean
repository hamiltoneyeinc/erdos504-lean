import Erdos504.PlanarTheoremX

/-!
# Universal rank identity, the bad-bound Sendov bridge, and the full-grid charge identity

Write `u = π / n` and `U = 2 ^ (n - 3)`. Fix a generic direction `φ`.

* `lowCount_minus_eq`, `lowCount_plus_eq`: for every site `x`, the number of sites strictly below
  `x` in `coneL (φ - u)` is `|in(x)| + |South(x)|`, and in `coneL (φ + u)` it is
  `|out(x)| + |South(x)|`.
* `rankMinus_eq_one_add_in_add_south`, `rankPlus_eq_one_add_out_add_south` (`SC*`): the closed
  ranks are one more.
* `mem_N2U_iff_south_add_min_deg`: `x ∈ N2U ↔ 2U ≤ |South(x)| + min |in(x)| |out(x)|`.
* `N2U_subset_RR_iff_bad_bound`: `N2U ⊆ RR` exactly when every non-peak has
  `|South(x)| + min |in(x)| |out(x)| < 2U`.
* `sendov_all_n_of_bad_bound_ge7`, `card_le_five_mul_of_bad_bound_ge7`: the bad bound at a generic
  direction for every large valid set at levels `n ≥ 7` gives Sendov at every level `n ≥ 3`.
* `valley_no_equal_height`, `valley_lower_cone`, `valley_lower_narrow`, `valley_lower_in_south`,
  `valley_low_eq_south` (Lemma R): no site sits at a valley's height; a lower site sees the valley
  inside the cone `(o + u, i + π - u)` for every out-lift `o` and in-lift `i`; the lower sites are
  exactly the open south cone.
* `two_mul_card_add_hole_add_S2_eq` (full-grid charge identity): disjoint subcubes `Q_v` of
  `Fin n → Bool` with `|Q_v| = 2 ^ f v` satisfy `2|S| + H + S_2 = 2 ^ n + P`.
* `compat_disjoint`, `card_compat`, `charge_of_forced_bits`: subcubes cut out by partial bit
  assignments have `2 ^ (free count)` words, two assignments with opposite forced bits at one
  coordinate give disjoint subcubes, and the charge identity holds for such a family.
* `binChord_symm`, `binChord_consistent`, `exists_binChord`, `planar_charge_identity`: each chord
  lies in one of `n` oriented `u`-bins, reversal flips the orientation, validity forbids opposite
  orientations at one site in one bin, so the forced-bit subcubes of a valid set are disjoint and
  `2|S| + H + S_2 = 2 ^ n + P` holds for every valid set.
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing

/-! ### In- and out-neighbours -/

/-- In-neighbours of `x`: sites `a ≠ x` with `x - a` in the window `J_φ`. -/
noncomputable def inNeighbors (n : ℕ) (S : Finset ℂ) (φ : ℝ) (x : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun a => a ≠ x ∧ InWindow n φ (x - a)) (Classical.decPred _) S

/-- Out-neighbours of `x`: sites `b ≠ x` with `b - x` in the window `J_φ`. -/
noncomputable def outNeighbors (n : ℕ) (S : Finset ℂ) (φ : ℝ) (x : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun b => b ≠ x ∧ InWindow n φ (b - x)) (Classical.decPred _) S

lemma coneL_sub_swap (a : ℝ) (z w : ℂ) : coneL a (w - z) = -coneL a (z - w) := by
  simp only [coneL, Complex.sub_im, Complex.sub_re]; ring

/-! ### Universal rank identity -/

/-- Strict rank in `coneL (φ - u)`: `lowCount = |in(x)| + |South(x)|`. -/
theorem lowCount_minus_eq {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ)
    {x : ℂ} (hx : x ∈ S) :
    lowCount (φ - π / n) S x = (inNeighbors n S φ x).card + (SouthCone n S φ x).card := by
  classical
  have hdisj : Disjoint (inNeighbors n S φ x) (SouthCone n S φ x) := by
    rw [Finset.disjoint_left]
    intro p hp hs
    simp only [inNeighbors, SouthCone, Finset.mem_filter] at hp hs
    have := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hp.2.1.symm, hp.2.2⟩).2
    linarith [hs.2.2]
  rw [← Finset.card_union_of_disjoint hdisj]
  unfold lowCount
  congr 1
  ext p
  simp only [inNeighbors, SouthCone, Finset.mem_filter, Finset.mem_union]
  rw [show coneL (φ - π / n) p < coneL (φ - π / n) x ↔ 0 < coneL (φ - π / n) (x - p) by
    rw [coneL_sub]; constructor <;> intro h <;> linarith]
  constructor
  · rintro ⟨hp, h1⟩
    have hpx : p ≠ x := by rintro rfl; simp [coneL] at h1
    rcases lt_or_gt_of_ne (hG p hp x hx hpx).2.2 with h2 | h2
    · exact Or.inl ⟨hp, hpx, ((inWindow_iff_cone hn).mpr ⟨h1, h2⟩).2⟩
    · exact Or.inr ⟨hp, h1, h2⟩
  · rintro (⟨hp, hpx, hw⟩ | ⟨hp, h1, _⟩)
    · exact ⟨hp, ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hpx.symm, hw⟩).1⟩
    · exact ⟨hp, h1⟩

/-- Strict rank in `coneL (φ + u)`: `lowCount = |out(x)| + |South(x)|`. -/
theorem lowCount_plus_eq {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ)
    {x : ℂ} (hx : x ∈ S) :
    lowCount (φ + π / n) S x = (outNeighbors n S φ x).card + (SouthCone n S φ x).card := by
  classical
  have hdisj : Disjoint (outNeighbors n S φ x) (SouthCone n S φ x) := by
    rw [Finset.disjoint_left]
    intro p hp hs
    simp only [outNeighbors, SouthCone, Finset.mem_filter] at hp hs
    have := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hp.2.1, hp.2.2⟩).1
    rw [coneL_sub_swap] at this
    linarith [hs.2.1]
  rw [← Finset.card_union_of_disjoint hdisj]
  unfold lowCount
  congr 1
  ext p
  simp only [outNeighbors, SouthCone, Finset.mem_filter, Finset.mem_union]
  rw [show coneL (φ + π / n) p < coneL (φ + π / n) x ↔ 0 < coneL (φ + π / n) (x - p) by
    rw [coneL_sub]; constructor <;> intro h <;> linarith]
  constructor
  · rintro ⟨hp, h2⟩
    have hpx : p ≠ x := by rintro rfl; simp [coneL] at h2
    rcases lt_or_gt_of_ne (hG p hp x hx hpx).2.1 with h1 | h1
    · refine Or.inl ⟨hp, hpx, ((inWindow_iff_cone hn).mpr ⟨?_, ?_⟩).2⟩
      · rw [coneL_sub_swap]; linarith
      · rw [coneL_sub_swap]; linarith
    · exact Or.inr ⟨hp, h1, h2⟩
  · rintro (⟨hp, hpx, hw⟩ | ⟨hp, _, h2⟩)
    · have := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hpx, hw⟩).2
      rw [coneL_sub_swap] at this
      exact ⟨hp, by linarith⟩
    · exact ⟨hp, h2⟩

/-- At a site with no tie in `coneL a`, the closed rank is one more than the strict rank. -/
lemma rank_eq_one_add_lowCount {a : ℝ} {S : Finset ℂ} {x : ℂ} (hx : x ∈ S)
    (hgen : ∀ p ∈ S, p ≠ x → coneL a (x - p) ≠ 0) :
    (S.filter (fun p => coneL a p ≤ coneL a x)).card = 1 + lowCount a S x := by
  classical
  have hset : S.filter (fun p => coneL a p ≤ coneL a x) =
      insert x (@Finset.filter ℂ (fun q => coneL a q < coneL a x) (Classical.decPred _) S) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hle⟩
      by_cases hpx : p = x
      · exact Or.inl hpx
      · refine Or.inr ⟨hp, lt_of_le_of_ne hle fun heq => hgen p hp hpx ?_⟩
        rw [coneL_sub]; linarith
    · rintro (rfl | ⟨hp, hlt⟩)
      · exact ⟨hx, le_refl _⟩
      · exact ⟨hp, hlt.le⟩
  rw [hset, Finset.card_insert_of_notMem (by simp)]
  unfold lowCount
  omega

/-- **`SC*`, minus side.** At a generic direction every site `x` has closed rank
`1 + |in(x)| + |South(x)|` in `coneL (φ - u)`. -/
theorem rankMinus_eq_one_add_in_add_south {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ}
    (hG : GenericDir n S φ) {x : ℂ} (hx : x ∈ S) :
    (S.filter (fun p => coneL (φ - π / n) p ≤ coneL (φ - π / n) x)).card =
      1 + (inNeighbors n S φ x).card + (SouthCone n S φ x).card := by
  rw [rank_eq_one_add_lowCount hx (fun p hp hpx => (hG p hp x hx hpx).2.1),
    lowCount_minus_eq hn hG hx, add_assoc]

/-- **`SC*`, plus side.** At a generic direction every site `x` has closed rank
`1 + |out(x)| + |South(x)|` in `coneL (φ + u)`. -/
theorem rankPlus_eq_one_add_out_add_south {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ}
    (hG : GenericDir n S φ) {x : ℂ} (hx : x ∈ S) :
    (S.filter (fun p => coneL (φ + π / n) p ≤ coneL (φ + π / n) x)).card =
      1 + (outNeighbors n S φ x).card + (SouthCone n S φ x).card := by
  rw [rank_eq_one_add_lowCount hx (fun p hp hpx => (hG p hp x hx hpx).2.2),
    lowCount_plus_eq hn hG hx, add_assoc]

lemma le_add_min_iff {c s a b : ℕ} : c ≤ s + min a b ↔ c ≤ a + s ∧ c ≤ b + s := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

/-- A site lies in `N2U` exactly when `2U ≤ |South(x)| + min |in(x)| |out(x)|`. -/
theorem mem_N2U_iff_south_add_min_deg {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ}
    (hG : GenericDir n S φ) {x : ℂ} (hx : x ∈ S) :
    x ∈ N2U n S φ ↔ 2 * 2 ^ (n - 3) ≤
      (SouthCone n S φ x).card + min (inNeighbors n S φ x).card (outNeighbors n S φ x).card := by
  rw [mem_N2U, mem_PMinus, mem_PPlus, lowCount_minus_eq hn hG hx, lowCount_plus_eq hn hG hx,
    le_add_min_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨by by_contra h; exact h1 ⟨hx, by omega⟩, by by_contra h; exact h2 ⟨hx, by omega⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hx, fun h => absurd h.2 (by omega), fun h => absurd h.2 (by omega)⟩

/-- `N2U ⊆ RR` exactly when every non-peak satisfies the bad bound
`|South(x)| + min |in(x)| |out(x)| < 2U`. -/
theorem N2U_subset_RR_iff_bad_bound {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ}
    (hG : GenericDir n S φ) :
    N2U n S φ ⊆ RR S n φ ↔ ∀ x ∈ S, x ∉ RR S n φ →
      (SouthCone n S φ x).card + min (inNeighbors n S φ x).card (outNeighbors n S φ x).card <
        2 * 2 ^ (n - 3) := by
  constructor
  · intro hsub x hx hxR
    by_contra h
    exact hxR (hsub ((mem_N2U_iff_south_add_min_deg hn hG hx).mpr (not_lt.mp h)))
  · intro hbad y hy
    have hyS := N2U_subset hy
    by_contra hyR
    have h1 := hbad y hyS hyR
    have h2 := (mem_N2U_iff_south_add_min_deg hn hG hyS).mp hy
    omega

/-- **All-`n` Sendov from the bad bound at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_bad_bound_ge7
    (hP : ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, GenericDir n S φ ∧ ∀ x ∈ S, x ∉ RR S n φ →
        (SouthCone n S φ x).card + min (inNeighbors n S φ x).card (outNeighbors n S φ x).card <
          2 * 2 ^ (n - 3))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_P_ge7 (fun m hm S hS hc => by
    obtain ⟨φ, hG, hbad⟩ := hP m hm S hS hc
    exact ⟨φ, hG, (N2U_subset_RR_iff_bad_bound (by omega) hG).mpr hbad⟩) hn h1 h2

/-- **Cardinal form of the bad-bound bridge at levels `n ≥ 7`.** -/
theorem card_le_five_mul_of_bad_bound_ge7
    (hP : ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, GenericDir n S φ ∧ ∀ x ∈ S, x ∉ RR S n φ →
        (SouthCone n S φ x).card + min (inNeighbors n S φ x).card (outNeighbors n S φ x).card <
          2 * 2 ^ (n - 3))
    {n : ℕ} (hn : 7 ≤ n) (S : Finset ℂ) (hB : StrictAngleBound (π / n) S) :
    S.card ≤ 5 * 2 ^ (n - 3) :=
  card_le_five_mul_of_P_ge7 (fun m hm S hS hc => by
    obtain ⟨φ, hG, hbad⟩ := hP m hm S hS hc
    exact ⟨φ, hG, (N2U_subset_RR_iff_bad_bound (by omega) hG).mpr hbad⟩) hn S hB

/-! ### Lemma R: valley cone and equal-height exclusion -/

lemma exists_lift_near (a : ℝ) (z : ℂ) :
    ∃ t, Cong2Pi t (Complex.arg z) ∧ a - π ≤ t ∧ t < a + π := by
  refine ⟨toIcoMod Real.two_pi_pos (a - π) (Complex.arg z), cong2Pi_toIcoMod _ _, ?_⟩
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (a - π) (Complex.arg z)
  exact ⟨hmem.1, by linarith [hmem.2]⟩

/-- A valley has an in-neighbour with lift in `(φ - u, φ)` and an out-neighbour with lift in
`(φ, φ + u)`. -/
lemma valley_data {n : ℕ} (hn : 1 ≤ n) {S : Finset ℂ} {φ : ℝ} {x : ℂ} (hx : x ∈ RL S n φ) :
    x ∈ S ∧ (∃ a ∈ S, a ≠ x ∧ InWindow n φ (x - a)) ∧ (∃ b ∈ S, b ≠ x ∧ InWindow n φ (b - x)) ∧
      (∀ a ∈ S, a ≠ x → InWindow n φ (x - a) →
        φ - π / n < windowLift φ (x - a) ∧ windowLift φ (x - a) < φ) ∧
      (∀ b ∈ S, b ≠ x → InWindow n φ (b - x) →
        φ < windowLift φ (b - x) ∧ windowLift φ (b - x) < φ + π / n) := by
  obtain ⟨hR, hall⟩ := mem_RL.mp hx
  obtain ⟨hxS, ⟨b, hbS, hbx, hbw⟩, ⟨a, haS, hax, haw⟩⟩ := mem_R.mp hR
  exact ⟨hxS, ⟨a, haS, hax, haw⟩, ⟨b, hbS, hbx, hbw⟩,
    fun a ha hax haw => ⟨(windowLift_mem hn haw).1, (hall a ha hax).1 haw⟩,
    fun b hb hbx hbw => ⟨(hall b hb hbx).2 hbw, (windowLift_mem hn hbw).2⟩⟩

/-- **Lemma R (R0).** No other site sits at the height of a valley. -/
theorem valley_no_equal_height {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {x y : ℂ} (hx : x ∈ RL S n φ) (hy : y ∈ S)
    (hyx : y ≠ x) : coneL φ (y - x) ≠ 0 := by
  obtain ⟨hxS, ⟨a, haS, hax, haw⟩, ⟨b, hbS, hbx, hbw⟩, hin, hout⟩ := valley_data (by omega) hx
  have hi := hin a haS hax haw
  have ho := hout b hbS hbx hbw
  intro h0
  obtain ⟨t, ht, ht1, ht2⟩ := exists_lift_near φ (y - x)
  have hz : y - x ≠ 0 := sub_ne_zero.mpr hyx
  rw [coneL_lift ht] at h0
  have hs : Real.sin (t - φ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (norm_eq_zero.mp h) hz
    · exact h
  rcases eq_or_lt_of_le ht1 with heq | hlt
  · have hxy : Cong2Pi (t + π) (Complex.arg (x - y)) := by
      have := cong2Pi_neg_lift hz ht
      rwa [neg_sub] at this
    have h1 := turn_gap hn hB hy hxS hbS hyx hbx.symm hxy (cong2Pi_windowLift φ (b - x))
    have h2 : |t + π - windowLift φ (b - x)| < π / n :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  · have htφ : t - φ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs
    have h1 := turn_gap hn hB haS hxS hy hax hyx.symm (cong2Pi_windowLift φ (x - a)) ht
    have h2 : |windowLift φ (x - a) - t| < π / n :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith

/-- **Lemma R (R1).** A site `y` below a valley `x` sees `x` at a bearing `β` above every
out-lift by more than `u` and below every in-lift plus `π - u`. -/
theorem valley_lower_cone {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {x y : ℂ} (hx : x ∈ RL S n φ) (hy : y ∈ S)
    (hlow : coneL φ (y - x) < 0) :
    ∃ β, Cong2Pi β (Complex.arg (x - y)) ∧ φ < β ∧ β < φ + π ∧
      (∀ b ∈ S, b ≠ x → InWindow n φ (b - x) → windowLift φ (b - x) + π / n < β) ∧
      (∀ a ∈ S, a ≠ x → InWindow n φ (x - a) → β < windowLift φ (x - a) + π - π / n) := by
  obtain ⟨hxS, -, -, hin, hout⟩ := valley_data (by omega) hx
  have hyx : y ≠ x := by rintro rfl; simp [coneL] at hlow
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
  have hpos : 0 < coneL φ (x - y) := by rw [coneL_sub_swap] at hlow; linarith
  obtain ⟨t, ht, ht1, ht2⟩ := exists_lift_near φ (x - y)
  obtain ⟨htl, htr⟩ := lift_of_coneL_pos ht hpos ht1 ht2.le
  refine ⟨t, ht, htl, htr, fun b hb hbx hbw => ?_, fun a ha hax haw => ?_⟩
  · have ho := hout b hb hbx hbw
    have h1 := turn_gap (by omega) hB hy hxS hb hyx hbx.symm ht (cong2Pi_windowLift φ (b - x))
    rcases lt_abs.mp h1 with h | h <;> linarith
  · have hi := hin a ha hax haw
    have hyx' : Cong2Pi (t - π) (Complex.arg (y - x)) := by
      obtain ⟨m, hm⟩ := cong2Pi_neg_lift hz ht
      rw [neg_sub] at hm
      exact ⟨m - 1, by push_cast; linarith⟩
    have h1 := turn_gap (by omega) hB ha hxS hy hax hyx.symm (cong2Pi_windowLift φ (x - a)) hyx'
    rcases lt_abs.mp h1 with h | h <;> linarith

/-- **Lemma R (R1), cone form.** For every in-neighbour `a` and out-neighbour `b` of a valley `x`,
a lower site `y` has `x - y` strictly inside the two narrow half-planes. -/
theorem valley_lower_narrow {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {x y a b : ℂ} (hx : x ∈ RL S n φ) (hy : y ∈ S)
    (hlow : coneL φ (y - x) < 0) (ha : a ∈ S) (hax : a ≠ x) (haw : InWindow n φ (x - a))
    (hb : b ∈ S) (hbx : b ≠ x) (hbw : InWindow n φ (b - x)) :
    0 < coneL (windowLift φ (b - x) + π / n) (x - y) ∧
      0 < coneL (windowLift φ (x - a) - π / n) (x - y) := by
  obtain ⟨-, -, -, hin, hout⟩ := valley_data (by omega) hx
  have hi := hin a ha hax haw
  have ho := hout b hb hbx hbw
  obtain ⟨β, hβ, h1, h2, hbβ, haβ⟩ := valley_lower_cone hn hB hx hy hlow
  have hb' := hbβ b hb hbx hbw
  have ha' := haβ a ha hax haw
  have hz : x - y ≠ 0 := by
    intro h; rw [show y - x = -(x - y) by ring, h] at hlow; simp [coneL] at hlow
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  exact ⟨coneL_pos_of_lift hz hβ hb' (by linarith),
    coneL_pos_of_lift hz hβ (by linarith) (by linarith)⟩

/-- **Lemma R, south form.** Every site below a valley lies in its open south cone. -/
theorem valley_lower_in_south {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {x y : ℂ} (hx : x ∈ RL S n φ) (hy : y ∈ S)
    (hlow : coneL φ (y - x) < 0) : y ∈ SouthCone n S φ x := by
  obtain ⟨-, ⟨a, ha, hax, haw⟩, ⟨b, hb, hbx, hbw⟩, hin, hout⟩ := valley_data (by omega) hx
  have hi := hin a ha hax haw
  have ho := hout b hb hbx hbw
  obtain ⟨β, hβ, h1, h2, hbβ, haβ⟩ := valley_lower_cone hn hB hx hy hlow
  have hb' := hbβ b hb hbx hbw
  have ha' := haβ a ha hax haw
  have hz : x - y ≠ 0 := by
    intro h; rw [show y - x = -(x - y) by ring, h] at hlow; simp [coneL] at hlow
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  simp only [SouthCone, Finset.mem_filter]
  exact ⟨hy, coneL_pos_of_lift hz hβ (by linarith) (by linarith),
    coneL_pos_of_lift hz hβ (by linarith) (by linarith)⟩

/-- Every site of the open south cone is lower in `coneL φ`. Validity is not needed. -/
lemma lower_of_mem_southCone {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} {x y : ℂ}
    (hy : y ∈ SouthCone n S φ x) : coneL φ (y - x) < 0 := by
  simp only [SouthCone, Finset.mem_filter] at hy
  obtain ⟨-, h1, h2⟩ := hy
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu2 : 2 * (π / (n : ℝ)) < π := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hz : x - y ≠ 0 := by intro h; rw [h] at h1; simp [coneL] at h1
  obtain ⟨t, ht, ht1, ht2⟩ := exists_lift_near (φ - π / n) (x - y)
  obtain ⟨hl1, hr1⟩ := lift_of_coneL_pos ht h1 ht1 ht2.le
  obtain ⟨hl2, -⟩ := lift_of_coneL_pos ht h2 (by linarith) (by linarith)
  have := coneL_pos_of_lift (a := φ) hz ht (by linarith) (by linarith)
  rw [coneL_sub_swap]; linarith

/-- **Lemma R, exact lower set.** At a valley the sites strictly below `x` in `coneL φ` are
exactly the open south cone of `x`. -/
theorem valley_low_eq_south {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {x : ℂ} (hx : x ∈ RL S n φ) :
    S.filter (fun y => coneL φ (y - x) < 0) = SouthCone n S φ x := by
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, hlow⟩
    exact valley_lower_in_south hn hB hx hy hlow
  · intro hy
    exact ⟨by simp only [SouthCone, Finset.mem_filter] at hy; exact hy.1,
      lower_of_mem_southCone hn hy⟩

end PlanarWindow

/-! ### Full-grid fractional charge identity -/

namespace FullGridCharge

/-- Per-site charge: `∑ 2 ^ f v + P = 2|S| + S_2`. -/
theorem sum_pow_add_pins_eq {α : Type*} (S : Finset α) (f : α → ℕ) :
    ∑ v ∈ S, 2 ^ f v + (S.filter (fun v => f v = 0)).card =
      2 * S.card + ∑ v ∈ S.filter (fun v => 2 ≤ f v), (2 ^ f v - 2) := by
  rw [Finset.card_filter, Finset.sum_filter, Finset.card_eq_sum_ones, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  generalize f v = k
  rcases k with _ | _ | k
  · simp
  · simp
  · have h4 : 2 ^ 2 ≤ 2 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [show k + 1 + 1 ≠ 0 by omega, show 2 ≤ k + 1 + 1 by omega, if_false, if_true]
    generalize 2 ^ (k + 1 + 1) = m at h4 ⊢
    norm_num at h4
    omega

/-- **Full-grid charge identity.** Pairwise disjoint subcubes `Q_v ⊆ (Fin n → Bool)` with
`|Q_v| = 2 ^ f v` satisfy `2|S| + H + S_2 = 2 ^ n + P`, where `P` counts pins (`f v = 0`),
`H = 2 ^ n - ∑ 2 ^ f v` counts holes and `S_2 = ∑_{f v ≥ 2} (2 ^ f v - 2)`. -/
theorem two_mul_card_add_hole_add_S2_eq {α : Type*} {n : ℕ} (S : Finset α) (f : α → ℕ)
    (Q : α → Finset (Fin n → Bool)) (hQ : ∀ v ∈ S, (Q v).card = 2 ^ f v)
    (hdisj : (S : Set α).PairwiseDisjoint Q) :
    2 * S.card + (2 ^ n - ∑ v ∈ S, 2 ^ f v) +
        ∑ v ∈ S.filter (fun v => 2 ≤ f v), (2 ^ f v - 2) =
      2 ^ n + (S.filter (fun v => f v = 0)).card := by
  classical
  have hle : ∑ v ∈ S, 2 ^ f v ≤ 2 ^ n := by
    calc ∑ v ∈ S, 2 ^ f v = ∑ v ∈ S, (Q v).card := (Finset.sum_congr rfl hQ).symm
      _ = (S.biUnion Q).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
      _ = 2 ^ n := by simp
  have := sum_pow_add_pins_eq S f
  omega

/-- The charge identity at `n ≥ 3` in the form `2|S| + H + S_2 = 8U + P`. -/
theorem two_mul_card_add_hole_add_S2_eq_eight {α : Type*} {n : ℕ} (hn : 3 ≤ n) (S : Finset α)
    (f : α → ℕ) (Q : α → Finset (Fin n → Bool)) (hQ : ∀ v ∈ S, (Q v).card = 2 ^ f v)
    (hdisj : (S : Set α).PairwiseDisjoint Q) :
    2 * S.card + (2 ^ n - ∑ v ∈ S, 2 ^ f v) +
        ∑ v ∈ S.filter (fun v => 2 ≤ f v), (2 ^ f v - 2) =
      8 * 2 ^ (n - 3) + (S.filter (fun v => f v = 0)).card := by
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    conv_lhs => rw [show n = n - 3 + 3 by omega]
    rw [pow_add]; ring
  rw [← h8]
  exact two_mul_card_add_hole_add_S2_eq S f Q hQ hdisj

/-- Words compatible with a partial bit assignment `σ`: every forced bit agrees. -/
def compat {n : ℕ} (σ : Fin n → Option Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun w => ∀ k b, σ k = some b → w k = b)

/-- Free coordinates of a partial bit assignment. -/
def freeCount {n : ℕ} (σ : Fin n → Option Bool) : ℕ :=
  (Finset.univ.filter (fun k => σ k = none)).card

/-- Two assignments with opposite forced bits at one coordinate have disjoint subcubes. -/
lemma compat_disjoint {n : ℕ} {σ τ : Fin n → Option Bool} {k : Fin n} {b : Bool}
    (h1 : σ k = some b) (h2 : τ k = some (!b)) : Disjoint (compat σ) (compat τ) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
  have e1 := hw k b h1
  have e2 := hw' k (!b) h2
  cases b <;> simp_all

/-- The subcube of a partial assignment has `2 ^ freeCount σ` words. -/
lemma card_compat {n : ℕ} (σ : Fin n → Option Bool) :
    (compat σ).card = 2 ^ freeCount σ := by
  classical
  have hset : compat σ =
      Fintype.piFinset (fun k => (σ k).elim (Finset.univ : Finset Bool) (fun b => {b})) := by
    ext w
    simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    cases σ k with
    | none => simp
    | some c => simp [eq_comm]
  rw [hset, Fintype.card_piFinset, freeCount, Finset.card_eq_sum_ones, ← Finset.prod_pow_eq_pow_sum,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases σ k with
  | none => simp
  | some c => simp

/-- **Charge identity for forced-bit subcubes.** If any two distinct sites have opposite forced
bits at some coordinate, then `2|S| + H + S_2 = 2 ^ n + P` with `f v` the free count. -/
theorem charge_of_forced_bits {α : Type*} {n : ℕ} (S : Finset α) (σ : α → Fin n → Option Bool)
    (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∃ k b, σ v k = some b ∧ σ w k = some (!b)) :
    2 * S.card + (2 ^ n - ∑ v ∈ S, 2 ^ freeCount (σ v)) +
        ∑ v ∈ S.filter (fun v => 2 ≤ freeCount (σ v)), (2 ^ freeCount (σ v) - 2) =
      2 ^ n + (S.filter (fun v => freeCount (σ v) = 0)).card := by
  refine two_mul_card_add_hole_add_S2_eq S (fun v => freeCount (σ v)) (fun v => compat (σ v))
    (fun v _ => card_compat _) ?_
  intro v hv w hw hvw
  obtain ⟨k, b, h1, h2⟩ := hsep v hv w hw hvw
  exact compat_disjoint h1 h2

end FullGridCharge

/-! ### Planar bins: the charge identity for a valid set -/

namespace PlanarWindow

open Crossing

/-- The chord `v → w` lies in oriented bin `k`: some lift of its bearing lies in
`[k u, (k + 1) u)` (orientation `true`) or in that interval shifted by `π` (orientation `false`). -/
def BinChord (n : ℕ) (v w : ℂ) (k : ℕ) (b : Bool) : Prop :=
  ∃ t, Cong2Pi t (Complex.arg (w - v)) ∧
    (k : ℝ) * (π / n) + (if b then 0 else π) ≤ t ∧ t < ((k : ℝ) + 1) * (π / n) + (if b then 0 else π)

/-- Reversing a chord keeps its bin and flips its orientation. -/
lemma binChord_symm {n : ℕ} {v w : ℂ} {k : ℕ} {b : Bool} (hvw : v ≠ w) (h : BinChord n v w k b) :
    BinChord n w v k (!b) := by
  obtain ⟨t, ht, h1, h2⟩ := h
  have hz : w - v ≠ 0 := sub_ne_zero.mpr hvw.symm
  obtain ⟨m, hm⟩ := cong2Pi_neg_lift hz ht
  rw [neg_sub] at hm
  cases b
  · refine ⟨t - π, ⟨m - 1, by push_cast; linarith⟩, ?_, ?_⟩ <;> simp at h1 h2 ⊢ <;> linarith
  · refine ⟨t + π, ⟨m, by linarith⟩, ?_, ?_⟩ <;> simp at h1 h2 ⊢ <;> linarith

/-- **Bin consistency (validity).** Two chords out of one site never sit in the same bin with
opposite orientations. -/
lemma binChord_consistent {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {v w₁ w₂ : ℂ} (hv : v ∈ S) (h₁ : w₁ ∈ S) (h₂ : w₂ ∈ S) (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) {k : ℕ}
    (hc₁ : BinChord n v w₁ k true) (hc₂ : BinChord n v w₂ k false) : False := by
  obtain ⟨t₁, ht₁, a₁, b₁⟩ := hc₁
  obtain ⟨t₂, ht₂, a₂, b₂⟩ := hc₂
  simp only [if_true, add_zero, Bool.false_eq_true, if_false] at a₁ b₁ a₂ b₂
  have hz : w₂ - v ≠ 0 := sub_ne_zero.mpr hw₂
  obtain ⟨m, hm⟩ := cong2Pi_neg_lift hz ht₂
  rw [neg_sub] at hm
  have hα : Cong2Pi (t₂ - π) (Complex.arg (v - w₂)) := ⟨m - 1, by push_cast; linarith⟩
  have h := turn_gap hn hB h₂ hv h₁ hw₂ hw₁.symm hα ht₁
  have : |t₂ - π - t₁| < π / n := abs_sub_lt_iff.mpr ⟨by nlinarith, by nlinarith⟩
  linarith

/-- Every chord lies in some bin `k < n` with some orientation. -/
lemma exists_binChord {n : ℕ} (hn : 1 ≤ n) (v w : ℂ) : ∃ k < n, ∃ b, BinChord n v w k b := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hπu : π / (π / (n : ℝ)) = n := by field_simp
  set t := toIcoMod Real.two_pi_pos 0 (Complex.arg (w - v)) with ht_def
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (w - v))
  rw [← ht_def] at hmem
  have ht : Cong2Pi t (Complex.arg (w - v)) := cong2Pi_toIcoMod _ _
  by_cases hlt : t < π
  · have h0 : 0 ≤ t / (π / n) := div_nonneg hmem.1 hu.le
    refine ⟨⌊t / (π / n)⌋₊, (Nat.floor_lt h0).mpr ?_, true, t, ht, ?_, ?_⟩
    · exact (div_lt_div_of_pos_right hlt hu).trans_eq hπu
    · simp only [if_true, add_zero]; exact (le_div_iff₀ hu).mp (Nat.floor_le h0)
    · simp only [if_true, add_zero]; exact (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
  · have h0 : 0 ≤ (t - π) / (π / n) := div_nonneg (by linarith) hu.le
    refine ⟨⌊(t - π) / (π / n)⌋₊, (Nat.floor_lt h0).mpr ?_, false, t, ht, ?_, ?_⟩
    · exact (div_lt_div_of_pos_right (show t - π < π by linarith [hmem.2]) hu).trans_eq hπu
    · simp only [Bool.false_eq_true, if_false]
      have := (le_div_iff₀ hu).mp (Nat.floor_le h0); linarith
    · simp only [Bool.false_eq_true, if_false]
      have := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((t - π) / (π / n))); linarith

open Classical in
/-- Forced bits of a site: bin `k` is forced to the orientation of any chord of `v` in it. -/
noncomputable def binBits (n : ℕ) (S : Finset ℂ) (v : ℂ) (k : Fin n) : Option Bool :=
  if ∃ w ∈ S, w ≠ v ∧ BinChord n v w k true then some true
  else if ∃ w ∈ S, w ≠ v ∧ BinChord n v w k false then some false else none

lemma binBits_eq {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {v w : ℂ} (hv : v ∈ S) (hw : w ∈ S) (hwv : w ≠ v) {k : Fin n} {b : Bool}
    (h : BinChord n v w k b) : binBits n S v k = some b := by
  unfold binBits
  cases b
  · rw [if_neg, if_pos ⟨w, hw, hwv, h⟩]
    rintro ⟨w', hw', hw'v, h'⟩
    exact binChord_consistent hn hB hv hw' hw hw'v hwv h' h
  · rw [if_pos ⟨w, hw, hwv, h⟩]

/-- **Planar full-grid charge identity.** For a valid set with `n ≥ 2`, the forced-bit subcubes of
distinct sites are disjoint, so `2|S| + H + S_2 = 2 ^ n + P` with `f v` the free bin count. -/
theorem planar_charge_identity {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) :
    2 * S.card + (2 ^ n - ∑ v ∈ S, 2 ^ FullGridCharge.freeCount (binBits n S v)) +
        ∑ v ∈ S.filter (fun v => 2 ≤ FullGridCharge.freeCount (binBits n S v)),
          (2 ^ FullGridCharge.freeCount (binBits n S v) - 2) =
      2 ^ n + (S.filter (fun v => FullGridCharge.freeCount (binBits n S v) = 0)).card := by
  refine FullGridCharge.charge_of_forced_bits S (fun v => binBits n S v) ?_
  intro v hv w hw hvw
  obtain ⟨k, hk, b, h⟩ := exists_binChord (n := n) (by omega : 1 ≤ n) v w
  refine ⟨⟨k, hk⟩, b, binBits_eq hn hB hv hw (Ne.symm hvw) h, ?_⟩
  exact binBits_eq hn hB hw hv hvw (binChord_symm hvw h)

end PlanarWindow

end Erdos504
