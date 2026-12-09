import Erdos504.SiteWeightSharp
import Erdos504.PlanarStar

/-!
# Five-site cap for the site weight (axis A2)

Write `U = 2 ^ (n - 3)`.

* `sendov_all_n_of_siteWeight_ge7`: Sendov's determination at every `n ≥ 3` from the site weight
  cap `W(S) ≤ 5U` at the levels `n ≥ 7`;
* `siteSlotCount_le_erase`, `siteWeight_le_of_subset`: erasing sites never lowers a surviving
  slot count, so the inherited weight of a subset is at most its own weight;
* `PolarInternal Q p y`: some site of `Q` precedes `y` and some site follows `y`
  counterclockwise as seen from `p`. At a sharp site all rays lie in an angle below `π / n`, so
  this is the bearing order around the sharp anchor;
* `PolarInternalHighProp n`: the statement `A2_POLAR_INTERNAL_HIGH` at level `n`: a sharp site
  and an internal polar site with slot count at least `n - 3` force `W(Q) ≤ 5U`;
* `exists_polarInternal_of_three`: among three sites other than a sharp site, one is internal;
* `siteWeight_card_five_of_polar`: for `n ≥ 4`, a valid five-point set has `W(Q) ≤ 5U`, given
  `PolarInternalHighProp n`;
* `no_sharp_plus_three_high_card_five`: under the same hypothesis, a sharp site of a valid
  five-point set leaves at most two other sites with slot count at least `n - 3`.

Six sites without a sharp site (Opus-2c Lemmas 1 and 2, Sol-2c §3):

* `pencilSlotCount_le_sub_four`: a pencil with three pairwise far lines has slot count at most
  `n - 4`;
* `siteSlotCount_le_sub_four_of_mem_triangle` (Lemma 1(a)): a site strictly inside a triangle of
  three other sites has slot count at most `n - 4`, so every site with slot count at least
  `n - 3` is a hull vertex;
* `not_isSharp_erase_of_five_high` (Lemma 2): given `PolarInternalHighProp n`, if five sites of a
  valid six-point set have slot count at least `n - 3`, no one-point deletion has a sharp site;
* `SixFiveHighExclusion n`: the remaining angle-sum step of Sol-2c §3 as a statement: a valid
  six-point set without sharp sites, before or after any one-point deletion, has at most four
  sites with slot count `n - 3`;
* `siteWeight_card_six_zero_sharp_of_exclusion`: for `n ≥ 4`, a valid six-point set without
  sharp sites has `W(Q) ≤ 5U`, given `PolarInternalHighProp n` and `SixFiveHighExclusion n`.
-/

open scoped Real

namespace Erdos504

namespace SiteWeight

/-- **All-`n` Sendov from the site weight cap at levels `n ≥ 7`.** Levels `3` to `6` are the
banked `sendov_n3` to `sendov_n6`. -/
theorem sendov_all_n_of_siteWeight_ge7
    (hW : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      siteWeight n S ≤ 5 * 2 ^ (n - 3))
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  PlanarWindow.sendov_all_n_of_ge7
    (fun m _ hm h1 h2 => sendov_of_siteWeight (by omega) h1 h2 (hW m hm)) hn h1 h2

/-- **Deletion monotonicity.** Erasing one site never lowers a surviving slot count. -/
theorem siteSlotCount_le_erase {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ} (h3 : 3 ≤ Q.card)
    (w v : ℂ) : siteSlotCount n Q v ≤ siteSlotCount n (Q.erase w) v :=
  siteSlotCount_le_of_subset hn (Finset.erase_subset w Q)
    (by have := Finset.pred_card_le_card_erase (s := Q) (a := w); omega) v

/-- **Inherited weight.** The weights that the sites of `Q' ⊆ Q` carry in `Q` sum to at most
`W(Q')`. -/
theorem siteWeight_le_of_subset {n : ℕ} (hn : 3 ≤ n) {Q' Q : Finset ℂ} (hsub : Q' ⊆ Q)
    (h2 : 2 ≤ Q'.card) : ∑ v ∈ Q', 2 ^ siteSlotCount n Q v ≤ siteWeight n Q' :=
  Finset.sum_le_sum fun v _ =>
    Nat.pow_le_pow_right (by norm_num) (siteSlotCount_le_of_subset hn hsub h2 v)

/-- A site that is not sharp has slot count at most `n - 3`. -/
theorem siteSlotCount_le_sub_three_of_not_isSharp {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ} {v : ℂ}
    (hv : v ∈ Q) (h : ¬ isSharp n Q v) : siteSlotCount n Q v ≤ n - 3 := by
  have h1 := siteSlotCount_le_sub_two hn Q v
  have h2 : siteSlotCount n Q v ≠ n - 2 := fun e => h ⟨hv, e⟩
  omega

/-- `y` is internal in the polar order around `p`: the ray to `y` is strictly counterclockwise
(within a half-turn) from the ray to some site `x`, and the ray to some site `z` is strictly
counterclockwise from it. Both strict signs force `x`, `y`, `z` to differ from `p`. -/
def PolarInternal (Q : Finset ℂ) (p y : ℂ) : Prop :=
  ∃ x ∈ Q, ∃ z ∈ Q, 0 < ((y - p) / (x - p)).im ∧ 0 < ((z - p) / (y - p)).im

/-- **Statement `A2_POLAR_INTERNAL_HIGH` at level `n`.** A sharp site and an internal polar site
with slot count at least `n - 3` force `W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
def PolarInternalHighProp (n : ℕ) : Prop :=
  ∀ Q : Finset ℂ, Crossing.StrictAngleBound (π / n) Q → ∀ p y : ℂ, isSharp n Q p → y ∈ Q →
    PolarInternal Q p y → n - 3 ≤ siteSlotCount n Q y → siteWeight n Q ≤ 5 * 2 ^ (n - 3)

/-- No three sites of a valid set are collinear. -/
private lemma im_div_ne_zero {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p x y : ℂ} (hp : p ∈ Q) (hx : x ∈ Q)
    (hy : y ∈ Q) (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y) :
    ((y - p) / (x - p)).im ≠ 0 := by
  intro him
  have hpi := Real.pi_pos
  have hu : 0 < π / n := div_pos hpi (by exact_mod_cast (show 0 < n by omega))
  have hxp' : x - p ≠ 0 := sub_ne_zero.mpr hxp
  set r := ((y - p) / (x - p)).re with hr_def
  have hw : (y - p) / (x - p) = (r : ℂ) := Complex.ext (by simp [hr_def]) (by simp [him])
  have hyx : y - p = r * (x - p) := by rw [← hw]; field_simp
  have hr0 : r ≠ 0 := by
    rintro hr
    rw [hr, Complex.ofReal_zero, zero_mul, sub_eq_zero] at hyx
    exact hyp hyx
  have hr1 : r ≠ 1 := by
    rintro hr
    rw [hr, Complex.ofReal_one, one_mul, sub_left_inj] at hyx
    exact hxy hyx.symm
  have hang : ∀ a b c : ℂ, a ≠ b → c ≠ b → ∀ s : ℝ, s < 0 → (a - b) / (c - b) = (s : ℂ) →
      EuclideanGeometry.angle a b c = π := by
    intro a b c hab hcb s hs e
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      Complex.angle_eq_abs_arg (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcb), e,
      Complex.arg_ofReal_of_neg hs, abs_of_pos hpi]
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · -- `p` lies between `x` and `y`
    have := hB y hy p hp x hx hyp hxp hxy.symm
    rw [hang y p x hyp hxp r hneg hw] at this
    linarith
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · -- `y` lies between `p` and `x`
    have e : (p - y) / (x - y) = ((-(r / (1 - r)) : ℝ) : ℂ) := by
      have h1 : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hlt.ne)
      have hx' : x - y = (1 - r) * (x - p) := by linear_combination -hyx
      have hp' : p - y = -r * (x - p) := by linear_combination -hyx
      rw [hx', hp']; push_cast; field_simp
    have hs : -(r / (1 - r)) < 0 := neg_neg_of_pos (div_pos hpos (by linarith))
    have := hB p hp y hy x hx hyp.symm hxy (Ne.symm hxp)
    rw [hang p y x hyp.symm hxy _ hs e] at this
    linarith
  · -- `x` lies between `p` and `y`
    have e : (p - x) / (y - x) = ((-(1 / (r - 1)) : ℝ) : ℂ) := by
      have h1 : ((r : ℂ) - 1) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hgt.ne'
      have hy' : y - x = (r - 1) * (x - p) := by linear_combination hyx
      have hp' : p - x = -(x - p) := by ring
      rw [hy', hp']; push_cast; field_simp
    have hs : -(1 / (r - 1)) < 0 := neg_neg_of_pos (div_pos one_pos (by linarith))
    have := hB p hp x hx y hy hxp.symm (Ne.symm hxy) (Ne.symm hyp)
    rw [hang p x y hxp.symm (Ne.symm hxy) _ hs e] at this
    linarith

/-- At a sharp site, the quotient of two rays has argument below `π / n` in absolute value. -/
private lemma abs_arg_div_lt {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p x y : ℂ} (hp : isSharp n Q p) (hx : x ∈ Q)
    (hy : y ∈ Q) (hxp : x ≠ p) (hyp : y ≠ p) :
    |Complex.arg ((y - p) / (x - p))| < π / n := by
  by_cases hxy : x = y
  · rw [hxy, div_self (sub_ne_zero.mpr hyp), Complex.arg_one, abs_zero]
    exact div_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))
  · have h := angle_lt_of_isSharp hn hB hp hx hy hxp hyp hxy
    rwa [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      Complex.angle_eq_abs_arg (sub_ne_zero.mpr hyp) (sub_ne_zero.mpr hxp)] at h

/-- A quotient with argument in `(0, π)` has positive imaginary part. -/
private lemma im_pos_of_arg {w : ℂ} (h0 : 0 < Complex.arg w) (h1 : Complex.arg w < π) :
    0 < w.im := by
  have hw : w ≠ 0 := by
    rintro rfl
    rw [Complex.arg_zero] at h0
    exact lt_irrefl _ h0
  rw [← Complex.norm_mul_sin_arg]
  exact mul_pos (norm_pos_iff.mpr hw) (Real.sin_pos_of_pos_of_lt_pi h0 h1)

/-- **Pigeonhole on the polar order.** Among three sites other than a sharp site `p` of a valid
set, one is internal in the polar order around `p`. -/
theorem exists_polarInternal_of_three {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p a b c : ℂ} (hp : isSharp n Q p)
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hap : a ≠ p) (hbp : b ≠ p) (hcp : c ≠ p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    PolarInternal Q p a ∨ PolarInternal Q p b ∨ PolarInternal Q p c := by
  have hn3 : 3 ≤ n := by omega
  have hpi := Real.pi_pos
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hu2 : 2 * (π / n) < π := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  set β : ℂ → ℝ := fun x => Complex.arg ((x - p) / (a - p)) with hβ
  have hbound : ∀ x ∈ Q, x ≠ p → |β x| < π / n := fun x hx hxp =>
    abs_arg_div_lt hn hB hp ha hx hap hxp
  -- the argument of a ray quotient is the difference of the bearings
  have hdiff : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ p → y ≠ p →
      Complex.arg ((y - p) / (x - p)) = β y - β x := by
    intro x hx y hy hxp hyp
    have hx0 : (x - p) / (a - p) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hap)
    have hq0 : (y - p) / (x - p) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hyp) (sub_ne_zero.mpr hxp)
    have h1 := abs_lt.mp (hbound x hx hxp)
    have h2 := abs_lt.mp (abs_arg_div_lt hn hB hp hx hy hxp hyp)
    have hmul := Complex.arg_mul hx0 hq0 ⟨by linarith, by linarith⟩
    have e : (x - p) / (a - p) * ((y - p) / (x - p)) = (y - p) / (a - p) := by
      field_simp [sub_ne_zero.mpr hxp, sub_ne_zero.mpr hap]
    rw [e] at hmul
    simp only [hβ]
    linarith
  -- an ordered triple of bearings makes the middle site internal
  have hmid : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, x ≠ p → y ≠ p → z ≠ p → β x < β y → β y < β z →
      PolarInternal Q p y := by
    intro x hx y hy z hz hxp hyp hzp h1 h2
    have bx := abs_lt.mp (hbound x hx hxp)
    have by' := abs_lt.mp (hbound y hy hyp)
    have bz := abs_lt.mp (hbound z hz hzp)
    refine ⟨x, hx, z, hz, im_pos_of_arg ?_ ?_, im_pos_of_arg ?_ ?_⟩ <;>
      rw [hdiff _ ‹_› _ ‹_› ‹_› ‹_›] <;> linarith
  have hne : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ p → y ≠ p → x ≠ y → β x ≠ β y := by
    intro x hx y hy hxp hyp hxy h
    apply im_div_ne_zero hn3 hB hp.1 hx hy hxp hyp hxy
    refine (Complex.arg_eq_zero_iff.mp ?_).2
    rw [hdiff x hx y hy hxp hyp, h, sub_self]
  have hab' := hne a ha b hb hap hbp hab
  have hac' := hne a ha c hc hap hcp hac
  have hbc' := hne b hb c hc hbp hcp hbc
  rcases lt_or_gt_of_ne hab' with h1 | h1 <;> rcases lt_or_gt_of_ne hac' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc' with h3 | h3
  · exact Or.inr (Or.inl (hmid a ha b hb c hc hap hbp hcp h1 h3))
  · exact Or.inr (Or.inr (hmid a ha c hc b hb hap hcp hbp h2 h3))
  · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  · exact Or.inl (hmid c hc a ha b hb hcp hap hbp h2 h1)
  · exact Or.inl (hmid b hb a ha c hc hbp hap hcp h1 h2)
  · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  · exact Or.inr (Or.inr (hmid b hb c hc a ha hbp hcp hap h3 h2))
  · exact Or.inr (Or.inl (hmid c hc b hb a ha hcp hbp hap h3 h1))

/-- The sites of `Q` other than `p` with slot count at least `n - 3`. -/
noncomputable def highSites (n : ℕ) (Q : Finset ℂ) (p : ℂ) : Finset ℂ :=
  (Q.erase p).filter fun v => n - 3 ≤ siteSlotCount n Q v

/-- A sharp site with three other sites of slot count at least `n - 3` contributes an internal
high site. -/
private lemma polar_high_of_three {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hP : PolarInternalHighProp n) {p : ℂ}
    (hp : isSharp n Q p) (h3 : 3 ≤ (highSites n Q p).card) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Finset.two_lt_card_iff (s := highSites n Q p)).mp (by omega)
  simp only [highSites, Finset.mem_filter, Finset.mem_erase] at ha hb hc
  rcases exists_polarInternal_of_three hn hB hp ha.1.2 hb.1.2 hc.1.2 ha.1.1 hb.1.1 hc.1.1
    hab hac hbc with h | h | h
  · exact hP Q hB p a hp ha.1.2 h ha.2
  · exact hP Q hB p b hp hb.1.2 h hb.2
  · exact hP Q hB p c hp hc.1.2 h hc.2

/-- `W(Q)` split at a sharp site `p` into `2 ^ (n - 2)`, the high sites and the rest. -/
private lemma siteWeight_split_of_isSharp {n : ℕ} {Q : Finset ℂ} {p : ℂ} (hp : isSharp n Q p) :
    siteWeight n Q = 2 ^ (n - 2) + ∑ v ∈ highSites n Q p, 2 ^ siteSlotCount n Q v +
      ∑ v ∈ (Q.erase p).filter (fun v => ¬ n - 3 ≤ siteSlotCount n Q v),
        2 ^ siteSlotCount n Q v := by
  unfold siteWeight highSites
  rw [← Finset.add_sum_erase Q _ hp.1, hp.2, add_assoc, Finset.sum_filter_add_sum_filter_not]

/-- **Five-site cap, conditional on `A2_POLAR_INTERNAL_HIGH`.** For `n ≥ 4`, a valid set of five
points has site weight at most `5 * 2 ^ (n - 3)`. -/
theorem siteWeight_card_five_of_polar {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ} (hQ : Q.card = 5)
    (hB : Crossing.StrictAngleBound (π / n) Q) (hP : PolarInternalHighProp n) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  have hn3 : 3 ≤ n := by omega
  have hU : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
  have hU2 : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]; ring
  by_cases h2 : ∃ p q : ℂ, isSharp n Q p ∧ isSharp n Q q ∧ p ≠ q
  · obtain ⟨p, q, hp, hq, hpq⟩ := h2
    exact two_sharp_cap hn Q hB hp hq hpq
  push Not at h2
  by_cases h1 : ∃ p : ℂ, isSharp n Q p
  · obtain ⟨p, hp⟩ := h1
    by_cases h3 : 3 ≤ (highSites n Q p).card
    · exact polar_high_of_three hn hB hP hp h3
    · rw [siteWeight_split_of_isSharp hp]
      set H := highSites n Q p with hH
      set R := (Q.erase p).filter (fun v => ¬ n - 3 ≤ siteSlotCount n Q v) with hR
      have hcard : H.card + R.card = 4 := by
        rw [hH, highSites, hR, Finset.card_filter_add_card_filter_not,
          Finset.card_erase_of_mem hp.1, hQ]
      have hsH : ∑ v ∈ H, 2 ^ siteSlotCount n Q v ≤ H.card * 2 ^ (n - 3) := by
        have h := Finset.sum_le_card_nsmul H (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 3))
          (fun v hv => by
            simp only [hH, highSites, Finset.mem_filter, Finset.mem_erase] at hv
            have hns : ¬ isSharp n Q v := fun hv' => hv.1.1 (h2 v p hv' hp)
            exact Nat.pow_le_pow_right (by norm_num)
              (siteSlotCount_le_sub_three_of_not_isSharp hn3 hv.1.2 hns))
        rwa [smul_eq_mul] at h
      have hsR : ∑ v ∈ R, 2 ^ siteSlotCount n Q v ≤ R.card * 2 ^ (n - 4) := by
        have h := Finset.sum_le_card_nsmul R (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 4))
          (fun v hv => by
            simp only [hR, Finset.mem_filter] at hv
            exact Nat.pow_le_pow_right (by norm_num) (by omega))
        rwa [smul_eq_mul] at h
      have hHle : H.card ≤ 2 := by omega
      rw [hU, hU2]
      rw [hU] at hsH
      interval_cases hc : H.card <;>
        · have hr : R.card = 4 - H.card := by omega
          rw [hc] at hr
          rw [hr] at hsR
          omega
  · push Not at h1
    have h := Finset.sum_le_card_nsmul Q (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 3))
      (fun v hv => Nat.pow_le_pow_right (by norm_num)
        (siteSlotCount_le_sub_three_of_not_isSharp hn3 hv (h1 v)))
    rw [smul_eq_mul, hQ] at h
    exact h

/-- **No sharp site plus three highs on five points.** For `n ≥ 4`, given
`A2_POLAR_INTERNAL_HIGH`, a sharp site of a valid five-point set leaves at most two other sites
with slot count at least `n - 3`. -/
theorem no_sharp_plus_three_high_card_five {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ} (hQ : Q.card = 5)
    (hB : Crossing.StrictAngleBound (π / n) Q) (hP : PolarInternalHighProp n) {p : ℂ}
    (hp : isSharp n Q p) : (highSites n Q p).card ≤ 2 := by
  by_contra hlt
  have hW := polar_high_of_three hn hB hP hp (by omega)
  rw [siteWeight_split_of_isSharp hp] at hW
  set H := highSites n Q p with hH
  set R := (Q.erase p).filter (fun v => ¬ n - 3 ≤ siteSlotCount n Q v) with hR
  have hcard : H.card + R.card = 4 := by
    rw [hH, highSites, hR, Finset.card_filter_add_card_filter_not,
      Finset.card_erase_of_mem hp.1, hQ]
  have hsH : H.card * 2 ^ (n - 3) ≤ ∑ v ∈ H, 2 ^ siteSlotCount n Q v := by
    have h := Finset.card_nsmul_le_sum H (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 3))
      (fun v hv => by
        simp only [hH, highSites, Finset.mem_filter] at hv
        exact Nat.pow_le_pow_right (by norm_num) hv.2)
    rwa [smul_eq_mul] at h
  have hsR : R.card ≤ ∑ v ∈ R, 2 ^ siteSlotCount n Q v := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v _ => Nat.one_le_two_pow
  have hU2 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  have hpos : 0 < 2 ^ (n - 3) := pow_pos (by norm_num) _
  have hHle : H.card ≤ 4 := by omega
  interval_cases hc : H.card <;> omega

/-! ### Six sites without a sharp site -/

/-- Projective farness is symmetric. -/
private lemma far_symm {u : ℝ} {t s : ℂ} (hu : 0 < u) (h : projectiveFar u t s) :
    projectiveFar u s t := by
  have hne : Complex.arg (t / s) ≠ π := by
    intro e
    have h2 := h.2
    rw [e, abs_of_pos Real.pi_pos] at h2
    linarith
  unfold projectiveFar at h ⊢
  rw [← inv_div, Complex.arg_inv, if_neg hne, abs_neg]
  exact h

/-- **Three far lines.** A pencil with three pairwise far lines has slot count at most
`n - 4`. -/
theorem pencilSlotCount_le_sub_four {n : ℕ} (hn : 3 ≤ n) {D : Finset ℂ} {d₁ d₂ d₃ : ℂ}
    (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D) (h₃ : d₃ ∈ D) (h₂₁ : projectiveFar (π / n) d₂ d₁)
    (h₃₁ : projectiveFar (π / n) d₃ d₁) (h₃₂ : projectiveFar (π / n) d₃ d₂) :
    pencilSlotCount n D ≤ n - 4 := by
  have hu : (0 : ℝ) < π / n := div_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))
  have hnz : ∀ {t s : ℂ}, projectiveFar (π / n) t s → t ≠ 0 := by
    intro t s h ht
    have h1 := h.1
    rw [ht, zero_div, Complex.arg_zero, abs_zero] at h1
    linarith
  have hself : ∀ {t : ℂ}, ¬ projectiveFar (π / n) t t := by
    intro t h
    have h1 := h.1
    by_cases ht : t = 0
    · rw [ht, div_zero, Complex.arg_zero, abs_zero] at h1; linarith
    · rw [div_self ht, Complex.arg_one, abs_zero] at h1; linarith
  apply pencilSlotCount_le_of
  intro F hF
  have h2F : d₂ ∉ F := fun h => hself (hF.2.2 d₂ h d₂ h₂)
  have h3F : d₃ ∉ insert d₂ F := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · rw [h] at h₃₂; exact hself h₃₂
    · exact hself (hF.2.2 d₃ h d₃ h₃)
  have hslots : pencilSlots (π / n) {d₁} (insert d₃ (insert d₂ F)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hnz h₃₁
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hnz h₂₁
      · exact hF.1 t ht
    · intro t ht s hs hts
      simp only [Finset.mem_insert] at ht hs
      rcases ht with rfl | rfl | ht <;> rcases hs with rfl | rfl | hs <;>
        first
        | exact absurd rfl hts
        | exact h₃₂
        | exact far_symm hu h₃₂
        | exact far_symm hu (hF.2.2 _ hs _ h₃)
        | exact far_symm hu (hF.2.2 _ hs _ h₂)
        | exact hF.2.2 _ ht _ h₃
        | exact hF.2.2 _ ht _ h₂
        | exact hF.2.1 _ ht _ hs hts
    · intro t ht e he
      rw [Finset.mem_singleton.mp he]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h₃₁
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h₂₁
      · exact hF.2.2 t ht _ h₁
  have hle := (card_le_pencilSlotCount hn hslots).trans
    (pencilSlotCount_le_sub_two hn (Finset.mem_singleton_self d₁))
  rw [Finset.card_insert_of_notMem h3F, Finset.card_insert_of_notMem h2F] at hle
  omega

/-- Conjugation preserves the absolute argument. -/
private lemma abs_arg_conj (z : ℂ) : |Complex.arg ((starRingEnd ℂ) z)| = |Complex.arg z| := by
  rw [Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

/-- Angle sum at an interior point, counterclockwise case. -/
private lemma abs_arg_sum_of_im_pos {X Y Z : ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hX : X ≠ 0) (hrel : (a : ℂ) * X + b * Y + c * Z = 0)
    (him : 0 < (Y / X).im) :
    |Complex.arg (Y / X)| + |Complex.arg (Z / Y)| + |Complex.arg (X / Z)| = 2 * π := by
  have hpi := Real.pi_pos
  have hY : Y = Y / X * X := by field_simp
  set w := Y / X with hw
  have hw0 : w ≠ 0 := by
    rintro h
    rw [h, Complex.zero_im] at him
    exact lt_irrefl _ him
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  set s : ℂ := a + b * w with hs
  have hsim : 0 < s.im := by
    have e : s.im = b * w.im := by simp [hs]
    rw [e]
    exact mul_pos hb him
  have hs0 : s ≠ 0 := by
    rintro h
    rw [h, Complex.zero_im] at hsim
    exact lt_irrefl _ hsim
  have hZ : Z = -(s * X) / c := by
    rw [eq_div_iff hc', hs]
    rw [hY] at hrel
    linear_combination hrel
  have hZX : Z / X = -s * ((1 / c : ℝ) : ℂ) := by
    rw [hZ]; push_cast; field_simp
  have hZY : Z / Y = -(s / w) * ((1 / c : ℝ) : ℂ) := by
    rw [hZ, hY]; push_cast; field_simp
  have hswim : (s / w).im < 0 := by
    have hnq : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
    have e : (s / w).im = -(a * w.im) / Complex.normSq w := by
      rw [Complex.div_im]
      simp only [hs, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      field_simp
      ring
    rw [e]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos ha him)) hnq
  have hsw0 : s / w ≠ 0 := div_ne_zero hs0 hw0
  have hw1 : 0 < Complex.arg w := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
    (fun h => by have := (Complex.arg_eq_zero_iff.mp h.symm).2; linarith)
  have hw2 : Complex.arg w < π := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have hs1 : 0 < Complex.arg s := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hsim.le)
    (fun h => by have := (Complex.arg_eq_zero_iff.mp h.symm).2; linarith)
  have hs2 : Complex.arg s < π := Complex.arg_lt_pi_iff.mpr (Or.inr hsim.ne')
  have hq1 : Complex.arg (s / w) < 0 := Complex.arg_neg_iff.mpr hswim
  have hq2 := Complex.neg_pi_lt_arg (s / w)
  have hmul := Complex.arg_mul hw0 hsw0 ⟨by linarith, by linarith⟩
  have e : w * (s / w) = s := by field_simp
  rw [e] at hmul
  have hAZX : Complex.arg (Z / X) = Complex.arg s - π := by
    rw [hZX, Complex.arg_mul_real (by positivity), Complex.arg_neg_eq_arg_sub_pi_of_im_pos hsim]
  have hAZY : Complex.arg (Z / Y) = Complex.arg (s / w) + π := by
    rw [hZY, Complex.arg_mul_real (by positivity), Complex.arg_neg_eq_arg_add_pi_of_im_neg hswim]
  have hAXZ : |Complex.arg (X / Z)| = |Complex.arg (Z / X)| := by
    have hne : Complex.arg (Z / X) ≠ π := by rw [hAZX]; intro h; linarith
    rw [← inv_div, Complex.arg_inv, if_neg hne, abs_neg]
  rw [hAXZ, hAZX, hAZY, abs_of_pos hw1, abs_of_pos (by linarith : 0 < Complex.arg (s / w) + π),
    abs_of_neg (by linarith : Complex.arg s - π < 0)]
  linarith

/-- **Angle sum at an interior point.** If `a X + b Y + c Z = 0` with `a, b, c > 0` and `X`, `Y`
not parallel, the three angles between `X`, `Y`, `Z` sum to `2π`. -/
private lemma abs_arg_sum {X Y Z : ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : X ≠ 0) (hrel : (a : ℂ) * X + b * Y + c * Z = 0) (him : (Y / X).im ≠ 0) :
    |Complex.arg (Y / X)| + |Complex.arg (Z / Y)| + |Complex.arg (X / Z)| = 2 * π := by
  rcases lt_or_gt_of_ne him with h | h
  · have hrel' : (a : ℂ) * (starRingEnd ℂ) X + b * (starRingEnd ℂ) Y +
        c * (starRingEnd ℂ) Z = 0 := by
      have h' := congrArg (starRingEnd ℂ) hrel
      simpa [map_add, map_mul, Complex.conj_ofReal] using h'
    have h' : 0 < ((starRingEnd ℂ) Y / (starRingEnd ℂ) X).im := by
      rw [← map_div₀, Complex.conj_im]
      linarith
    have key := abs_arg_sum_of_im_pos ha hb hc ((map_ne_zero _).mpr hX) hrel' h'
    rwa [← map_div₀, ← map_div₀, ← map_div₀, abs_arg_conj, abs_arg_conj, abs_arg_conj] at key
  · exact abs_arg_sum_of_im_pos ha hb hc hX hrel h

/-- **Lemma 1(a): weight-`U` sites are hull vertices.** A site strictly inside a triangle of three
other sites of a valid set (`a (x - v) + b (y - v) + c (z - v) = 0` with `a, b, c > 0`) has slot
count at most `n - 4`: the three angles at `v` sum to `2π`, each is below `π - π / n`, so each
exceeds `2π / n` and the three lines are pairwise far. -/
theorem siteSlotCount_le_sub_four_of_mem_triangle {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {v x y z : ℂ} (hv : v ∈ Q) (hx : x ∈ Q)
    (hy : y ∈ Q) (hz : z ∈ Q) (hxv : x ≠ v) (hyv : y ≠ v) (hzv : z ≠ v) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hrel : (a : ℂ) * (x - v) + b * (y - v) + c * (z - v) = 0) :
    siteSlotCount n Q v ≤ n - 4 := by
  have hu : (0 : ℝ) < π / n := div_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))
  have hang : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ v → q ≠ v → p ≠ q →
      |Complex.arg ((p - v) / (q - v))| < π - π / n := by
    intro p hp q hq hpv hqv hpq
    have h := hB p hp v hv q hq hpv hqv hpq
    rwa [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      Complex.angle_eq_abs_arg (sub_ne_zero.mpr hpv) (sub_ne_zero.mpr hqv)] at h
  have hsum := abs_arg_sum ha hb hc (sub_ne_zero.mpr hxv) hrel
    (im_div_ne_zero hn hB hv hx hy hxv hyv hxy)
  have h1 := hang y hy x hx hyv hxv (Ne.symm hxy)
  have h2 := hang z hz y hy hzv hyv (Ne.symm hyz)
  have h3 := hang x hx z hz hxv hzv hxz
  have f21 : projectiveFar (π / n) (y - v) (x - v) := ⟨by linarith, h1⟩
  have f32 : projectiveFar (π / n) (z - v) (y - v) := ⟨by linarith, h2⟩
  have f13 : projectiveFar (π / n) (x - v) (z - v) := ⟨by linarith, h3⟩
  have hcard : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨v, hv, x, hx, hxv.symm⟩
  unfold siteSlotCount
  rw [if_pos hcard]
  exact pencilSlotCount_le_sub_four hn (mem_pencil.mpr ⟨x, hx, hxv, rfl⟩)
    (mem_pencil.mpr ⟨y, hy, hyv, rfl⟩) (mem_pencil.mpr ⟨z, hz, hzv, rfl⟩) f21 (far_symm hu f13)
    f32

/-- **Lemma 2 (deletion).** For `n ≥ 4`, given `A2_POLAR_INTERNAL_HIGH`, if five sites of a valid
six-point set have slot count at least `n - 3`, then no one-point deletion has a sharp site:
deletion never lowers a slot count, so a sharp site after deleting `y` would see at least three
other sites of slot count at least `n - 3` on five points. -/
theorem not_isSharp_erase_of_five_high {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ} (hQ : Q.card = 6)
    (hB : Crossing.StrictAngleBound (π / n) Q) (hP : PolarInternalHighProp n) {H : Finset ℂ}
    (hHQ : H ⊆ Q) (hH : H.card = 5) (hhigh : ∀ v ∈ H, n - 3 ≤ siteSlotCount n Q v) {y : ℂ}
    (hy : y ∈ Q) (v : ℂ) : ¬ isSharp n (Q.erase y) v := by
  intro hv
  have hQ' : (Q.erase y).card = 5 := by rw [Finset.card_erase_of_mem hy, hQ]
  have hB' := PlanarWindow.strictAngleBound_mono hB (Finset.erase_subset y Q)
  have h2 := no_sharp_plus_three_high_card_five hn hQ' hB' hP hv
  have hsub : (H.erase y).erase v ⊆ highSites n (Q.erase y) v := by
    intro w hw
    simp only [Finset.mem_erase] at hw
    simp only [highSites, Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨hw.1, hw.2.1, hHQ hw.2.2⟩,
      (hhigh w hw.2.2).trans (siteSlotCount_le_erase (by omega) (by omega) y w)⟩
  have hc := Finset.card_le_card hsub
  have a1 := Finset.pred_card_le_card_erase (s := H) (a := y)
  have a2 := Finset.pred_card_le_card_erase (s := H.erase y) (a := v)
  omega

/-- The angle-sum step of Sol-2c §3 at level `n` (open obligation, not proved here): a valid
six-point set without sharp sites, before or after any one-point deletion, has at most four sites
with slot count at least `n - 3`. In Sol-2c this follows for `n ≥ 6` from the fan structure of
weight-`U` hull vertices (narrow or split, with the split gap in the trimmed sector) and the angle
sums of the convex hexagon, or of the convex pentagon with its ears around the interior site. -/
def SixFiveHighExclusion (n : ℕ) : Prop :=
  ∀ Q : Finset ℂ, Q.card = 6 → Crossing.StrictAngleBound (π / n) Q →
    (∀ v, ¬ isSharp n Q v) → (∀ y ∈ Q, ∀ v, ¬ isSharp n (Q.erase y) v) →
    ∀ H ⊆ Q, H.card = 5 → ∃ v ∈ H, siteSlotCount n Q v < n - 3

/-- **Zero-sharp six-site cap, conditional.** For `n ≥ 4`, a valid six-point set without sharp
sites has site weight at most `5 * 2 ^ (n - 3)`, given `A2_POLAR_INTERNAL_HIGH` (through
Lemma 2) and the angle-sum step `SixFiveHighExclusion n`: at most four sites weigh `U` and the
others at most `U / 2`. -/
theorem siteWeight_card_six_zero_sharp_of_exclusion {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hQ : Q.card = 6) (hB : Crossing.StrictAngleBound (π / n) Q) (h0 : ∀ v, ¬ isSharp n Q v)
    (hP : PolarInternalHighProp n) (hX : SixFiveHighExclusion n) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  have hn3 : 3 ≤ n := by omega
  set H := Q.filter (fun v => n - 3 ≤ siteSlotCount n Q v) with hH
  set R := Q.filter (fun v => ¬ n - 3 ≤ siteSlotCount n Q v) with hR
  have hcard : H.card + R.card = 6 := by
    rw [hH, hR, Finset.card_filter_add_card_filter_not, hQ]
  have hle4 : H.card ≤ 4 := by
    by_contra h5
    obtain ⟨H', hH'H, hH'⟩ := Finset.exists_subset_card_eq (show 5 ≤ H.card by omega)
    have hH'Q : H' ⊆ Q := hH'H.trans (Finset.filter_subset _ _)
    have hhigh : ∀ v ∈ H', n - 3 ≤ siteSlotCount n Q v := fun v hv =>
      (Finset.mem_filter.mp (hH'H hv)).2
    obtain ⟨v, hv, hlt⟩ := hX Q hQ hB h0
      (fun y hy => not_isSharp_erase_of_five_high hn hQ hB hP hH'Q hH' hhigh hy) H' hH'Q hH'
    exact absurd (hhigh v hv) (not_le.mpr hlt)
  have hsplit : siteWeight n Q =
      ∑ v ∈ H, 2 ^ siteSlotCount n Q v + ∑ v ∈ R, 2 ^ siteSlotCount n Q v := by
    unfold siteWeight
    rw [hH, hR, Finset.sum_filter_add_sum_filter_not]
  have hsH : ∑ v ∈ H, 2 ^ siteSlotCount n Q v ≤ H.card * 2 ^ (n - 3) := by
    have h := Finset.sum_le_card_nsmul H (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 3))
      (fun v hv => Nat.pow_le_pow_right (by norm_num)
        (siteSlotCount_le_sub_three_of_not_isSharp hn3 (Finset.mem_filter.mp hv).1 (h0 v)))
    rwa [smul_eq_mul] at h
  have hsR : ∑ v ∈ R, 2 ^ siteSlotCount n Q v ≤ R.card * 2 ^ (n - 4) := by
    have h := Finset.sum_le_card_nsmul R (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 4))
      (fun v hv => by
        have := (Finset.mem_filter.mp hv).2
        exact Nat.pow_le_pow_right (by norm_num) (by omega))
    rwa [smul_eq_mul] at h
  have hU : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
  rw [hsplit, hU]
  rw [hU] at hsH
  interval_cases hc : H.card <;>
    · have hr : R.card = 6 - H.card := by omega
      rw [hc] at hr
      rw [hr] at hsR
      omega

end SiteWeight

end Erdos504
