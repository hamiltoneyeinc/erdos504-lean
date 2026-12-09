import Erdos504.CrossingPotential

/-!
# `ONE-SHARP_{3U+1}` (`CANDIDATE-NS`, `v5.4.1` Patches 1-4)

Write `u = π / n`, `M = 2n - 1` and `U = 2 ^ (n - 3)`.

* Patch 4 (Sean Hiseman `Theorem 5.2` on `TBConfig`): `TBConfig.card_le_two_pow_of_window` and
  `TBConfig.card_le_three_mul_add_one_of_apex` (index `0` sees every later index at label `≤ 1`
  ⇒ `N ≤ 3U + 1`).
* Patch 1: the apex-scaled weight `swt = c_x · wt` (`c_p = coef`, `c_x = 1` elsewhere) with the
  exact complementary sum `swt_to_bar_add`, and a copy of the `CrossingPotential.lean` uncrossing
  and Bellman–Ford pipeline with `wt := swt`. `sexists_antipodal_label_of_one_turn` returns the
  global bounds and the apex same-sign bound `Δ ≤ M - 2 · coef` (Implementation Note 1).
* Patch 2: `swt_mul_lt_dphi` (`w* e > 0 → w* e · α < dphi e`) from `StrictAngleBound α` and
  `ApexBound` (apex angles `< π - coef · α`).
* Patch 3: the label is normalized so the most clockwise apex ray `p → x₀` has label `0`;
  `tbConfig_of_label` then puts `p` first with every `r (p, x) ≤ 1`.
* `card_le_three_mul_add_one_of_sharp_apex`: a valid level-`n` set with a strictly `u`-sharp
  apex has at most `3U + 1` points.
-/

open scoped Real EuclideanGeometry

namespace Erdos504.Crossing

/-- Bucket code `i ↦ (s ↦ ∃ j ∈ T, j > i, (a i j - lo) / 2 = s)` is injective on `T` when every
internal label of `T` lies in `[lo, lo + 2k)`. -/
theorem TBConfig.card_le_two_pow_of_window {N M : ℕ} (C : TBConfig N M) (T : Finset (Fin N))
    (lo k : ℕ)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x < y → lo ≤ (C.a x y).val ∧ (C.a x y).val < lo + 2 * k) :
    T.card ≤ 2 ^ k := by
  classical
  let code : T → (Fin k → Bool) := fun i s =>
    decide (∃ j ∈ T, i.1 < j ∧ ((C.a i.1 j).val - lo) / 2 = s.val)
  have hcontra : ∀ u v : T, u.1 < v.1 → code u = code v → False := by
    intro u v huv heq
    obtain ⟨h1, h2⟩ := hT u.1 u.2 v.1 v.2 huv
    let s : Fin k := ⟨((C.a u.1 v.1).val - lo) / 2, by omega⟩
    have hu : code u s = true := by
      simp only [code, decide_eq_true_eq]
      exact ⟨v.1, v.2, huv, rfl⟩
    have hv : code v s = true := by rw [← heq]; exact hu
    simp only [code, decide_eq_true_eq] at hv
    obtain ⟨w, hw, hvw, hdiv⟩ := hv
    have hnz := C.nz u.1 v.1 w huv hvw
    have h3 := hT v.1 v.2 w hw hvw
    have hs : s.val = ((C.a u.1 v.1).val - lo) / 2 := rfl
    omega
  have hinj : Function.Injective code := by
    intro i j hcode
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hcontra i j hlt hcode
    · exact hcontra j i hgt hcode.symm
  have hcard := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_coe, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using hcard

/-- **Sean Hiseman `Theorem 5.2` on `TBConfig`.** On `M = 2n - 1` phases (`n ≥ 3`), if index `0`
sees every later index at label `0` or `1`, then `N ≤ 3 * 2 ^ (n - 3) + 1`.

Split `R = {x > 0}` into `P = {x : a 0 x = 0 ∧ ∃ z > x, a x z = 2}` and `T = R \ P`. Inside `P`
labels lie in `[4, M - 2]` (`NZ` against the witness `z`, `NZ` and `WAL` against `0`), and
inside `T` labels lie in `[3, M - 1]` (`NZ` against `0`, and `x ∉ P`). -/
theorem TBConfig.card_le_three_mul_add_one_of_apex {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) (h0 : 0 < N)
    (hp : ∀ x : Fin N, (⟨0, h0⟩ : Fin N) < x → (C.a ⟨0, h0⟩ x).val ≤ 1) :
    N ≤ 3 * 2 ^ (n - 3) + 1 := by
  classical
  set z : Fin N := ⟨0, h0⟩ with hz
  let R : Finset (Fin N) := Finset.univ.filter fun x => z < x
  let good : Fin N → Prop := fun x => (C.a z x).val = 0 ∧ ∃ w : Fin N, x < w ∧ (C.a x w).val = 2
  let P : Finset (Fin N) := R.filter good
  let T : Finset (Fin N) := R.filter fun x => ¬ good x
  have hsplit : P.card + T.card = R.card := Finset.card_filter_add_card_filter_not _
  have hR : N ≤ R.card + 1 := by
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ insert z R := by
      intro x _
      rcases eq_or_ne x z with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hv : x.val ≠ 0 := fun hv => h (Fin.ext (by simp [hz, hv]))
        exact Fin.lt_def.mpr (by simp [hz]; omega)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le z R
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hzlt : ∀ x ∈ R, z < x := fun x hx => (Finset.mem_filter.mp hx).2
  have hP : P.card ≤ 2 ^ (n - 3) := by
    refine C.card_le_two_pow_of_window P 4 (n - 3) ?_
    intro x hx y hy hxy
    obtain ⟨hxR, hxg⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR, hyz, w, hyw, hw2⟩ := Finset.mem_filter.mp hy
    have hnz1 := C.nz z x y (hzlt x hxR) hxy
    have hnz2 := C.nz x y w hxy hyw
    have hwal := C.wal z x y (lt_trans (hzlt x hxR) hxy) hxy
    have hlt := (C.a x y).isLt
    have hx0 := hxg.1
    constructor
    · omega
    · have : (C.a x y).val ≠ 2 * n - 1 - 1 := fun h => hwal ⟨hyz, h⟩
      omega
  have hT : T.card ≤ 2 ^ (n - 2) := by
    refine C.card_le_two_pow_of_window T 3 (n - 2) ?_
    intro x hx y _ hxy
    obtain ⟨hxR, hxg⟩ := Finset.mem_filter.mp hx
    have hnz1 := C.nz z x y (hzlt x hxR) hxy
    have hle := hp x (hzlt x hxR)
    have hlt := (C.a x y).isLt
    constructor
    · by_cases h0x : (C.a z x).val = 0
      · have hne : (C.a x y).val ≠ 2 := fun h => hxg ⟨h0x, y, hxy, h⟩
        omega
      · omega
    · omega
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  omega



/-! ### Patch 1: apex-scaled weight `w* = c_x · wt` -/

/-- A marked apex `pt ∈ S` with coefficient `coef ≥ 1`; every other site has coefficient `1`. -/
class Apex (S : Finset ℂ) where
  pt : S
  coef : ℕ
  one_le_coef : 1 ≤ coef

abbrev apexPt (S : Finset ℂ) [Apex S] : S := Apex.pt

abbrev apexCoef (S : Finset ℂ) [Apex S] : ℕ := Apex.coef (S := S)

/-- Site coefficient `c_x`: `coef` at the apex, `1` elsewhere. -/
noncomputable def acoef {S : Finset ℂ} [Apex S] (q : S) : ℤ := by
  classical
  exact if q = apexPt S then (apexCoef S : ℤ) else 1

lemma one_le_acoef {S : Finset ℂ} [Apex S] (q : S) : 1 ≤ acoef q := by
  unfold acoef
  split_ifs
  · exact_mod_cast Apex.one_le_coef (S := S)
  · exact le_refl _

lemma acoef_pt {S : Finset ℂ} [Apex S] : acoef (apexPt S) = (apexCoef S : ℤ) := by
  unfold acoef; simp

lemma acoef_of_ne {S : Finset ℂ} [Apex S] {q : S} (h : q ≠ apexPt S) : acoef q = 1 := by
  unfold acoef; simp [h]

/-- Scaled integer weight `w* u v = c_p · wt u v` at the shared point `p`. -/
noncomputable def swt {S : Finset ℂ} [Apex S] (u v : V S) : ℤ := by
  classical
  exact if h : Edge u v then acoef (edgePt h) * wt u v else 0

lemma swt_of_edgeOn {S : Finset ℂ} [Apex S] {p : S} {u v : V S} (hp : EdgeOn p u v) :
    swt u v = acoef p * wt u v := by
  have h : Edge u v := ⟨p, hp⟩
  rw [swt, dif_pos h, edgePt_eq h hp]

lemma wt_eq_zero_or_one {S : Finset ℂ} (u v : V S) : wt u v = 0 ∨ wt u v = 1 := by
  unfold wt; split_ifs <;> simp

lemma swt_nonneg {S : Finset ℂ} [Apex S] (u v : V S) : 0 ≤ swt u v := by
  unfold swt
  split_ifs with h
  · exact mul_nonneg (le_trans zero_le_one (one_le_acoef _)) (wt_nonneg u v)
  · exact le_refl _

lemma swt_bar {S : Finset ℂ} [Apex S] {u v : V S} (h : Edge u v) :
    swt (bar u) (bar v) = swt u v := by
  rcases h with ⟨p, hp⟩
  have hbar : EdgeOn p (bar u) (bar v) :=
    ⟨inc_bar hp.1, inc_bar hp.2.1, by rw [dphi_bar_bar]; exact hp.2.2.1,
     by rw [dphi_bar_bar]; exact hp.2.2.2⟩
  rw [swt_of_edgeOn hp, swt_of_edgeOn hbar, wt_bar ⟨p, hp⟩]

/-- Exact complementary sum `w* u v + w* v (bar u) = c_p` (generalizes `wt_to_bar_add`). -/
lemma swt_to_bar_add {S : Finset ℂ} [Apex S] {p : S} {u v : V S} (hp : EdgeOn p u v) :
    swt u v + swt v (bar u) = acoef p := by
  rw [swt_of_edgeOn hp, swt_of_edgeOn (edge_to_bar hp), ← mul_add, wt_to_bar_add hp, mul_one]

lemma swt_tri {S : Finset ℂ} [Apex S] {p : S} {a b c : V S}
    (hab : EdgeOn p a b) (hbc : EdgeOn p b c) (hac : EdgeOn p a c) :
    swt a c ≤ swt a b + swt b c := by
  rw [swt_of_edgeOn hab, swt_of_edgeOn hbc, swt_of_edgeOn hac, ← mul_add]
  exact mul_le_mul_of_nonneg_left (wt_tri hab hbc hac) (le_trans zero_le_one (one_le_acoef p))

/-! ### Patch 2: per-edge bound `w* e > 0 → w* e · α < dphi e` -/

/-- Every angle at the apex between two other sites is below `π - coef · α`. -/
def ApexBound (α : ℝ) (S : Finset ℂ) [Apex S] : Prop :=
  ∀ a b : S, a ≠ apexPt S → b ≠ apexPt S → a ≠ b →
    EuclideanGeometry.angle (a : ℂ) (apexPt S : ℂ) (b : ℂ) < π - (apexCoef S : ℝ) * α

lemma other_ne_other_of_edgeOn {S : Finset ℂ} {p : S} {u v : V S} (hp : EdgeOn p u v) :
    other p u ≠ other p v := by
  intro ho
  have hne := edgeOn_ne hp
  have hnb := edgeOn_ne_bar hp
  rcases hp.1 with hu1 | hu2 <;> rcases hp.2.1 with hv1 | hv2
  · have : u.1.2 = v.1.2 := by simpa [other, hu1, hv1] using ho
    exact hne (Subtype.ext (Prod.ext (hu1.trans hv1.symm) this))
  · have hv1' : v.1.1 ≠ p := fun h => v.2 (h.trans hv2.symm)
    have : u.1.2 = v.1.1 := by simpa [other, hu1, hv1'] using ho
    exact hnb (Subtype.ext (Prod.ext this.symm (hv2.trans hu1.symm)))
  · have hu1' : u.1.1 ≠ p := fun h => u.2 (h.trans hu2.symm)
    have : u.1.1 = v.1.2 := by simpa [other, hu1', hv1] using ho
    exact hnb (Subtype.ext (Prod.ext (hv1.trans hu2.symm) this.symm))
  · have hu1' : u.1.1 ≠ p := fun h => u.2 (h.trans hu2.symm)
    have hv1' : v.1.1 ≠ p := fun h => v.2 (h.trans hv2.symm)
    have : u.1.1 = v.1.1 := by simpa [other, hu1', hv1'] using ho
    exact hne (Subtype.ext (Prod.ext this (hu2.trans hv2.symm)))

lemma swt_mul_lt_dphi {α : ℝ} {S : Finset ℂ} [Apex S] (hα : 0 < α)
    (hB : StrictAngleBound α S) (hA : ApexBound α S)
    {u v : V S} (he : Edge u v) (hw : 0 < swt u v) : (swt u v : ℝ) * α < dphi u v := by
  rcases he with ⟨p, hp⟩
  rw [swt_of_edgeOn hp] at hw ⊢
  have hw1 : wt u v = 1 := by
    rcases wt_eq_zero_or_one u v with h | h
    · rw [h, mul_zero] at hw; exact absurd hw (lt_irrefl 0)
    · exact h
  rw [hw1, mul_one]
  rcases eq_or_ne p (apexPt S) with hpt | hpt
  · rw [hpt, acoef_pt]
    have hsgn : sgn p u ≠ sgn p v := by
      intro h; rw [wt_of_edgeOn hp, if_pos h] at hw1; omega
    have hang := angle_eq_of_dphi_lt_pi hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    rw [if_neg hsgn] at hang
    have h1 : other p u ≠ apexPt S := by rw [← hpt]; exact other_ne hp.1
    have h2 : other p v ≠ apexPt S := by rw [← hpt]; exact other_ne hp.2.1
    have hlt := hA (other p u) (other p v) h1 h2 (other_ne_other_of_edgeOn hp)
    rw [← hpt] at hlt
    push_cast
    linarith
  · rw [acoef_of_ne hpt]
    have := dphi_gt_alpha_of_wt_one hα hB ⟨p, hp⟩ hw1
    push_cast
    linarith

namespace Walk

noncomputable def swtSum {S : Finset ℂ} [Apex S] : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | _, _, @Walk.cons _ u v _ _ t => swt u v + t.swtSum

lemma swtSum_append {S : Finset ℂ} [Apex S] {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).swtSum = p.swtSum + q.swtSum := by
  induction p with
  | nil _ => simp [append, swtSum]
  | cons _ _ ih => simp [append, swtSum, ih, add_assoc]

lemma dphiSum_ge_swtSum_mul {α : ℝ} {S : Finset ℂ} [Apex S] (hα : 0 < α)
    (hB : StrictAngleBound α S) (hA : ApexBound α S) {u w : V S} (p : Walk S u w) :
    (p.swtSum : ℝ) * α ≤ p.dphiSum ∧ (0 < p.swtSum → (p.swtSum : ℝ) * α < p.dphiSum) := by
  induction p with
  | nil _ => simp [swtSum, dphiSum]
  | @cons u v w h t ih =>
    have hdp : 0 < dphi u v := (edgePt_spec h).2.2.1
    rcases (swt_nonneg u v).lt_or_eq with hpos | h0
    · have hgt := swt_mul_lt_dphi hα hB hA h hpos
      constructor
      · simp only [swtSum, dphiSum, Int.cast_add, add_mul]; linarith [ih.1]
      · intro _
        simp only [swtSum, dphiSum, Int.cast_add, add_mul]; linarith [ih.1]
    · have hw0 : swt u v = 0 := h0.symm
      constructor
      · simp only [swtSum, dphiSum, hw0, zero_add]; linarith [ih.1]
      · intro hpos
        simp only [swtSum, dphiSum, hw0, zero_add] at hpos ⊢
        linarith [ih.2 hpos]

lemma sbase_winding_one {α : ℝ} {M : ℕ} {S : Finset ℂ} [Apex S] (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S) (hA : ApexBound α S)
    {v0 : V S} (p : Walk S v0 v0) (hd : p.dphiSum = 2 * π) :
    p.swtSum ≤ (M : ℤ) := by
  by_cases hw0 : p.swtSum ≤ 0
  · linarith [Nat.cast_nonneg (α := ℤ) M]
  · push Not at hw0
    have hlt := (p.dphiSum_ge_swtSum_mul hα hB hA).2 hw0
    rw [hd] at hlt
    have hlt' : (p.swtSum : ℝ) * α < ((M : ℝ) + 1) * α := lt_of_lt_of_le hlt hMα
    have hlt_real : (p.swtSum : ℝ) < (M : ℝ) + 1 := lt_of_mul_lt_mul_right hlt' hα.le
    have hlt_int : p.swtSum < (M : ℤ) + 1 := by exact_mod_cast hlt_real
    omega


/-! ### Weighted uncrossing (copied from `CrossingPotential.lean` with `wt := w*`) -/

/-- Decompose a walk at any angle `t ∈ [φ0, φ0 + p.dphiSum]` into prefix + active edge + suffix. -/
lemma ssplit_at {S : Finset ℂ} [Apex S] {u w : V S} (p : Walk S u w) (φ0 t : ℝ)
    (hl : 0 < p.len) (ht1 : φ0 ≤ t) (ht2 : t ≤ φ0 + p.dphiSum) :
    ∃ (a b : V S) (h : Edge a b) (pref : Walk S u a) (suff : Walk S b w),
      φ0 + pref.dphiSum ≤ t ∧
      t ≤ φ0 + pref.dphiSum + dphi a b ∧
      p.evalY φ0 t = wave (edgePt h : ℂ) t ∧
      p.dphiSum = pref.dphiSum + dphi a b + suff.dphiSum ∧
      p.swtSum = pref.swtSum + swt a b + suff.swtSum := by
  induction p generalizing φ0 with
  | nil _ => simp [len] at hl
  | @cons u v w h tail ih =>
    by_cases hle : t ≤ φ0 + dphi u v
    · refine ⟨u, v, h, .nil u, tail, by simp [dphiSum, ht1], by simpa [dphiSum] using hle, ?_,
        by simp [dphiSum], by simp [swtSum]⟩
      rw [evalY, if_pos hle]
    · push Not at hle
      have htail_pos : 0 < tail.len := by
        cases tail with
        | nil _ => simp [dphiSum] at ht2; linarith
        | cons _ _ => simp [len]
      have ht2' : t ≤ (φ0 + dphi u v) + tail.dphiSum := by simp [dphiSum] at ht2; linarith
      obtain ⟨a, b, hab, pref, suff, h1, h2, hy, hd, hw⟩ := ih (φ0 + dphi u v) htail_pos hle.le ht2'
      refine ⟨a, b, hab, .cons h pref, suff, ?_, ?_, ?_, ?_, ?_⟩
      · simp [dphiSum]; linarith
      · simp [dphiSum]; linarith
      · rw [evalY, if_neg (not_le.mpr hle)]; exact hy
      · simp [dphiSum]; linarith
      · simp [swtSum]; linarith

/-- Decompose a walk simultaneously at two angles `t₁` and `t₂` separated by at least `π`. -/
lemma ssplit_twice {S : Finset ℂ} [Apex S] {u w : V S} (p : Walk S u w) (φ0 t₁ t₂ : ℝ)
    (hl : 0 < p.len) (h1 : φ0 ≤ t₁) (h2 : t₂ ≤ φ0 + p.dphiSum) (hgap : t₁ + π ≤ t₂) :
    ∃ (a b c d : V S) (hab : Edge a b) (hcd : Edge c d)
      (pref : Walk S u a) (mid : Walk S b c) (suff : Walk S d w),
      φ0 + pref.dphiSum ≤ t₁ ∧
      t₁ ≤ φ0 + pref.dphiSum + dphi a b ∧
      φ0 + pref.dphiSum + dphi a b + mid.dphiSum ≤ t₂ ∧
      t₂ ≤ φ0 + pref.dphiSum + dphi a b + mid.dphiSum + dphi c d ∧
      p.evalY φ0 t₁ = wave (edgePt hab : ℂ) t₁ ∧
      p.evalY φ0 t₂ = wave (edgePt hcd : ℂ) t₂ ∧
      p.dphiSum = pref.dphiSum + dphi a b + mid.dphiSum + dphi c d + suff.dphiSum ∧
      p.swtSum = pref.swtSum + swt a b + mid.swtSum + swt c d + suff.swtSum := by
  induction p generalizing φ0 with
  | nil _ => simp [len] at hl
  | @cons u v w h tail ih =>
    have hlt_pi : dphi u v < π := (edgePt_spec h).2.2.2
    by_cases hle : t₁ ≤ φ0 + dphi u v
    · have ht2_gt : φ0 + dphi u v < t₂ := by linarith
      have ht2_hi : t₂ ≤ (φ0 + dphi u v) + tail.dphiSum := by simp [dphiSum] at h2; linarith
      have htail_pos : 0 < tail.len := by
        cases tail with
        | nil _ => simp [dphiSum] at ht2_hi; linarith
        | cons _ _ => simp [len]
      obtain ⟨c, d, hcd, mid, suff, hc1, hc2, hy2, hd2, hw2⟩ :=
        tail.ssplit_at (φ0 + dphi u v) t₂ htail_pos ht2_gt.le ht2_hi
      refine ⟨u, v, c, d, h, hcd, .nil u, mid, suff,
        by simp [dphiSum, h1], by simpa [dphiSum] using hle,
        by simpa [dphiSum] using hc1, by simpa [dphiSum] using hc2,
        ?_, ?_, ?_, ?_⟩
      · rw [evalY, if_pos hle]
      · rw [evalY, if_neg (not_le.mpr ht2_gt)]; exact hy2
      · simp [dphiSum]; linarith
      · simp [swtSum]; linarith
    · push Not at hle
      have ht2_gt : φ0 + dphi u v < t₂ := by linarith [Real.pi_pos]
      have ht2_hi : t₂ ≤ (φ0 + dphi u v) + tail.dphiSum := by simp [dphiSum] at h2; linarith
      have htail_pos : 0 < tail.len := by
        cases tail with
        | nil _ => simp [dphiSum] at ht2_hi; linarith
        | cons _ _ => simp [len]
      obtain ⟨a, b, c, d, hab, hcd, pref, mid, suff, ha1, ha2, hc1, hc2, hy1, hy2, hd, hw⟩ :=
        ih (φ0 + dphi u v) htail_pos hle.le ht2_hi
      refine ⟨a, b, c, d, hab, hcd, .cons h pref, mid, suff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [dphiSum]; linarith
      · simp [dphiSum]; linarith
      · simp [dphiSum]; linarith
      · simp [dphiSum]; linarith
      · rw [evalY, if_neg (not_le.mpr hle)]; exact hy1
      · rw [evalY, if_neg (not_le.mpr ht2_gt)]; exact hy2
      · simp [dphiSum]; linarith
      · simp [swtSum]; linarith
lemma ssplit_edge_at {α : ℝ} {S : Finset ℂ} [Apex S] (hα : 0 < α) (hB : StrictAngleBound α S)
    {p : S} {a b X : V S} {φ t : ℝ}
    (hab : EdgeOn p a b) (hX : Inc p X)
    (hφ : Cong2Pi φ (crossAng a)) (ht : Cong2Pi t (crossAng X))
    (ht1 : φ ≤ t) (ht2 : t ≤ φ + dphi a b) :
    ∃ (w₁ : Walk S a X) (w₂ : Walk S X b),
      w₁.dphiSum = t - φ ∧
      w₂.dphiSum = φ + dphi a b - t ∧
      swt a b ≤ w₁.swtSum + w₂.swtSum := by
  have hlt_pi := hab.2.2.2
  by_cases h1 : t = φ
  · have hc : Cong2Pi (crossAng a) (crossAng X) :=
      cong2Pi_trans (cong2Pi_symm hφ) (by rwa [← h1])
    have haX : a = X := eq_of_inc_of_cong2Pi hα hB hab.1 hX hc
    subst haX
    refine ⟨.nil a, .single ⟨p, hab⟩, by simp [dphiSum, h1],
      by simp [single, dphiSum, h1], by simp [single, swtSum]⟩
  · by_cases h2 : t = φ + dphi a b
    · have hc : Cong2Pi (crossAng b) (crossAng X) := by
        have hb : Cong2Pi (φ + dphi a b) (crossAng b) := by
          have := cong2Pi_add hφ (cong2Pi_dphi a b)
          simpa [add_sub_cancel] using this
        exact cong2Pi_trans (cong2Pi_symm hb) (by rwa [← h2])
      have hbX : b = X := eq_of_inc_of_cong2Pi hα hB hab.2.1 hX hc
      subst hbX
      refine ⟨.single ⟨p, hab⟩, .nil b, by simp [single, dphiSum, h2],
        by simp [dphiSum, h2], by simp [single, swtSum]⟩
    · have hgt : φ < t := lt_of_le_of_ne ht1 (Ne.symm h1)
      have hlt : t < φ + dphi a b := lt_of_le_of_ne ht2 h2
      have hd1 : dphi a X = t - φ := by
        have hc : Cong2Pi (dphi a X) (t - φ) :=
          cong2Pi_trans (cong2Pi_dphi a X) (cong2Pi_sub (cong2Pi_symm ht) (cong2Pi_symm hφ))
        exact eq_of_cong2Pi_of_abs_lt hc (by
          rw [abs_lt]; constructor <;> linarith [dphi_nonneg a X, dphi_lt_two_pi a X, Real.pi_pos])
      have hd2 : dphi X b = φ + dphi a b - t := by
        have hb : Cong2Pi (φ + dphi a b) (crossAng b) := by
          have := cong2Pi_add hφ (cong2Pi_dphi a b)
          simpa [add_sub_cancel] using this
        have hc : Cong2Pi (dphi X b) (φ + dphi a b - t) :=
          cong2Pi_trans (cong2Pi_dphi X b) (cong2Pi_sub (cong2Pi_symm hb) (cong2Pi_symm ht))
        exact eq_of_cong2Pi_of_abs_lt hc (by
          rw [abs_lt]; constructor <;> linarith [dphi_nonneg X b, dphi_lt_two_pi X b, Real.pi_pos])
      have haX : EdgeOn p a X := ⟨hab.1, hX, by linarith, by linarith⟩
      have hXb : EdgeOn p X b := ⟨hX, hab.2.1, by linarith, by linarith⟩
      refine ⟨.single ⟨p, haX⟩, .single ⟨p, hXb⟩, ?_, ?_, ?_⟩
      · simp [single, dphiSum, hd1]
      · simp [single, dphiSum, hd2]
      · simp [single, swtSum]; exact swt_tri haX hXb hab

def SOneTurnBound (M : ℕ) (S : Finset ℂ) [Apex S] : Prop :=
  ∀ {v : V S} (p : Walk S v v), p.dphiSum = 2 * π → p.swtSum ≤ (M : ℤ)

theorem suncross_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} [Apex S] (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : SOneTurnBound M S) :
    ∀ W : ℕ, 1 ≤ W → ∀ {v0 : V S} (p : Walk S v0 v0),
      p.dphiSum = (W : ℝ) * (2 * π) → p.swtSum ≤ (M : ℤ) * (W : ℤ) := by
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro hW v0 p hd
    by_cases hW1 : W = 1
    · subst hW1
      have h := hOne p (by simpa using hd)
      simpa using h
    · have hW2 : 2 ≤ W := by omega
      have hplen : 0 < p.len := by
        cases p with
        | nil _ =>
          simp [dphiSum] at hd
          have hpos : (0 : ℝ) < (W : ℝ) * (2 * π) := by
            have : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
            positivity
          linarith
        | cons _ _ => simp [len]
      let φ0 := crossAng v0
      have hcont : ContinuousOn (p.evalY φ0) (Set.Icc φ0 (φ0 + (W : ℝ) * (2 * π))) := by
        rw [← hd]; exact p.evalY_continuousOn φ0 (cong2Pi_refl _)
      have hper : p.evalY φ0 (φ0 + (W : ℝ) * (2 * π)) = p.evalY φ0 φ0 := by
        rw [← hd, p.evalY_end φ0 (cong2Pi_refl _), p.evalY_start φ0 (cong2Pi_refl _)]
        have hc : Cong2Pi (φ0 + p.dphiSum) φ0 := by
          rw [hd]; exact ⟨(W : ℤ), by push_cast; ring⟩
        exact wave_congr _ hc
      obtain ⟨t, ht_mem, ht_eq⟩ := ivt_self_intersection hW2 hcont hper
      have ht1_lo : φ0 ≤ t := ht_mem.1
      have ht2_hi : t + 2 * π ≤ φ0 + p.dphiSum := by rw [hd]; linarith [ht_mem.2]
      obtain ⟨a, b, c, d, hab, hcd, pref, mid, suff, ha1, ha2, hc1, hc2, hy1, hy2, hd_eq, hw_eq⟩ :=
        p.ssplit_twice φ0 t (t + 2 * π) hplen ht1_lo ht2_hi (by linarith [Real.pi_pos])
      let p1 := edgePt hab
      let p2 := edgePt hcd
      have hwave : wave (p1 : ℂ) t = wave (p2 : ℂ) t := by
        have hper2 : wave (p2 : ℂ) (t + 2 * π) = wave (p2 : ℂ) t :=
          wave_congr _ ⟨1, by ring⟩
        linarith
      let φa := φ0 + pref.dphiSum
      let φc := φa + dphi a b + mid.dphiSum
      have hφa : Cong2Pi φa (crossAng a) := by
        have h := cong2Pi_add (cong2Pi_refl φ0) pref.cong2Pi_dphiSum
        simpa [φa, φ0, add_sub_cancel] using h
      have hφc : Cong2Pi φc (crossAng c) := by
        have hb : Cong2Pi (φa + dphi a b) (crossAng b) := by
          have := cong2Pi_add hφa (cong2Pi_dphi a b)
          simpa [add_sub_cancel] using this
        have := cong2Pi_add hb mid.cong2Pi_dphiSum
        simpa [φc, add_sub_cancel] using this
      have hW_sub : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ W by omega)]; norm_num
      by_cases hp12 : p1 = p2
      · have hcd' : EdgeOn p1 c d := hp12 ▸ edgePt_spec hcd
        have hab' : EdgeOn p1 a b := edgePt_spec hab
        rcases le_total φa (φc - 2 * π) with hord | hord
        · -- Split `a → b` at `c` (`t' = φc - 2π`).
          have hc_cong : Cong2Pi (φc - 2 * π) (crossAng c) :=
            cong2Pi_trans ⟨-1, by ring⟩ hφc
          obtain ⟨w1, w2, hw1_d, hw2_d, hw12⟩ :=
            ssplit_edge_at hα hB hab' hcd'.1 hφa hc_cong hord (by linarith)
          let C1 : Walk S c c := w2.append mid
          let C2 : Walk S c c := (Walk.single hcd).append (suff.append (pref.append w1))
          have hC1_d : C1.dphiSum = (1 : ℕ) * (2 * π) := by
            simp only [C1, dphiSum_append, hw2_d, φc]; norm_num; ring
          have hC2_d : C2.dphiSum = ((W - 1 : ℕ) : ℝ) * (2 * π) := by
            simp only [C2, single, dphiSum_append, dphiSum, hw1_d, hW_sub, φc, φa]
            linarith [hd_eq, hd]
          have hC1_w := ih 1 (by omega) (by omega) C1 hC1_d
          have hC2_w := ih (W - 1) (by omega) (by omega) C2 hC2_d
          have hsum_w : p.swtSum ≤ C1.swtSum + C2.swtSum := by
            simp only [C1, C2, single, swtSum_append, swtSum]
            linarith [hw_eq, hw12]
          have hMW : (M : ℤ) * (1 : ℤ) + (M : ℤ) * ((W - 1 : ℕ) : ℤ) = (M : ℤ) * (W : ℤ) := by
            have : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
            rw [this]; ring
          push_cast at hC1_w
          linarith
        · -- Split `c → d` at `a` (`t' = φa + 2π`).
          have ha_cong : Cong2Pi (φa + 2 * π) (crossAng a) :=
            cong2Pi_trans ⟨1, by ring⟩ hφa
          obtain ⟨w3, w4, hw3_d, hw4_d, hw34⟩ :=
            ssplit_edge_at hα hB hcd' hab'.1 hφc ha_cong (by linarith) (by linarith)
          let C1 : Walk S a a := (Walk.single hab).append (mid.append w3)
          let C2 : Walk S a a := w4.append (suff.append pref)
          have hC1_d : C1.dphiSum = (1 : ℕ) * (2 * π) := by
            simp only [C1, single, dphiSum_append, dphiSum, hw3_d, φc, φa]; norm_num; ring
          have hC2_d : C2.dphiSum = ((W - 1 : ℕ) : ℝ) * (2 * π) := by
            simp only [C2, dphiSum_append, hw4_d, hW_sub, φc, φa]
            linarith [hd_eq, hd]
          have hC1_w := ih 1 (by omega) (by omega) C1 hC1_d
          have hC2_w := ih (W - 1) (by omega) (by omega) C2 hC2_d
          have hsum_w : p.swtSum ≤ C1.swtSum + C2.swtSum := by
            simp only [C1, C2, single, swtSum_append, swtSum]
            linarith [hw_eq, hw34]
          have hMW : (M : ℤ) * (1 : ℤ) + (M : ℤ) * ((W - 1 : ℕ) : ℤ) = (M : ℤ) * (W : ℤ) := by
            have : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
            rw [this]; ring
          push_cast at hC1_w
          linarith
      · -- Transversal intersection `p1 ≠ p2`: split both edges at their crossing vertex `X`.
        have hexX : ∃ X : V S, Inc p1 X ∧ Inc p2 X ∧ Cong2Pi t (crossAng X) := by
          rcases (wave_eq_iff_cong2Pi hp12 t).mp hwave with hc | hc
          · exact ⟨⟨(p1, p2), hp12⟩, Or.inl rfl, Or.inr rfl, hc⟩
          · exact ⟨⟨(p2, p1), Ne.symm hp12⟩, Or.inr rfl, Or.inl rfl, hc⟩
        obtain ⟨X, hXp1, hXp2, htX⟩ := hexX
        have ht2X : Cong2Pi (t + 2 * π) (crossAng X) := cong2Pi_trans ⟨1, by ring⟩ htX
        obtain ⟨w1, w2, hw1_d, hw2_d, hw12⟩ :=
          ssplit_edge_at hα hB (edgePt_spec hab) hXp1 hφa htX ha1 ha2
        obtain ⟨w3, w4, hw3_d, hw4_d, hw34⟩ :=
          ssplit_edge_at hα hB (edgePt_spec hcd) hXp2 hφc ht2X hc1 hc2
        let C1 : Walk S X X := w2.append (mid.append w3)
        let C2 : Walk S X X := w4.append (suff.append (pref.append w1))
        have hC1_d : C1.dphiSum = (1 : ℕ) * (2 * π) := by
          simp only [C1, dphiSum_append, hw2_d, hw3_d, φc, φa]; norm_num; ring
        have hC2_d : C2.dphiSum = ((W - 1 : ℕ) : ℝ) * (2 * π) := by
          simp only [C2, dphiSum_append, hw4_d, hw1_d, hW_sub, φc, φa]
          linarith [hd_eq, hd]
        have hC1_w := ih 1 (by omega) (by omega) C1 hC1_d
        have hC2_w := ih (W - 1) (by omega) (by omega) C2 hC2_d
        have hsum_w : p.swtSum ≤ C1.swtSum + C2.swtSum := by
          simp only [C1, C2, swtSum_append]
          linarith [hw_eq, hw12, hw34]
        have hMW : (M : ℤ) * (1 : ℤ) + (M : ℤ) * ((W - 1 : ℕ) : ℤ) = (M : ℤ) * (W : ℤ) := by
          have : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
          rw [this]; ring
        push_cast at hC1_w
        linarith

end Walk

/-- Edge cost `M * wrap u v - swt u v` for Bellman–Ford. -/
noncomputable def sedgeCost (M : ℕ) {S : Finset ℂ} [Apex S] (u v : V S) : ℤ :=
  (M : ℤ) * wrap u v - swt u v

namespace Walk

noncomputable def scostSum (M : ℕ) {S : Finset ℂ} [Apex S] : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | _, _, @Walk.cons _ u v _ _ t => sedgeCost M u v + t.scostSum M

lemma scostSum_append (M : ℕ) {S : Finset ℂ} [Apex S] {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).scostSum M = p.scostSum M + q.scostSum M := by
  induction p with
  | nil _ => simp [append, scostSum]
  | cons _ _ ih => simp [append, scostSum, ih, add_assoc]

lemma scostSum_eq (M : ℕ) {S : Finset ℂ} [Apex S] {u w : V S} (p : Walk S u w) :
    p.scostSum M = (M : ℤ) * p.wrapSum - p.swtSum := by
  induction p with
  | nil _ => simp [scostSum, wrapSum, swtSum]
  | @cons u v w _ t ih => simp only [scostSum, wrapSum, swtSum, sedgeCost, ih]; ring
lemma sclosed_costSum_nonneg_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} [Apex S] (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : SOneTurnBound M S)
    {v0 : V S} (p : Walk S v0 v0) : 0 ≤ p.scostSum M := by
  by_cases hl : p.len = 0
  · cases p with
    | nil _ => simp [scostSum]
    | cons _ _ => simp [len] at hl
  · have hpos : 0 < p.len := Nat.pos_of_ne_zero hl
    obtain ⟨W, hW, hd⟩ := p.closed_dphiSum_eq_nat_mul_two_pi hpos
    have hws : p.wrapSum = (W : ℤ) := by
      have h1 := p.dphiSum_eq_phi_sub_add_wrapSum
      rw [sub_self, zero_add] at h1
      have hreal : (p.wrapSum : ℝ) * (2 * π) = (W : ℝ) * (2 * π) := by linarith
      have hreal' : (p.wrapSum : ℝ) = (W : ℝ) := mul_right_cancel₀ Real.two_pi_pos.ne' hreal
      exact_mod_cast hreal'
    have hwt := suncross_of_one_turn hα hB hOne W hW p hd
    rw [p.scostSum_eq M, hws]
    linarith
lemma sshorten_to_card_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} [Apex S] (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : SOneTurnBound M S) :
    ∀ n : ℕ, ∀ {u w : V S} (p : Walk S u w), p.len = n →
      ∃ q : Walk S u w, q.len ≤ Fintype.card (V S) ∧ q.scostSum M ≤ p.scostSum M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u w p hlen
    by_cases hle : p.len ≤ Fintype.card (V S)
    · exact ⟨p, hle, le_refl _⟩
    · push Not at hle
      have hcard_lt : Fintype.card (V S) < Fintype.card (Fin p.verts.length) := by
        rw [Fintype.card_fin, p.verts_length]; omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin p.verts.length => p.verts[k.val]) hcard_lt
      have hi_le : i.val ≤ p.len := by have := i.isLt; have := p.verts_length; omega
      have hj_le : j.val ≤ p.len := by have := j.isLt; have := p.verts_length; omega
      have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
      obtain ⟨a, b, hab_lt, hb_le, heq_ab⟩ :
          ∃ (a b : ℕ) (hab : a < b) (hb : b ≤ p.len),
            p.verts[a]'(by rw [p.verts_length]; omega) =
            p.verts[b]'(by rw [p.verts_length]; omega) := by
        rcases hlt_or with hlt | hlt
        · exact ⟨i.val, j.val, hlt, hj_le, heq⟩
        · exact ⟨j.val, i.val, hlt, hi_le, heq.symm⟩
      obtain ⟨z1, p1, p23, happ1, hz1, hl1⟩ := p.split_at_idx a (by omega)
      have hlen_p23 : p1.len + p23.len = p.len := by rw [← len_append, happ1]
      have hba : b - a ≤ p23.len := by omega
      obtain ⟨z2, p2, p3, happ2, hz2, hl2⟩ := p23.split_at_idx (b - a) hba
      have hz12 : z1 = z2 := by
        have hvb : p.verts[b]'(by rw [p.verts_length]; omega) = z2 := by
          have h1 := verts_getElem_congr happ1.symm (show b = p1.len + (b - a) by omega)
            (by rw [p.verts_length]; omega)
          have h2 := verts_append_right p1 p23 (b - a) hba
          exact h1.trans (h2.trans hz2)
        exact hz1.symm.trans (heq_ab.trans hvb)
      subst hz12
      have hcyc : 0 ≤ p2.scostSum M := sclosed_costSum_nonneg_of_one_turn hα hB hOne p2
      have hcost_eq : p.scostSum M = p1.scostSum M + p2.scostSum M + p3.scostSum M := by
        rw [← happ1, scostSum_append, ← happ2, scostSum_append]; ring
      let p' : Walk S u w := p1.append p3
      have hlen_p' : p'.len < n := by
        have hlen23 : p2.len + p3.len = p23.len := by rw [← len_append, happ2]
        have : p'.len = p1.len + p3.len := len_append p1 p3
        omega
      have hcost_p' : p'.scostSum M ≤ p.scostSum M := by
        rw [scostSum_append]; linarith
      obtain ⟨q, hq_len, hq_cost⟩ := ih p'.len hlen_p' p' rfl
      exact ⟨q, hq_len, le_trans hq_cost hcost_p'⟩

end Walk

section SBellmanFord

open Classical

/-- Bellman–Ford shortest-walk DP of at most `k` steps ending at `v`. -/
noncomputable def sbfDP (M : ℕ) (S : Finset ℂ) [Apex S] : ℕ → V S → ℤ
  | 0, _ => 0
  | k + 1, v =>
      (insert (sbfDP M S k v)
        ((Finset.univ.filter fun u : V S => Edge u v).image
          fun u => sbfDP M S k u + sedgeCost M u v)).min' (Finset.insert_nonempty _ _)

lemma sbfDP_le_prev (M : ℕ) (S : Finset ℂ) [Apex S] (k : ℕ) (v : V S) :
    sbfDP M S (k + 1) v ≤ sbfDP M S k v :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

lemma sbfDP_anti (M : ℕ) (S : Finset ℂ) [Apex S] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (v : V S) :
    sbfDP M S k₂ v ≤ sbfDP M S k₁ v := by
  induction hk with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (sbfDP_le_prev M S _ v) ih

lemma sbfDP_step (M : ℕ) (S : Finset ℂ) [Apex S] (k : ℕ) {u v : V S} (h : Edge u v) :
    sbfDP M S (k + 1) v ≤ sbfDP M S k u + sedgeCost M u v := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, ?_, rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩

lemma sbfDP_nonpos (M : ℕ) (S : Finset ℂ) [Apex S] (k : ℕ) (v : V S) : sbfDP M S k v ≤ 0 :=
  le_trans (sbfDP_anti M S (Nat.zero_le k) v) (by simp [sbfDP])

lemma sbfDP_le_walk (M : ℕ) {S : Finset ℂ} [Apex S] :
    ∀ k : ℕ, ∀ {u v : V S} (p : Walk S u v), p.len ≤ k → sbfDP M S k v ≤ p.scostSum M := by
  intro k
  induction k with
  | zero =>
    intro u v p hl
    cases p with
    | nil _ => simp [sbfDP, Walk.scostSum]
    | cons _ _ => simp [Walk.len] at hl
  | succ k ih =>
    intro u v p hl
    -- Split off the last edge if `p.len > 0`!
    by_cases h0 : p.len = 0
    · cases p with
      | nil _ => exact sbfDP_nonpos M S (k + 1) _
      | cons _ _ => simp [Walk.len] at h0
    · have hpos : 1 ≤ p.len := Nat.pos_of_ne_zero h0
      obtain ⟨z, p₁, p₂, happ, _, hl1⟩ := p.split_at_idx (p.len - 1) (by omega)
      have hlen_sum : p₁.len + p₂.len = p.len := by rw [← Walk.len_append, happ]
      have hl2 : p₂.len = 1 := by omega
      cases p₂ with
      | nil _ => simp [Walk.len] at hl2
      | cons he tail =>
        cases tail with
        | nil _ =>
          have h1 : sbfDP M S k z ≤ p₁.scostSum M := ih p₁ (by omega)
          have h2 : sbfDP M S (k + 1) v ≤ sbfDP M S k z + sedgeCost M z v := sbfDP_step M S k he
          have hc : p.scostSum M = p₁.scostSum M + sedgeCost M z v := by
            rw [← happ, Walk.scostSum_append]; simp [Walk.scostSum]
          linarith
        | cons _ _ => simp [Walk.len] at hl2

lemma sbfDP_exists_walk (M : ℕ) (S : Finset ℂ) [Apex S] :
    ∀ k : ℕ, ∀ v : V S, ∃ (u : V S) (p : Walk S u v), p.len ≤ k ∧ sbfDP M S k v = p.scostSum M := by
  intro k
  induction k with
  | zero =>
    intro v
    exact ⟨v, .nil v, le_refl 0, by simp [sbfDP, Walk.scostSum]⟩
  | succ k ih =>
    intro v
    have hmem := Finset.min'_mem
      (insert (sbfDP M S k v)
        ((Finset.univ.filter fun u : V S => Edge u v).image
          fun u => sbfDP M S k u + sedgeCost M u v))
      (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with hprev | himg
    · obtain ⟨u, p, hl, hc⟩ := ih v
      exact ⟨u, p, by omega, by rw [sbfDP, hprev, hc]⟩
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp himg
      have hedge : Edge u v := (Finset.mem_filter.mp hu).2
      obtain ⟨w, p, hl, hc⟩ := ih u
      refine ⟨w, p.append (Walk.single hedge), ?_, ?_⟩
      · rw [Walk.len_append]; simp [Walk.single, Walk.len]; omega
      · rw [Walk.scostSum_append]; simp only [Walk.single, Walk.scostSum, add_zero]
        rw [sbfDP, ← heq, hc]

lemma sexists_potential_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} [Apex S] (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : Walk.SOneTurnBound M S) :
    ∃ ψ : V S → ℤ, ∀ u v : V S, Edge u v → ψ v ≤ ψ u + (M : ℤ) * wrap u v - swt u v := by
  let Nv := Fintype.card (V S)
  refine ⟨sbfDP M S Nv, ?_⟩
  intro u v h
  have hstab : sbfDP M S (Nv + 1) v = sbfDP M S Nv v := by
    apply le_antisymm (sbfDP_le_prev M S Nv v)
    obtain ⟨w, p, _, hp⟩ := sbfDP_exists_walk M S (Nv + 1) v
    obtain ⟨q, hq_len, hq_cost⟩ := Walk.sshorten_to_card_of_one_turn hα hB hOne p.len p rfl
    have hle := sbfDP_le_walk M Nv q hq_len
    linarith
  have hstep := sbfDP_step M S Nv h
  rw [hstab] at hstep
  simpa [sedgeCost, add_sub_assoc] using hstep

/-- Antipodal mod-`2M` labeling from the `w*` potential, normalized so `r v₀ = 0`. Besides the
global bounds it returns the apex same-sign bound `Δ ≤ M - 2 · coef` (Implementation Note 1). -/
lemma sexists_antipodal_label_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} [Apex S]
    (hM : 2 ≤ M) (hα : 0 < α) (hB : StrictAngleBound α S) (hOne : Walk.SOneTurnBound M S)
    (v₀ : V S) :
    ∃ r : V S → ℕ,
      r v₀ = 0 ∧
      (∀ v, r v < 2 * M) ∧
      (∀ v, r (bar v) = (r v + M) % (2 * M)) ∧
      (∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u = sgn p v →
        (r v + 2 * M - r u) % (2 * M) ≤ M - 2) ∧
      (∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u ≠ sgn p v →
        2 ≤ (r v + 2 * M - r u) % (2 * M) ∧ (r v + 2 * M - r u) % (2 * M) ≤ M) ∧
      (∀ {u v : V S}, EdgeOn (apexPt S) u v → sgn (apexPt S) u = sgn (apexPt S) v →
        (((r v + 2 * M - r u) % (2 * M) : ℕ) : ℤ) ≤ (M : ℤ) - 2 * (apexCoef S : ℤ)) := by
  obtain ⟨ψ, hψ⟩ := sexists_potential_of_one_turn hα hB hOne
  let H0 : V S → ℤ := fun v => -ψ v - ψ (bar v) + (M : ℤ) * half v
  let H : V S → ℤ := fun v => H0 v - H0 v₀
  have hMpos : (0 : ℤ) < 2 * (M : ℤ) := by omega
  let r : V S → ℕ := fun v => ((H v) % (2 * (M : ℤ))).toNat
  have hr_cast : ∀ v, (r v : ℤ) = (H v) % (2 * (M : ℤ)) := fun v =>
    Int.toNat_of_nonneg (Int.emod_nonneg (H v) (by omega))
  have hr0 : r v₀ = 0 := by
    have h : H v₀ = 0 := by simp [H]
    have : (r v₀ : ℤ) = 0 := by rw [hr_cast, h]; simp
    exact_mod_cast this
  have hr_lt : ∀ v, r v < 2 * M := by
    intro v
    have hlt := Int.emod_lt_of_pos (H v) hMpos
    have : (r v : ℤ) < (2 * M : ℕ) := by push_cast; linarith [hr_cast v]
    exact_mod_cast this
  have hH_bar : ∀ v, H (bar v) = H v + (M : ℤ) - 2 * (M : ℤ) * half v := by
    intro v
    dsimp only [H, H0]
    rw [bar_bar, half_bar]
    ring
  have hr_bar : ∀ v, r (bar v) = (r v + M) % (2 * M) := by
    intro v
    have hmod : (H (bar v)) % (2 * (M : ℤ)) = ((r v : ℤ) + (M : ℤ)) % (2 * (M : ℤ)) := by
      rw [hH_bar v, sub_eq_add_neg, show -(2 * (M : ℤ) * half v) = (2 * (M : ℤ)) * (-half v) by ring]
      rw [Int.add_mul_emod_self_left, Int.add_emod, Int.add_emod (r v : ℤ), hr_cast v,
          Int.emod_emod]
    have hcast : ((r (bar v) : ℕ) : ℤ) = (((r v + M) % (2 * M) : ℕ) : ℤ) := by
      rw [hr_cast (bar v), hmod]
      push_cast; rfl
    exact_mod_cast hcast
  have hH_edge : ∀ {u v : V S}, Edge u v →
      2 * swt u v ≤ H v - H u + 2 * (M : ℤ) * wrap u v := by
    intro u v h
    have h1 := hψ u v h
    have h2 := hψ (bar u) (bar v) (edge_bar h)
    rw [swt_bar h] at h2
    have hwrap := wrap_add_wrap_bar h
    dsimp only [H, H0]
    have hmul : (M : ℤ) * (wrap u v + wrap (bar u) (bar v)) =
        2 * (M : ℤ) * wrap u v + (M : ℤ) * half v - (M : ℤ) * half u := by
      rw [hwrap]; ring
    linarith
  have hΔ_bounds : ∀ {p : S} {u v : V S} (hp : EdgeOn p u v),
      let Δ := H v - H u + 2 * (M : ℤ) * wrap u v
      2 * swt u v ≤ Δ ∧ Δ ≤ (M : ℤ) - 2 * swt v (bar u) := by
    intro p u v hp Δ
    refine ⟨hH_edge ⟨p, hp⟩, ?_⟩
    have h2 := hH_edge ⟨p, edge_to_bar hp⟩
    rw [hH_bar u] at h2
    have hwr := wrap_add_wrap_to_bar hp
    have hmul : 2 * (M : ℤ) * (wrap u v + wrap v (bar u)) = 2 * (M : ℤ) * half u := by
      rw [hwr]
    dsimp only [Δ]
    linarith
  have hΔ_eq_mod : ∀ {p : S} {u v : V S} (hp : EdgeOn p u v),
      (((r v + 2 * M - r u) % (2 * M) : ℕ) : ℤ) = H v - H u + 2 * (M : ℤ) * wrap u v := by
    intro p u v hp
    have hb := hΔ_bounds hp
    have hwt1 := swt_nonneg u v
    have hwt2 := swt_nonneg v (bar u)
    set Δ := H v - H u + 2 * (M : ℤ) * wrap u v
    have hΔ_nn : 0 ≤ Δ := by linarith [hb.1]
    have hΔ_lt : Δ < 2 * (M : ℤ) := by linarith [hb.2]
    have hmod_eq : ((r v + 2 * M - r u : ℕ) : ℤ) % (2 * (M : ℤ)) = Δ % (2 * (M : ℤ)) := by
      have hru_le : r u ≤ r v + 2 * M := by have := hr_lt u; omega
      have hsub : ((r v + 2 * M - r u : ℕ) : ℤ) = (r v : ℤ) - (r u : ℤ) + 2 * (M : ℤ) := by
        omega
      rw [hsub, Int.add_emod_right]
      have hΔ_mod : Δ % (2 * (M : ℤ)) = (H v - H u) % (2 * (M : ℤ)) := by
        dsimp only [Δ]; rw [Int.add_mul_emod_self_left]
      rw [hΔ_mod, Int.sub_emod, Int.sub_emod (H v), hr_cast v, hr_cast u,
          Int.emod_emod, Int.emod_emod]
    rw [Int.emod_eq_of_lt hΔ_nn hΔ_lt] at hmod_eq
    have : (((r v + 2 * M - r u) % (2 * M) : ℕ) : ℤ) =
        ((r v + 2 * M - r u : ℕ) : ℤ) % (2 * (M : ℤ)) := by push_cast; rfl
    rw [this, hmod_eq]
  refine ⟨r, hr0, hr_lt, hr_bar, ?_, ?_, ?_⟩
  · intro p u v hp hsgn
    have hb := hΔ_bounds hp
    have hmod := hΔ_eq_mod hp
    have hw0 : swt u v = 0 := by rw [swt_of_edgeOn hp, wt_of_edgeOn hp, if_pos hsgn, mul_zero]
    have hw1 : 1 ≤ swt v (bar u) := by
      have := swt_to_bar_add hp; have := one_le_acoef p; omega
    omega
  · intro p u v hp hsgn
    have hb := hΔ_bounds hp
    have hmod := hΔ_eq_mod hp
    have hw1 : 1 ≤ swt u v := by
      rw [swt_of_edgeOn hp, wt_of_edgeOn hp, if_neg hsgn, mul_one]; exact one_le_acoef p
    have hw0 : swt v (bar u) = 0 := by
      have h1 := swt_to_bar_add hp
      have h2 : swt u v = acoef p := by
        rw [swt_of_edgeOn hp, wt_of_edgeOn hp, if_neg hsgn, mul_one]
      omega
    omega
  · intro u v hp hsgn
    have hb := hΔ_bounds hp
    have hmod := hΔ_eq_mod hp
    have hw0 : swt u v = 0 := by rw [swt_of_edgeOn hp, wt_of_edgeOn hp, if_pos hsgn, mul_zero]
    have hw1 : swt v (bar u) = (apexCoef S : ℤ) := by
      have := swt_to_bar_add hp; rw [acoef_pt] at this; omega
    omega


end SBellmanFord

lemma snat_add_mod_two_mul {x M : ℕ} (hx : x < 2 * M) :
    (x + M) % (2 * M) = if x < M then x + M else x - M := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt (by omega)
  · have h1 : x + M = (x - M) + 2 * M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma snat_sub_mod_two_mul {a b M : ℕ} (ha : a < 2 * M) (hb : b < 2 * M) :
    (b + 2 * M - a) % (2 * M) = if a ≤ b then b - a else b + 2 * M - a := by
  split_ifs with hle
  · have h1 : b + 2 * M - a = (b - a) + 2 * M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-! ### Patch 3: `TBConfig` extraction from a normalized label with the apex first -/

/-- `exists_tbConfig_of_one_turn` with the label `r` supplied. If `pt` sees every other site at
label `≤ 1`, then `pt` is the minimum and index `0` sees every later index at label `≤ 1`. -/
theorem tbConfig_of_label {α : ℝ} {M : ℕ} {S : Finset ℂ}
    (hM : 2 ≤ M) (hα : 0 < α) (hB : StrictAngleBound α S) (r : V S → ℕ)
    (hr_lt : ∀ v, r v < 2 * M) (hr_bar : ∀ v, r (bar v) = (r v + M) % (2 * M))
    (hsame : ∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u = sgn p v →
        (r v + 2 * M - r u) % (2 * M) ≤ M - 2)
    (hopp : ∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u ≠ sgn p v →
        2 ≤ (r v + 2 * M - r u) % (2 * M) ∧ (r v + 2 * M - r u) % (2 * M) ≤ M)
    (pt : S) (hsmall : ∀ (y : S) (h : pt ≠ y), r ⟨(pt, y), h⟩ ≤ 1) :
    ∃ C : TBConfig S.card M, ∃ h0 : 0 < S.card,
      ∀ j : Fin S.card, (⟨0, h0⟩ : Fin S.card) < j → (C.a ⟨0, h0⟩ j).val ≤ 1 := by
  classical
  have hnoPi := strictAngleBound_lt_pi hα hB
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨pt, pt.2⟩

  let ltR : S → S → Prop := fun x y => ∃ h : x ≠ y, r ⟨(x, y), h⟩ < M
  have hlt_asymm : ∀ x y : S, ltR x y → ¬ ltR y x := by
    rintro x y ⟨hxy, hlt⟩ ⟨hyx, hlt'⟩
    have hbar := hr_bar ⟨(x, y), hxy⟩
    have hveq : bar (⟨(x, y), hxy⟩ : V S) = ⟨(y, x), hyx⟩ := rfl
    rw [hveq, snat_add_mod_two_mul (hr_lt ⟨(x, y), hxy⟩), if_pos hlt] at hbar
    omega
  have hlt_trich : ∀ x y : S, x ≠ y → ltR x y ∨ ltR y x := by
    intro x y hxy
    by_cases h : r ⟨(x, y), hxy⟩ < M
    · exact Or.inl ⟨hxy, h⟩
    · right
      refine ⟨hxy.symm, ?_⟩
      have hbar := hr_bar ⟨(x, y), hxy⟩
      have hveq : bar (⟨(x, y), hxy⟩ : V S) = ⟨(y, x), hxy.symm⟩ := rfl
      have hlt2 := hr_lt ⟨(x, y), hxy⟩
      rw [hveq, snat_add_mod_two_mul hlt2, if_neg h] at hbar
      omega
  -- Core triple lemma: `ltR x y ∧ ltR y z → ltR x z ∧ TB ∧ NZ`.
  have htriple : ∀ {x y z : S} (hxy : x ≠ y) (hyz : y ≠ z),
      r ⟨(x, y), hxy⟩ < M → r ⟨(y, z), hyz⟩ < M →
      ∃ hxz : x ≠ z,
        r ⟨(x, z), hxz⟩ < M ∧
        min (r ⟨(x, y), hxy⟩) (r ⟨(y, z), hyz⟩) ≤ r ⟨(x, z), hxz⟩ ∧
        r ⟨(x, z), hxz⟩ ≤ max (r ⟨(x, y), hxy⟩) (r ⟨(y, z), hyz⟩) ∧
        (r ⟨(x, y), hxy⟩ + 2 ≤ r ⟨(y, z), hyz⟩ ∨ r ⟨(y, z), hyz⟩ + 2 ≤ r ⟨(x, y), hxy⟩) := by
    intro x y z hxy hyz rxy ryz
    have hxz : x ≠ z := by
      intro heq; subst heq
      exact hlt_asymm x y ⟨hxy, rxy⟩ ⟨hyz, ryz⟩
    let u₁ : V S := ⟨(x, y), hxy⟩
    let u₂ : V S := ⟨(y, z), hyz⟩
    let u₃ : V S := ⟨(z, x), hxz.symm⟩
    have hr1 : r u₁ < M := rxy
    have hr2 : r u₂ < M := ryz
    have hbu₃ : bar u₃ = ⟨(x, z), hxz⟩ := rfl
    have hori := triangle_uniform_orientation hnoPi hxy hyz hxz.symm
    rcases hori with ⟨hp12, hl12, hp23, hl23, hp31, hl31⟩ | ⟨hg12, hg23, hg31⟩
    · have he12 : EdgeOn y u₁ u₂ := ⟨Or.inr rfl, Or.inl rfl, hp12, hl12⟩
      have hs12 : sgn y u₁ ≠ sgn y u₂ := by simp [sgn, u₁, u₂, hxy]
      have ho12 := hopp he12 hs12
      rw [snat_sub_mod_two_mul (hr_lt u₁) (hr_lt u₂)] at ho12
      have h12_ord : r u₁ + 2 ≤ r u₂ := by
        split_ifs at ho12 with hle <;> omega
      have hd_1_b3 : 0 < dphi u₁ (bar u₃) ∧ dphi u₁ (bar u₃) < π := by
        rw [dphi_to_bar_of_lt_pi hp31 hl31]; constructor <;> linarith
      have he_1_b3 : EdgeOn x u₁ (bar u₃) := ⟨Or.inl rfl, Or.inl rfl, hd_1_b3.1, hd_1_b3.2⟩
      have hs_1_b3 : sgn x u₁ = sgn x (bar u₃) := by simp [sgn, u₁, bar, u₃]
      have hδ1 := hsame he_1_b3 hs_1_b3
      rw [snat_sub_mod_two_mul (hr_lt u₁) (hr_lt (bar u₃))] at hδ1
      have hd_b3_2 : 0 < dphi (bar u₃) u₂ ∧ dphi (bar u₃) u₂ < π := by
        have hbar_eq : dphi (bar u₃) u₂ = dphi u₃ (bar u₂) := by
          rw [← dphi_bar_bar (bar u₃) u₂, bar_bar]
        rw [hbar_eq, dphi_to_bar_of_lt_pi hp23 hl23]; constructor <;> linarith
      have he_b3_2 : EdgeOn z (bar u₃) u₂ := ⟨Or.inr rfl, Or.inr rfl, hd_b3_2.1, hd_b3_2.2⟩
      have hs_b3_2 : sgn z (bar u₃) = sgn z u₂ := by
        simp [sgn, bar, u₃, u₂, hxz, hyz]
      have hδ2 := hsame he_b3_2 hs_b3_2
      rw [snat_sub_mod_two_mul (hr_lt (bar u₃)) (hr_lt u₂)] at hδ2
      have hr_b3 := hr_lt (bar u₃)
      have hbetween : r u₁ ≤ r (bar u₃) ∧ r (bar u₃) ≤ r u₂ := by
        split_ifs at hδ1 <;> split_ifs at hδ2 <;> omega
      refine ⟨hxz, ?_, ?_, ?_, Or.inl h12_ord⟩
      · rw [← hbu₃]; omega
      · rw [← hbu₃]; exact le_trans (min_le_left _ _) hbetween.1
      · rw [← hbu₃]; exact le_trans hbetween.2 (le_max_right _ _)
    · have hp21 : 0 < dphi u₂ u₁ := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith [dphi_lt_two_pi u₁ u₂]
      have hl21 : dphi u₂ u₁ < π := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith
      have hp32 : 0 < dphi u₃ u₂ := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith [dphi_lt_two_pi u₂ u₃]
      have hl32 : dphi u₃ u₂ < π := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith
      have hp13 : 0 < dphi u₁ u₃ := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith [dphi_lt_two_pi u₃ u₁]
      have hl13 : dphi u₁ u₃ < π := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith
      have he21 : EdgeOn y u₂ u₁ := ⟨Or.inl rfl, Or.inr rfl, hp21, hl21⟩
      have hs21 : sgn y u₂ ≠ sgn y u₁ := by simp [sgn, u₁, u₂, hxy]
      have ho21 := hopp he21 hs21
      rw [snat_sub_mod_two_mul (hr_lt u₂) (hr_lt u₁)] at ho21
      have h21_ord : r u₂ + 2 ≤ r u₁ := by
        split_ifs at ho21 with hle <;> omega
      have hd_2_b3 : 0 < dphi u₂ (bar u₃) ∧ dphi u₂ (bar u₃) < π := by
        rw [dphi_to_bar_of_lt_pi hp32 hl32]; constructor <;> linarith
      have he_2_b3 : EdgeOn z u₂ (bar u₃) := ⟨Or.inr rfl, Or.inr rfl, hd_2_b3.1, hd_2_b3.2⟩
      have hs_2_b3 : sgn z u₂ = sgn z (bar u₃) := by simp [sgn, u₂, bar, u₃, hyz, hxz]
      have hδ1 := hsame he_2_b3 hs_2_b3
      rw [snat_sub_mod_two_mul (hr_lt u₂) (hr_lt (bar u₃))] at hδ1
      have hd_b3_1 : 0 < dphi (bar u₃) u₁ ∧ dphi (bar u₃) u₁ < π := by
        have hbar_eq : dphi (bar u₃) u₁ = dphi u₃ (bar u₁) := by
          rw [← dphi_bar_bar (bar u₃) u₁, bar_bar]
        rw [hbar_eq, dphi_to_bar_of_lt_pi hp13 hl13]; constructor <;> linarith
      have he_b3_1 : EdgeOn x (bar u₃) u₁ := ⟨Or.inl rfl, Or.inl rfl, hd_b3_1.1, hd_b3_1.2⟩
      have hs_b3_1 : sgn x (bar u₃) = sgn x u₁ := by simp [sgn, bar, u₃, u₁]
      have hδ2 := hsame he_b3_1 hs_b3_1
      rw [snat_sub_mod_two_mul (hr_lt (bar u₃)) (hr_lt u₁)] at hδ2
      have hr_b3 := hr_lt (bar u₃)
      have hbetween : r u₂ ≤ r (bar u₃) ∧ r (bar u₃) ≤ r u₁ := by
        split_ifs at hδ1 <;> split_ifs at hδ2 <;> omega
      refine ⟨hxz, ?_, ?_, ?_, Or.inr h21_ord⟩
      · rw [← hbu₃]; omega
      · rw [← hbu₃]; exact le_trans (min_le_right _ _) hbetween.1
      · rw [← hbu₃]; exact le_trans hbetween.2 (le_max_left _ _)
  have hlt_trans : ∀ x y z : S, ltR x y → ltR y z → ltR x z := by
    rintro x y z ⟨hxy, rxy⟩ ⟨hyz, ryz⟩
    obtain ⟨hxz, rxz, _, _, _⟩ := htriple hxy hyz rxy ryz
    exact ⟨hxz, rxz⟩
  let _ : LinearOrder S :=
    { le := fun x y => x = y ∨ ltR x y
      lt := ltR
      le_refl := fun x => Or.inl rfl
      le_trans := fun x y z h1 h2 => by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (hlt_trans x y z h1 h2)
      lt_iff_le_not_ge := fun x y => by
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · exact h.1 rfl
          · exact hlt_asymm x y h h'
        · rintro ⟨rfl | h, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact h
      le_antisymm := fun x y h1 h2 => by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact absurd h2 (hlt_asymm x y h1)
      le_total := fun x y => by
        by_cases h : x = y
        · exact Or.inl (Or.inl h)
        · rcases hlt_trich x y h with hlt | hgt
          · exact Or.inl (Or.inr hlt)
          · exact Or.inr (Or.inr hgt)
      toDecidableLE := Classical.decRel _ }
  let eInv : Fin S.card ≃o S := Fintype.orderIsoFinOfCardEq S (Fintype.card_coe S)
  have hlt_eInv : ∀ {i j : Fin S.card}, i < j → ltR (eInv i) (eInv j) := fun hij =>
    eInv.strictMono hij
  let a : Fin S.card → Fin S.card → Fin M := fun i j =>
    if h : i < j then
      ⟨r ⟨(eInv i, eInv j), (hlt_eInv h).1⟩, (hlt_eInv h).2⟩
    else ⟨0, by omega⟩
  refine ⟨⟨a, ?_, ?_, ?_, ?_⟩, hpos, ?_⟩
  · -- (TB)
    intro i j k hij hjk
    have hik : i < k := lt_trans hij hjk
    have h1 := hlt_eInv hij
    have h2 := hlt_eInv hjk
    obtain ⟨hxz, _, hlo, hhi, _⟩ := htriple h1.1 h2.1 h1.2 h2.2
    simp only [a, dif_pos hij, dif_pos hjk, dif_pos hik]
    exact ⟨hlo, hhi⟩
  · -- (NZ)
    intro i j k hij hjk
    have h1 := hlt_eInv hij
    have h2 := hlt_eInv hjk
    obtain ⟨_, _, _, _, hnz⟩ := htriple h1.1 h2.1 h1.2 h2.2
    simp only [a, dif_pos hij, dif_pos hjk]
    exact hnz
  · -- (WAR)
    intro j k₁ k₂ h1 h2 ⟨ha1, ha2⟩
    simp only [a, dif_pos h1, dif_pos h2] at ha1 ha2
    let u : V S := ⟨(eInv j, eInv k₁), (hlt_eInv h1).1⟩
    let v : V S := ⟨(eInv j, eInv k₂), (hlt_eInv h2).1⟩
    have hru : r u = 0 := ha1
    have hrv : r v = M - 1 := ha2
    have hne : u ≠ v := by intro heq; rw [heq] at hru; omega
    have hnb : v ≠ bar u := by
      intro heq
      have h1st : v.1.1 = (bar u).1.1 := congrArg (fun x : V S => x.1.1) heq
      change eInv j = eInv k₁ at h1st
      exact (hlt_eInv h1).1 h1st
    have hd := dphi_ne_zero_ne_pi_of_lt_pi hnoPi (p := eInv j) (u := u) (v := v)
      (Or.inl rfl) (Or.inl rfl) hne hnb
    have hs : sgn (eInv j) u = sgn (eInv j) v := by simp [sgn, u, v]
    rcases lt_or_gt_of_ne hd.2 with hlt | hgt
    · have hpos : 0 < dphi u v := lt_of_le_of_ne (dphi_nonneg u v) (Ne.symm hd.1)
      have hb := hsame (p := eInv j) (u := u) (v := v) ⟨Or.inl rfl, Or.inl rfl, hpos, hlt⟩ hs
      rw [snat_sub_mod_two_mul (hr_lt u) (hr_lt v), hru, hrv] at hb
      split_ifs at hb <;> omega
    · have hpos : 0 < dphi v u := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith [dphi_lt_two_pi u v]
      have hlt' : dphi v u < π := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith
      have hb := hsame (p := eInv j) (u := v) (v := u) ⟨Or.inl rfl, Or.inl rfl, hpos, hlt'⟩ hs.symm
      rw [snat_sub_mod_two_mul (hr_lt v) (hr_lt u), hru, hrv] at hb
      split_ifs at hb <;> omega
  · -- (WAL)
    intro i₁ i₂ j h1 h2 ⟨ha1, ha2⟩
    simp only [a, dif_pos h1, dif_pos h2] at ha1 ha2
    let u : V S := ⟨(eInv i₁, eInv j), (hlt_eInv h1).1⟩
    let v : V S := ⟨(eInv i₂, eInv j), (hlt_eInv h2).1⟩
    have hru : r u = 0 := ha1
    have hrv : r v = M - 1 := ha2
    have hne : u ≠ v := by intro heq; rw [heq] at hru; omega
    have hnb : v ≠ bar u := by
      intro heq
      have h2nd : v.1.2 = (bar u).1.2 := congrArg (fun x : V S => x.1.2) heq
      change eInv j = eInv i₁ at h2nd
      exact (hlt_eInv h1).1 h2nd.symm
    have hd := dphi_ne_zero_ne_pi_of_lt_pi hnoPi (p := eInv j) (u := u) (v := v)
      (Or.inr rfl) (Or.inr rfl) hne hnb
    have hs : sgn (eInv j) u = sgn (eInv j) v := by
      simp [sgn, u, v, (hlt_eInv h1).1, (hlt_eInv h2).1]
    rcases lt_or_gt_of_ne hd.2 with hlt | hgt
    · have hpos : 0 < dphi u v := lt_of_le_of_ne (dphi_nonneg u v) (Ne.symm hd.1)
      have hb := hsame (p := eInv j) (u := u) (v := v) ⟨Or.inr rfl, Or.inr rfl, hpos, hlt⟩ hs
      rw [snat_sub_mod_two_mul (hr_lt u) (hr_lt v), hru, hrv] at hb
      split_ifs at hb <;> omega
    · have hpos : 0 < dphi v u := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith [dphi_lt_two_pi u v]
      have hlt' : dphi v u < π := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith
      have hb := hsame (p := eInv j) (u := v) (v := u) ⟨Or.inr rfl, Or.inr rfl, hpos, hlt'⟩ hs.symm
      rw [snat_sub_mod_two_mul (hr_lt v) (hr_lt u), hru, hrv] at hb
      split_ifs at hb <;> omega
  · intro j hj
    have hfirst : eInv ⟨0, hpos⟩ = pt := by
      by_contra hne
      have hi : eInv (eInv.symm pt) = pt := eInv.apply_symm_apply pt
      have hi0 : (⟨0, hpos⟩ : Fin S.card) < eInv.symm pt := by
        refine lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _)) ?_
        intro h; rw [h, hi] at hne; exact hne rfl
      have hl := hlt_eInv hi0
      rw [hi] at hl
      have hne' : pt ≠ eInv ⟨0, hpos⟩ := fun h => hne h.symm
      exact hlt_asymm _ _ hl ⟨hne', by have := hsmall (eInv ⟨0, hpos⟩) hne'; omega⟩
    have key : ∀ (x y : S) (h : x ≠ y), x = pt → r ⟨(x, y), h⟩ ≤ 1 := by
      rintro x y h rfl; exact hsmall y h
    show (a ⟨0, hpos⟩ j).val ≤ 1
    simp only [a, dif_pos hj]
    exact key _ _ _ hfirst


lemma cong2Pi_arg_of_polar {z : ℂ} {r t : ℝ} (hr : 0 < r)
    (hz : z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) : Cong2Pi (Complex.arg z) t := by
  rw [cong2Pi_iff_exp_eq]
  have hn : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hn] at h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply mul_left_cancel₀ hr'
  rw [h, hz]

/-- For `u = (p, a)`, `v = (p, b)` with polar angles `t_a ≤ t_b < t_a + 2π`,
`dphi u v = t_b - t_a`. -/
lemma dphi_eq_of_polar {S : Finset ℂ} {p a b : S} (hpa : p ≠ a) (hpb : p ≠ b) {ta tb : ℝ}
    (ha : Cong2Pi (Complex.arg ((a : ℂ) - p)) ta) (hb : Cong2Pi (Complex.arg ((b : ℂ) - p)) tb)
    (h1 : ta ≤ tb) (h2 : tb < ta + 2 * π) :
    dphi (⟨(p, a), hpa⟩ : V S) ⟨(p, b), hpb⟩ = tb - ta := by
  show toIcoMod Real.two_pi_pos 0
      ((Complex.arg ((b : ℂ) - p) - π / 2) - (Complex.arg ((a : ℂ) - p) - π / 2)) = tb - ta
  have hc : Cong2Pi ((Complex.arg ((b : ℂ) - p) - π / 2) - (Complex.arg ((a : ℂ) - p) - π / 2))
      (tb - ta) := by
    have h := cong2Pi_sub hb ha
    have heq : (Complex.arg ((b : ℂ) - p) - π / 2) - (Complex.arg ((a : ℂ) - p) - π / 2) =
        Complex.arg ((b : ℂ) - p) - Complex.arg ((a : ℂ) - p) := by ring
    rw [heq]; exact h
  rw [toIcoMod_eq_of_cong2Pi hc, toIcoMod_eq_self]
  exact ⟨by linarith, by linarith⟩

end Erdos504.Crossing

namespace Erdos504

open Crossing

/-! ### Part A: `ONE-SHARP_{3U+1}` -/

/-- `p ∈ Q` is a strictly `π / n`-sharp apex: every ray `p → x` (`x ∈ Q`, `x ≠ p`) has its
polar angle in one open arc `(θ₀, θ₀ + π / n)`. -/
def IsSharpApex (n : ℕ) (Q : Finset ℂ) (p : ℂ) : Prop :=
  p ∈ Q ∧ ∃ θ₀ : ℝ, ∀ x ∈ Q, x ≠ p → ∃ t ∈ Set.Ioo θ₀ (θ₀ + π / n), ∃ r : ℝ, 0 < r ∧
    x - p = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

/-- **`ONE-SHARP_{3U+1}` (`CANDIDATE-NS`).** A valid level-`n` set (`n ≥ 3`) with a strictly
`π / n`-sharp apex has at most `3 * 2 ^ (n - 3) + 1` points.

Weight the crossing graph by `w* = c_x · wt` with `c_p = n - 1` at the apex (`ApexBound` holds
because the apex aperture is `< π / n`), normalize the label so the most clockwise ray `p → x₀`
has label `0`, read off `r (p, x) ≤ M - 2(n - 1) = 1`, and apply Sean Hiseman `Theorem 5.2`. -/
theorem card_le_three_mul_add_one_of_sharp_apex {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p : ℂ} (hp : IsSharpApex n Q p) :
    Q.card ≤ 3 * 2 ^ (n - 3) + 1 := by
  classical
  have hU : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow
  by_cases hsmall : Q.card ≤ 2
  · omega
  push Not at hsmall
  obtain ⟨hpQ, θ₀, hθ⟩ := hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : (0 : ℝ) < π / n := div_pos Real.pi_pos hnpos
  have hπn : π / n < π := by
    rw [div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos]
  let pt : Q := ⟨p, hpQ⟩
  have hpol : ∀ x : Q, x ≠ pt → ∃ t : ℝ, θ₀ < t ∧ t < θ₀ + π / n ∧
      Cong2Pi (Complex.arg ((x : ℂ) - (pt : ℂ))) t := by
    intro x hx
    have hxp : (x : ℂ) ≠ p := fun h => hx (Subtype.ext h)
    obtain ⟨t, ⟨ht1, ht2⟩, r, hr, hxr⟩ := hθ x x.2 hxp
    exact ⟨t, ht1, ht2, cong2Pi_arg_of_polar hr hxr⟩
  choose! τ hτ1 hτ2 hτc using hpol
  have hnoPi := strictAngleBound_lt_pi hα hB
  have hpair : ∀ a b : Q, a ≠ pt → b ≠ pt → a ≠ b → τ a ≤ τ b →
      ∀ (hpa : pt ≠ a) (hpb : pt ≠ b),
        0 < dphi (⟨(pt, a), hpa⟩ : V Q) ⟨(pt, b), hpb⟩ ∧
        dphi (⟨(pt, a), hpa⟩ : V Q) ⟨(pt, b), hpb⟩ < π / n := by
    intro a b ha hb hab hle hpa hpb
    have hd := dphi_eq_of_polar (S := Q) hpa hpb (hτc a ha) (hτc b hb) hle
      (by linarith [hτ1 a ha, hτ2 b hb])
    have huv : (⟨(pt, a), hpa⟩ : V Q) ≠ ⟨(pt, b), hpb⟩ := fun h =>
      hab (congrArg (fun x : V Q => x.1.2) h)
    have hnb : (⟨(pt, b), hpb⟩ : V Q) ≠ bar ⟨(pt, a), hpa⟩ := fun h =>
      hpa (congrArg (fun x : V Q => x.1.1) h)
    have hne := dphi_ne_zero_ne_pi_of_lt_pi hnoPi (p := pt) (Or.inl rfl) (Or.inl rfl) huv hnb
    rw [hd] at hne ⊢
    refine ⟨lt_of_le_of_ne (by linarith) (Ne.symm hne.1), ?_⟩
    linarith [hτ1 a ha, hτ2 b hb]
  let _ : Apex Q := ⟨pt, n - 1, by omega⟩
  have hcoef : ((apexCoef Q : ℕ) : ℝ) = (n : ℝ) - 1 := by
    show (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1
    rw [Nat.cast_sub (by omega)]; norm_num
  have hangle : ∀ a b : Q, a ≠ pt → b ≠ pt → a ≠ b → τ a ≤ τ b →
      EuclideanGeometry.angle (a : ℂ) (pt : ℂ) (b : ℂ) < π / n := by
    intro a b ha hb hab hle
    obtain ⟨hpos, hlt⟩ := hpair a b ha hb hab hle (Ne.symm ha) (Ne.symm hb)
    have hang := angle_eq_of_dphi_lt_pi (p := pt) (u := ⟨(pt, a), Ne.symm ha⟩)
      (v := ⟨(pt, b), Ne.symm hb⟩) (Or.inl rfl) (Or.inl rfl) hpos (lt_trans hlt hπn)
    have hoa : other pt (⟨(pt, a), Ne.symm ha⟩ : V Q) = a := by simp [other]
    have hob : other pt (⟨(pt, b), Ne.symm hb⟩ : V Q) = b := by simp [other]
    have hs : sgn pt (⟨(pt, a), Ne.symm ha⟩ : V Q) = sgn pt ⟨(pt, b), Ne.symm hb⟩ := rfl
    rw [hoa, hob, if_pos hs] at hang
    rw [hang]; exact hlt
  have hA : ApexBound (π / n) Q := by
    intro a b ha hb hab
    have htarget : π - ((apexCoef Q : ℕ) : ℝ) * (π / n) = π / n := by
      rw [hcoef]; field_simp; ring
    rw [htarget]
    rcases le_total (τ a) (τ b) with hle | hle
    · exact hangle a b ha hb hab hle
    · rw [EuclideanGeometry.angle_comm]; exact hangle b a hb ha (Ne.symm hab) hle
  have hMα : 2 * π ≤ (((2 * n - 1 : ℕ) : ℝ) + 1) * (π / n) := by
    have h : (((2 * n - 1 : ℕ) : ℝ) + 1) * (π / n) = 2 * π := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    rw [h]
  have hOne : Walk.SOneTurnBound (2 * n - 1) Q := fun q hq =>
    Walk.sbase_winding_one hα hMα hB hA q hq
  obtain ⟨b₀, hb₀Q, hb₀p⟩ := Finset.exists_mem_ne (show 1 < Q.card by omega) p
  have hne : ((Finset.univ : Finset Q).filter (· ≠ pt)).Nonempty :=
    ⟨⟨b₀, hb₀Q⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hb₀p (congrArg Subtype.val h)⟩⟩
  obtain ⟨x₀, hx₀mem, hx₀min⟩ := Finset.exists_min_image _ τ hne
  have hx₀ne : x₀ ≠ pt := (Finset.mem_filter.mp hx₀mem).2
  obtain ⟨r, hr0, hr_lt, hr_bar, hsame, hopp, hap⟩ :=
    sexists_antipodal_label_of_one_turn (M := 2 * n - 1) (by omega) hα hB hOne
      ⟨(pt, x₀), Ne.symm hx₀ne⟩
  have hr0' : ∀ h : pt ≠ x₀, r ⟨(pt, x₀), h⟩ = 0 := fun _ => hr0
  have hsmall_r : ∀ (y : Q) (h : pt ≠ y), r ⟨(pt, y), h⟩ ≤ 1 := by
    intro y h
    by_cases hy : y = x₀
    · subst hy; rw [hr0' h]; omega
    · have hle : τ x₀ ≤ τ y :=
        hx₀min y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩)
      obtain ⟨hpos, hlt⟩ := hpair x₀ y hx₀ne (Ne.symm h) (fun h' => hy h'.symm) hle
        (Ne.symm hx₀ne) h
      have hedge : EdgeOn (apexPt Q) (⟨(pt, x₀), Ne.symm hx₀ne⟩ : V Q) ⟨(pt, y), h⟩ :=
        ⟨Or.inl rfl, Or.inl rfl, hpos, lt_trans hlt hπn⟩
      have h1 := hap hedge rfl
      rw [hr0' (Ne.symm hx₀ne)] at h1
      have hmod : (r ⟨(pt, y), h⟩ + 2 * (2 * n - 1) - 0) % (2 * (2 * n - 1)) =
          r ⟨(pt, y), h⟩ := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (hr_lt _)]
      rw [hmod] at h1
      have hc : (apexCoef Q : ℕ) = n - 1 := rfl
      rw [hc] at h1
      omega
  obtain ⟨C, h0, hC⟩ := tbConfig_of_label (by omega) hα hB r hr_lt hr_bar hsame hopp pt hsmall_r
  exact TBConfig.card_le_three_mul_add_one_of_apex hn C h0 hC


end Erdos504

