import Erdos504.Angles

/-!
# Unified Crossing-Graph Potential and Combinatorial Reduction

Given a finite planar point set `S : Finset ℂ`, an integer `M ≥ 2`, and an angular deficit
`α ∈ (0, π)` with `2π ≤ (M + 1) * α`, suppose every distinct triple `x, z, y ∈ S` satisfies
`∠ x z y < π - α`.

We build the directed crossing graph on ordered pairs `V S`:
- `Edge u v` holds when `u, v` share a point `p ∈ S` and `0 < dphi u v < π`.
- `wt u v : ℤ` is `1` if `sgn p u ≠ sgn p v` (forcing `dphi u v > α`) and `0` otherwise.

By piecewise-sine-wave uncrossing (IVT on `Y(t + 2π) - Y(t)` and edge-splitting with the
weight triangle inequality), every closed directed walk satisfies `wtSum ≤ M * winding`.
Bellman–Ford produces an integer potential `ψ`, whose antipodal symmetrization
`H v := -ψ v - ψ (bar v) + M * half v` reduces mod `2M` to an antipodal labeling
`r : V S → ℕ` (`< 2M`) inducing a `TBConfig S.card M`.

Immediate corollaries proved here:
- `TBConfig.card_le_two_pow_of_even`: for even `M = 2k`, `N ≤ 2 ^ k`.
- `first_band_lower`: for `n ≥ 2` and `|S| > 2^(n-1)`, `∃ ∠ ≥ (1 - 2/(2n-1))π`.
- `szekeres_lower_bound`: for `n ≥ 1` and `|S| > 2^n`, `∃ ∠ ≥ (1 - 1/n)π`.
- `second_band_to_tb`: for `n ≥ 2`, strict bound `< (1 - 1/n)π` yields `TBConfig S.card (2n - 1)`.
-/

open scoped Real EuclideanGeometry

namespace Erdos504.Crossing

lemma wave_congr (p : ℂ) {a b : ℝ} (h : Cong2Pi a b) : wave p a = wave p b := by
  rw [wave_eq, wave_eq, cos_eq_of_cong2Pi h, sin_eq_of_cong2Pi h]

/-! ### 1. Directed Crossing Graph and Edge Weights -/

/-- Directed edge on a shared point `p ∈ S` with forward increment `0 < dphi u v < π`. -/
def EdgeOn {S : Finset ℂ} (p : S) (u v : V S) : Prop :=
  Inc p u ∧ Inc p v ∧ 0 < dphi u v ∧ dphi u v < π

/-- Directed edge in the crossing graph. -/
def Edge {S : Finset ℂ} (u v : V S) : Prop :=
  ∃ p : S, EdgeOn p u v

lemma edgeOn_ne {S : Finset ℂ} {p : S} {u v : V S} (h : EdgeOn p u v) : u ≠ v := by
  intro heq; subst heq
  have := dphi_self u
  linarith [h.2.2.1]

lemma edgeOn_ne_bar {S : Finset ℂ} {p : S} {u v : V S} (h : EdgeOn p u v) : v ≠ bar u := by
  intro heq; subst heq
  have hc : Cong2Pi (dphi u (bar u)) π := by
    have h1 := cong2Pi_dphi u (bar u)
    have h2 := cong2Pi_crossAng_bar u
    have h3 : Cong2Pi (crossAng (bar u) - crossAng u) π := by
      have := cong2Pi_sub h2 (cong2Pi_refl (crossAng u))
      simpa using this
    exact cong2Pi_trans h1 h3
  have hpi : dphi u (bar u) = π :=
    eq_of_cong2Pi_of_abs_lt hc (by
      rw [abs_lt]; constructor <;> linarith [h.2.2.1, h.2.2.2, Real.pi_pos])
  linarith [h.2.2.2]

lemma edgeOn_unique {S : Finset ℂ} {p q : S} {u v : V S}
    (hp : EdgeOn p u v) (hq : EdgeOn q u v) : p = q := by
  by_contra hpq
  have hne := edgeOn_ne hp
  have hnb := edgeOn_ne_bar hp
  rcases hp.1 with hp1 | hp2 <;> rcases hq.1 with hq1 | hq2
  · exact hpq (hp1.symm.trans hq1)
  · rcases hp.2.1 with hpv1 | hpv2 <;> rcases hq.2.1 with hqv1 | hqv2
    · exact hpq (hpv1.symm.trans hqv1)
    · exact hne (Subtype.ext (Prod.ext (hp1.trans hpv1.symm) (hq2.trans hqv2.symm)))
    · exact hnb (Subtype.ext (Prod.ext (hqv1.trans hq2.symm) (hpv2.trans hp1.symm)))
    · exact hpq (hpv2.symm.trans hqv2)
  · rcases hp.2.1 with hpv1 | hpv2 <;> rcases hq.2.1 with hqv1 | hqv2
    · exact hpq (hpv1.symm.trans hqv1)
    · exact hnb (Subtype.ext (Prod.ext (hpv1.trans hp2.symm) (hqv2.trans hq1.symm)))
    · exact hne (Subtype.ext (Prod.ext (hq1.trans hqv1.symm) (hp2.trans hpv2.symm)))
    · exact hpq (hpv2.symm.trans hqv2)
  · exact hpq (hp2.symm.trans hq2)

lemma edge_bar {S : Finset ℂ} {u v : V S} (h : Edge u v) : Edge (bar u) (bar v) := by
  rcases h with ⟨p, hp1, hp2, hpos, hlt⟩
  exact ⟨p, inc_bar hp1, inc_bar hp2, by rwa [dphi_bar_bar], by rwa [dphi_bar_bar]⟩

lemma edge_to_bar {S : Finset ℂ} {p : S} {u v : V S} (h : EdgeOn p u v) :
    EdgeOn p v (bar u) := by
  refine ⟨h.2.1, inc_bar h.1, ?_, ?_⟩
  · rw [dphi_to_bar_of_lt_pi h.2.2.1 h.2.2.2]; linarith [h.2.2.2]
  · rw [dphi_to_bar_of_lt_pi h.2.2.1 h.2.2.2]; linarith [h.2.2.1]

/-- The unique shared point of an edge `u → v`. -/
noncomputable def edgePt {S : Finset ℂ} {u v : V S} (h : Edge u v) : S :=
  Classical.choose h

lemma edgePt_spec {S : Finset ℂ} {u v : V S} (h : Edge u v) : EdgeOn (edgePt h) u v :=
  Classical.choose_spec h

lemma edgePt_eq {S : Finset ℂ} {p : S} {u v : V S} (h : Edge u v) (hp : EdgeOn p u v) :
    edgePt h = p :=
  edgeOn_unique (edgePt_spec h) hp

/-- Integer edge weight: `1` if `u, v` have opposite sign at their shared point, else `0`. -/
noncomputable def wt {S : Finset ℂ} (u v : V S) : ℤ := by
  classical
  exact if h : Edge u v then
    if sgn (edgePt h) u = sgn (edgePt h) v then 0 else 1
  else 0

lemma wt_of_edgeOn {S : Finset ℂ} {p : S} {u v : V S} (hp : EdgeOn p u v) :
    wt u v = if sgn p u = sgn p v then 0 else 1 := by
  have h : Edge u v := ⟨p, hp⟩
  rw [wt, dif_pos h, edgePt_eq h hp]

lemma wt_nonneg {S : Finset ℂ} (u v : V S) : 0 ≤ wt u v := by
  unfold wt; split_ifs <;> norm_num

lemma wt_bar {S : Finset ℂ} {u v : V S} (h : Edge u v) : wt (bar u) (bar v) = wt u v := by
  rcases h with ⟨p, hp⟩
  have hbar : EdgeOn p (bar u) (bar v) :=
    ⟨inc_bar hp.1, inc_bar hp.2.1, by rw [dphi_bar_bar]; exact hp.2.2.1,
     by rw [dphi_bar_bar]; exact hp.2.2.2⟩
  rw [wt_of_edgeOn hp, wt_of_edgeOn hbar, sgn_bar hp.1, sgn_bar hp.2.1]
  cases sgn p u <;> cases sgn p v <;> rfl

lemma wt_to_bar_add {S : Finset ℂ} {p : S} {u v : V S} (hp : EdgeOn p u v) :
    wt u v + wt v (bar u) = 1 := by
  rw [wt_of_edgeOn hp, wt_of_edgeOn (edge_to_bar hp), sgn_bar hp.1]
  cases sgn p u <;> cases sgn p v <;> norm_num

lemma wt_tri {S : Finset ℂ} {p : S} {a b c : V S}
    (hab : EdgeOn p a b) (hbc : EdgeOn p b c) (hac : EdgeOn p a c) :
    wt a c ≤ wt a b + wt b c := by
  rw [wt_of_edgeOn hab, wt_of_edgeOn hbc, wt_of_edgeOn hac]
  cases sgn p a <;> cases sgn p b <;> cases sgn p c <;> norm_num

/-! ### 2. Angle Bound Consequences -/

/-- Uniform strict angle bound `∠ x z y < π - α` on all distinct triples of `S`. -/
def StrictAngleBound (α : ℝ) (S : Finset ℂ) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
    EuclideanGeometry.angle x z y < π - α

lemma strictAngleBound_lt_pi {α : ℝ} {S : Finset ℂ} (hα : 0 < α) (hB : StrictAngleBound α S) :
    ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < π := fun x hx z hz y hy h1 h2 h3 =>
  lt_trans (hB x hx z hz y hy h1 h2 h3) (by linarith)

lemma dphi_gt_alpha_of_wt_one {α : ℝ} {S : Finset ℂ} (_hα : 0 < α) (hB : StrictAngleBound α S)
    {u v : V S} (he : Edge u v) (hw : wt u v = 1) : α < dphi u v := by
  rcases he with ⟨p, hp⟩
  rw [wt_of_edgeOn hp] at hw
  have hsgn : sgn p u ≠ sgn p v := by
    intro h; rw [if_pos h] at hw; omega
  have hang := angle_eq_of_dphi_lt_pi hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  rw [if_neg hsgn] at hang
  have hne_o : other p u ≠ other p v := by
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
  have hlt := hB (other p u : ℂ) (other p u).2 (p : ℂ) p.2 (other p v : ℂ) (other p v).2
    (by exact_mod_cast other_ne hp.1) (by exact_mod_cast other_ne hp.2.1) (by exact_mod_cast hne_o)
  linarith

/-- If `u, v` are incident to `p` and `Cong2Pi (crossAng u) (crossAng v)` under no angle `π`,
then `u = v`. -/
lemma eq_of_inc_of_cong2Pi {α : ℝ} {S : Finset ℂ} (hα : 0 < α) (hB : StrictAngleBound α S)
    {p : S} {u v : V S} (hu : Inc p u) (hv : Inc p v)
    (hc : Cong2Pi (crossAng u) (crossAng v)) : u = v := by
  by_contra hne
  have hnoPi := strictAngleBound_lt_pi hα hB
  have hd0 : dphi u v = 0 := by
    have h1 := cong2Pi_dphi u v
    have h2 : Cong2Pi (crossAng v - crossAng u) 0 := by
      have := cong2Pi_sub (cong2Pi_symm hc) (cong2Pi_refl (crossAng u))
      simpa using this
    have h3 := cong2Pi_trans h1 h2
    exact eq_of_cong2Pi_of_abs_lt h3 (by
      rw [sub_zero, abs_of_nonneg (dphi_nonneg u v)]; exact dphi_lt_two_pi u v)
  by_cases hbar : v = bar u
  · subst hbar
    have hpi : Cong2Pi (crossAng u) (crossAng u + π) :=
      cong2Pi_trans hc (cong2Pi_crossAng_bar u)
    obtain ⟨m, hm⟩ := hpi
    have : (2 * (m : ℝ) + 1) * π = 0 := by linarith
    have hm' : 2 * (m : ℝ) + 1 = 0 := (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
    have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast hm'
    omega
  · exact (dphi_ne_zero_ne_pi_of_lt_pi hnoPi hu hv hne hbar).1 hd0

/-- Two points `p ≠ q` have `wave p t = wave q t` iff `t` matches `crossAng (p, q)` or `(q, p)`. -/
lemma wave_eq_iff_cong2Pi {S : Finset ℂ} {p q : S} (hpq : p ≠ q) (t : ℝ) :
    wave (p : ℂ) t = wave (q : ℂ) t ↔
      Cong2Pi t (crossAng (⟨(p, q), hpq⟩ : V S)) ∨
      Cong2Pi t (crossAng (⟨(q, p), hpq.symm⟩ : V S)) := by
  have hne : (q : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
  have hnorm : 0 < ‖(q : ℂ) - (p : ℂ)‖ := norm_pos_iff.mpr hne
  have hsub : wave (q : ℂ) t - wave (p : ℂ) t =
      ‖(q : ℂ) - (p : ℂ)‖ * Real.sin (t - crossAng (⟨(p, q), hpq⟩ : V S)) := by
    simpa [crossAng] using wave_sub (p : ℂ) (q : ℂ) t
  constructor
  · intro heq
    have h0 : ‖(q : ℂ) - (p : ℂ)‖ * Real.sin (t - crossAng (⟨(p, q), hpq⟩ : V S)) = 0 := by
      rw [← hsub, heq, sub_self]
    have hsin0 : Real.sin (t - crossAng (⟨(p, q), hpq⟩ : V S)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hnorm.ne'
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨k, hk⟩ := hsin0
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; exact ⟨m, by push_cast at hk ⊢; linarith⟩
    · right
      have hbar := cong2Pi_crossAng_bar (⟨(p, q), hpq⟩ : V S)
      have hc1 : Cong2Pi t (crossAng (⟨(p, q), hpq⟩ : V S) + π) :=
        ⟨m, by push_cast at hk ⊢; linarith⟩
      exact cong2Pi_trans hc1 (cong2Pi_symm hbar)
  · rintro (hc | hc)
    · have hsin := sin_eq_of_cong2Pi (cong2Pi_sub hc (cong2Pi_refl (crossAng (⟨(p, q), hpq⟩ : V S))))
      simp only [sub_self, Real.sin_zero] at hsin
      rw [hsin, mul_zero] at hsub; linarith
    · have hc' : Cong2Pi t (crossAng (⟨(p, q), hpq⟩ : V S) + π) :=
        cong2Pi_trans hc (cong2Pi_crossAng_bar (⟨(p, q), hpq⟩ : V S))
      have hsin := sin_eq_of_cong2Pi (cong2Pi_sub hc' (cong2Pi_refl (crossAng (⟨(p, q), hpq⟩ : V S))))
      have : crossAng (⟨(p, q), hpq⟩ : V S) + π - crossAng (⟨(p, q), hpq⟩ : V S) = π := by ring
      rw [this, Real.sin_pi] at hsin
      rw [hsin, mul_zero] at hsub; linarith

lemma wave_eq_at_crossAng {S : Finset ℂ} (v : V S) :
    wave (v.1.1 : ℂ) (crossAng v) = wave (v.1.2 : ℂ) (crossAng v) :=
  (wave_eq_iff_cong2Pi v.2 (crossAng v)).mpr (Or.inl (cong2Pi_refl _))

lemma wave_eq_of_inc {S : Finset ℂ} {p q : S} {v : V S} (hp : Inc p v) (hq : Inc q v) :
    wave (p : ℂ) (crossAng v) = wave (q : ℂ) (crossAng v) := by
  rcases hp with rfl | rfl <;> rcases hq with hq | hq
  · rw [← hq]
  · rw [← hq]; exact wave_eq_at_crossAng v
  · rw [← hq]; exact (wave_eq_at_crossAng v).symm
  · rw [← hq]

/-! ### 3. Directed Walks and Sine-Wave Uncrossing -/

/-- A directed walk in the crossing graph on `V S`. -/
inductive Walk (S : Finset ℂ) : V S → V S → Type
  | nil (u : V S) : Walk S u u
  | cons {u v w : V S} (h : Edge u v) (tail : Walk S v w) : Walk S u w

namespace Walk

def len {S : Finset ℂ} : {u w : V S} → Walk S u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ t => t.len + 1

def append {S : Finset ℂ} : {u v w : V S} → Walk S u v → Walk S v w → Walk S u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h t, q => .cons h (t.append q)

def single {S : Finset ℂ} {u v : V S} (h : Edge u v) : Walk S u v :=
  .cons h (.nil v)

noncomputable def dphiSum {S : Finset ℂ} : {u w : V S} → Walk S u w → ℝ
  | _, _, .nil _ => 0
  | _, _, @Walk.cons _ u v _ _ t => dphi u v + t.dphiSum

noncomputable def wtSum {S : Finset ℂ} : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | _, _, @Walk.cons _ u v _ _ t => wt u v + t.wtSum

lemma len_append {S : Finset ℂ} {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).len = p.len + q.len := by
  induction p with
  | nil _ => simp [append, len]
  | cons _ _ ih => simp [append, len, ih]; omega

lemma dphiSum_append {S : Finset ℂ} {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).dphiSum = p.dphiSum + q.dphiSum := by
  induction p with
  | nil _ => simp [append, dphiSum]
  | cons _ _ ih => simp [append, dphiSum, ih, add_assoc]

lemma wtSum_append {S : Finset ℂ} {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).wtSum = p.wtSum + q.wtSum := by
  induction p with
  | nil _ => simp [append, wtSum]
  | cons _ _ ih => simp [append, wtSum, ih, add_assoc]

lemma dphiSum_nonneg {S : Finset ℂ} {u w : V S} (p : Walk S u w) : 0 ≤ p.dphiSum := by
  induction p with
  | nil _ => simp [dphiSum]
  | cons _ _ ih => exact add_nonneg (dphi_nonneg _ _) ih

lemma dphiSum_pos_of_len_pos {S : Finset ℂ} {u w : V S} (p : Walk S u w) (hl : 0 < p.len) :
    0 < p.dphiSum := by
  cases p with
  | nil _ => simp [len] at hl
  | cons h t =>
    rcases h with ⟨_, _, _, hpos, _⟩
    exact add_pos_of_pos_of_nonneg hpos t.dphiSum_nonneg

lemma wtSum_nonneg {S : Finset ℂ} {u w : V S} (p : Walk S u w) : 0 ≤ p.wtSum := by
  induction p with
  | nil _ => simp [wtSum]
  | cons _ _ ih => exact add_nonneg (wt_nonneg _ _) ih

lemma cong2Pi_dphiSum {S : Finset ℂ} {u w : V S} (p : Walk S u w) :
    Cong2Pi p.dphiSum (crossAng w - crossAng u) := by
  induction p with
  | nil u => simpa [dphiSum] using cong2Pi_refl (0 : ℝ)
  | @cons u v w _ t ih =>
    have h1 := cong2Pi_dphi u v
    have hsum := cong2Pi_add h1 ih
    simpa [dphiSum, sub_add_sub_cancel] using hsum

lemma closed_dphiSum_eq_nat_mul_two_pi {S : Finset ℂ} {v0 : V S} (p : Walk S v0 v0)
    (hl : 0 < p.len) : ∃ W : ℕ, 1 ≤ W ∧ p.dphiSum = (W : ℝ) * (2 * π) := by
  have hc := p.cong2Pi_dphiSum
  rw [sub_self] at hc
  obtain ⟨m, hm⟩ := hc
  rw [sub_zero] at hm
  have hpos := p.dphiSum_pos_of_len_pos hl
  have hm_pos : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
  have hm_int : 0 < m := by exact_mod_cast hm_pos
  refine ⟨m.toNat, by omega, ?_⟩
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_int.le
  rw [hcast]; exact hm

lemma dphiSum_ge_wtSum_mul {α : ℝ} {S : Finset ℂ} (hα : 0 < α) (hB : StrictAngleBound α S)
    {u w : V S} (p : Walk S u w) :
    (p.wtSum : ℝ) * α ≤ p.dphiSum ∧ (0 < p.wtSum → (p.wtSum : ℝ) * α < p.dphiSum) := by
  induction p with
  | nil _ =>
    simp [wtSum, dphiSum]
  | @cons u v w h t ih =>
    have hdp : 0 < dphi u v := (edgePt_spec h).2.2.1
    have hw_cases : wt u v = 0 ∨ wt u v = 1 := by
      unfold wt; rw [dif_pos h]; split_ifs <;> simp
    rcases hw_cases with hw0 | hw1
    · constructor
      · simp only [wtSum, dphiSum, hw0, zero_add]; linarith [ih.1]
      · intro hpos
        simp only [wtSum, dphiSum, hw0, zero_add] at hpos ⊢
        linarith [ih.2 hpos]
    · have hgt := dphi_gt_alpha_of_wt_one hα hB h hw1
      constructor
      · simp only [wtSum, dphiSum, hw1, Int.cast_add, Int.cast_one]
        linarith [ih.1]
      · intro _
        simp only [wtSum, dphiSum, hw1, Int.cast_add, Int.cast_one]
        linarith [ih.1]

lemma base_winding_one {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S)
    {v0 : V S} (p : Walk S v0 v0) (hd : p.dphiSum = 2 * π) :
    p.wtSum ≤ (M : ℤ) := by
  by_cases hw0 : p.wtSum ≤ 0
  · linarith [Nat.cast_nonneg (α := ℤ) M]
  · push Not at hw0
    have hlt := (p.dphiSum_ge_wtSum_mul hα hB).2 hw0
    rw [hd] at hlt
    have hlt' : (p.wtSum : ℝ) * α < ((M : ℝ) + 1) * α := lt_of_lt_of_le hlt hMα
    have hlt_real : (p.wtSum : ℝ) < (M : ℝ) + 1 := lt_of_mul_lt_mul_right hlt' hα.le
    have hlt_int : p.wtSum < (M : ℤ) + 1 := by exact_mod_cast hlt_real
    omega

/-- Piecewise sine-wave height `Y(t)` traced along a walk starting at angle `φ0`. -/
noncomputable def evalY {S : Finset ℂ} : {u w : V S} → Walk S u w → ℝ → ℝ → ℝ
  | u, _, .nil _, _, t => wave (u.1.1 : ℂ) t
  | u, _, @Walk.cons _ _ v _ h tail, φ0, t =>
      if t ≤ φ0 + dphi u v then wave (edgePt h : ℂ) t
      else tail.evalY (φ0 + dphi u v) t

lemma evalY_start {S : Finset ℂ} {u w : V S} (p : Walk S u w) (φ0 : ℝ)
    (hc : Cong2Pi φ0 (crossAng u)) :
    p.evalY φ0 φ0 = wave (u.1.1 : ℂ) φ0 := by
  cases p with
  | nil _ => rfl
  | cons h _ =>
    have hpos := (edgePt_spec h).2.2.1
    rw [evalY, if_pos (by linarith)]
    rw [wave_congr _ hc, wave_congr _ hc]
    exact wave_eq_of_inc (edgePt_spec h).1 (Or.inl rfl)

lemma evalY_end {S : Finset ℂ} {u w : V S} (p : Walk S u w) (φ0 : ℝ)
    (hc : Cong2Pi φ0 (crossAng u)) :
    p.evalY φ0 (φ0 + p.dphiSum) = wave (w.1.1 : ℂ) (φ0 + p.dphiSum) := by
  induction p generalizing φ0 with
  | nil u => simp [evalY, dphiSum]
  | @cons u v w h tail ih =>
    have hpos := (edgePt_spec h).2.2.1
    have hcv : Cong2Pi (φ0 + dphi u v) (crossAng v) := by
      have h1 := cong2Pi_add hc (cong2Pi_dphi u v)
      simpa [add_sub_cancel] using h1
    cases tail with
    | nil _ =>
      simp only [dphiSum, add_zero, evalY, le_refl, ↓reduceIte]
      rw [wave_congr _ hcv, wave_congr _ hcv]
      exact wave_eq_of_inc (edgePt_spec h).2.1 (Or.inl rfl)
    | @cons _ z _ h2 t2 =>
      have hpos2 := (edgePt_spec h2).2.2.1
      have hsum_pos : 0 < dphi v z + t2.dphiSum :=
        add_pos_of_pos_of_nonneg hpos2 t2.dphiSum_nonneg
      have hne_le : ¬ (φ0 + (Walk.cons h (Walk.cons h2 t2)).dphiSum ≤ φ0 + dphi u v) := by
        simp only [dphiSum]; linarith
      rw [evalY, if_neg hne_le]
      have heq : φ0 + (Walk.cons h (Walk.cons h2 t2)).dphiSum =
          (φ0 + dphi u v) + (Walk.cons h2 t2).dphiSum := by simp [dphiSum]; ring
      rw [heq]
      exact ih (φ0 + dphi u v) hcv

lemma continuousOn_Icc_glue {f g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc b c))
    (hmatch : f b = g b) :
    ContinuousOn (fun t => if t ≤ b then f t else g t) (Set.Icc a c) := by
  have hunion : Set.Icc a c = Set.Icc a b ∪ Set.Icc b c := (Set.Icc_union_Icc_eq_Icc hab hbc).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hf.congr (fun t ht => by simp [ht.2])
  · exact hg.congr (fun t ht => by
      by_cases htb : t ≤ b
      · have hteq : t = b := le_antisymm htb ht.1
        subst hteq; simp [hmatch]
      · simp [htb])

lemma evalY_continuousOn {S : Finset ℂ} {u w : V S} (p : Walk S u w) (φ0 : ℝ)
    (hc : Cong2Pi φ0 (crossAng u)) :
    ContinuousOn (p.evalY φ0) (Set.Icc φ0 (φ0 + p.dphiSum)) := by
  induction p generalizing φ0 with
  | nil u =>
    simp only [dphiSum, add_zero]
    exact (wave_continuous (u.1.1 : ℂ)).continuousOn
  | @cons u v w h tail ih =>
    have hpos := (edgePt_spec h).2.2.1
    have hcv : Cong2Pi (φ0 + dphi u v) (crossAng v) := by
      have h1 := cong2Pi_add hc (cong2Pi_dphi u v)
      simpa [add_sub_cancel] using h1
    have hmatch : wave (edgePt h : ℂ) (φ0 + dphi u v) =
        tail.evalY (φ0 + dphi u v) (φ0 + dphi u v) := by
      rw [tail.evalY_start (φ0 + dphi u v) hcv, wave_congr _ hcv, wave_congr _ hcv]
      exact wave_eq_of_inc (edgePt_spec h).2.1 (Or.inl rfl)
    have htail := ih (φ0 + dphi u v) hcv
    have heq : φ0 + (Walk.cons h tail).dphiSum = (φ0 + dphi u v) + tail.dphiSum := by
      simp [dphiSum]; ring
    rw [heq]
    exact continuousOn_Icc_glue (by linarith) (by linarith [tail.dphiSum_nonneg])
      (wave_continuous _).continuousOn htail hmatch

/-- Decompose a walk at any angle `t ∈ [φ0, φ0 + p.dphiSum]` into prefix + active edge + suffix. -/
lemma split_at {S : Finset ℂ} {u w : V S} (p : Walk S u w) (φ0 t : ℝ)
    (hl : 0 < p.len) (ht1 : φ0 ≤ t) (ht2 : t ≤ φ0 + p.dphiSum) :
    ∃ (a b : V S) (h : Edge a b) (pref : Walk S u a) (suff : Walk S b w),
      φ0 + pref.dphiSum ≤ t ∧
      t ≤ φ0 + pref.dphiSum + dphi a b ∧
      p.evalY φ0 t = wave (edgePt h : ℂ) t ∧
      p.dphiSum = pref.dphiSum + dphi a b + suff.dphiSum ∧
      p.wtSum = pref.wtSum + wt a b + suff.wtSum := by
  induction p generalizing φ0 with
  | nil _ => simp [len] at hl
  | @cons u v w h tail ih =>
    by_cases hle : t ≤ φ0 + dphi u v
    · refine ⟨u, v, h, .nil u, tail, by simp [dphiSum, ht1], by simpa [dphiSum] using hle, ?_,
        by simp [dphiSum], by simp [wtSum]⟩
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
      · simp [wtSum]; linarith

/-- Decompose a walk simultaneously at two angles `t₁` and `t₂` separated by at least `π`. -/
lemma split_twice {S : Finset ℂ} {u w : V S} (p : Walk S u w) (φ0 t₁ t₂ : ℝ)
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
      p.wtSum = pref.wtSum + wt a b + mid.wtSum + wt c d + suff.wtSum := by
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
        tail.split_at (φ0 + dphi u v) t₂ htail_pos ht2_gt.le ht2_hi
      refine ⟨u, v, c, d, h, hcd, .nil u, mid, suff,
        by simp [dphiSum, h1], by simpa [dphiSum] using hle,
        by simpa [dphiSum] using hc1, by simpa [dphiSum] using hc2,
        ?_, ?_, ?_, ?_⟩
      · rw [evalY, if_pos hle]
      · rw [evalY, if_neg (not_le.mpr ht2_gt)]; exact hy2
      · simp [dphiSum]; linarith
      · simp [wtSum]; linarith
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
      · simp [wtSum]; linarith

/-- IVT self-intersection lemma: if `Y` is continuous on `[φ0, φ0 + 2πW]` with `W ≥ 2` and
`Y(φ0 + 2πW) = Y(φ0)`, then there exists `t* ∈ [φ0, φ0 + 2π(W - 1)]` with `Y(t* + 2π) = Y(t*)`. -/
lemma ivt_self_intersection {Y : ℝ → ℝ} {φ0 : ℝ} {W : ℕ} (hW : 2 ≤ W)
    (hcont : ContinuousOn Y (Set.Icc φ0 (φ0 + (W : ℝ) * (2 * π))))
    (hper : Y (φ0 + (W : ℝ) * (2 * π)) = Y φ0) :
    ∃ t ∈ Set.Icc φ0 (φ0 + ((W : ℝ) - 1) * (2 * π)), Y (t + 2 * π) = Y t := by
  let g : ℝ → ℝ := fun t => Y (t + 2 * π) - Y t
  have hg_cont : ContinuousOn g (Set.Icc φ0 (φ0 + ((W : ℝ) - 1) * (2 * π))) := by
    refine ContinuousOn.sub ?_ ?_
    · refine hcont.comp (continuous_add_const (2 * π)).continuousOn ?_
      intro t ht
      exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    · exact hcont.mono (fun t ht => ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
  have hsum : ∑ r ∈ Finset.range W, g (φ0 + (r : ℝ) * (2 * π)) = 0 := by
    have hteles : ∀ m : ℕ,
        ∑ r ∈ Finset.range m, g (φ0 + (r : ℝ) * (2 * π)) =
          Y (φ0 + (m : ℝ) * (2 * π)) - Y φ0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [g]
        have : φ0 + ((m : ℝ) + 1) * (2 * π) = φ0 + (m : ℝ) * (2 * π) + 2 * π := by ring
        rw [Nat.cast_succ, this]; ring
    rw [hteles W, hper, sub_self]
  have hex_le : ∃ r ∈ Finset.range W, g (φ0 + (r : ℝ) * (2 * π)) ≤ 0 := by
    by_contra hall
    push Not at hall
    have hpos : 0 < ∑ r ∈ Finset.range W, g (φ0 + (r : ℝ) * (2 * π)) :=
      Finset.sum_pos hall ⟨0, Finset.mem_range.mpr (by omega)⟩
    linarith
  have hex_ge : ∃ r ∈ Finset.range W, 0 ≤ g (φ0 + (r : ℝ) * (2 * π)) := by
    by_contra hall
    push Not at hall
    have hneg : ∑ r ∈ Finset.range W, g (φ0 + (r : ℝ) * (2 * π)) < 0 :=
      Finset.sum_neg hall ⟨0, Finset.mem_range.mpr (by omega)⟩
    linarith
  obtain ⟨r₁, hr₁, hle⟩ := hex_le
  obtain ⟨r₂, hr₂, hge⟩ := hex_ge
  let t₁ := φ0 + (r₁ : ℝ) * (2 * π)
  let t₂ := φ0 + (r₂ : ℝ) * (2 * π)
  have ht₁_mem : t₁ ∈ Set.Icc φ0 (φ0 + ((W : ℝ) - 1) * (2 * π)) := by
    have h1 : (r₁ : ℝ) ≤ (W : ℝ) - 1 := by
      have : r₁ + 1 ≤ W := Finset.mem_range.mp hr₁
      have : (r₁ : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast this
      linarith
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have ht₂_mem : t₂ ∈ Set.Icc φ0 (φ0 + ((W : ℝ) - 1) * (2 * π)) := by
    have h2 : (r₂ : ℝ) ≤ (W : ℝ) - 1 := by
      have : r₂ + 1 ≤ W := Finset.mem_range.mp hr₂
      have : (r₂ : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast this
      linarith
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rcases le_total t₁ t₂ with h12 | h21
  · have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc φ0 (φ0 + ((W : ℝ) - 1) * (2 * π)) :=
      Set.Icc_subset_Icc ht₁_mem.1 ht₂_mem.2
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc h12 (hg_cont.mono hsub) ⟨hle, hge⟩
    exact ⟨t, hsub ht, sub_eq_zero.mp hgt⟩
  · have hsub : Set.Icc t₂ t₁ ⊆ Set.Icc φ0 (φ0 + ((W : ℝ) - 1) * (2 * π)) :=
      Set.Icc_subset_Icc ht₂_mem.1 ht₁_mem.2
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' h21 (hg_cont.mono hsub) ⟨hle, hge⟩
    exact ⟨t, hsub ht, sub_eq_zero.mp hgt⟩

/-- Split a single edge `a → b` on point `p` at any vertex `X` incident to `p` whose crossing
angle falls in `[φ, φ + dphi a b]`. -/
lemma split_edge_at {α : ℝ} {S : Finset ℂ} (hα : 0 < α) (hB : StrictAngleBound α S)
    {p : S} {a b X : V S} {φ t : ℝ}
    (hab : EdgeOn p a b) (hX : Inc p X)
    (hφ : Cong2Pi φ (crossAng a)) (ht : Cong2Pi t (crossAng X))
    (ht1 : φ ≤ t) (ht2 : t ≤ φ + dphi a b) :
    ∃ (w₁ : Walk S a X) (w₂ : Walk S X b),
      w₁.dphiSum = t - φ ∧
      w₂.dphiSum = φ + dphi a b - t ∧
      wt a b ≤ w₁.wtSum + w₂.wtSum := by
  have hlt_pi := hab.2.2.2
  by_cases h1 : t = φ
  · have hc : Cong2Pi (crossAng a) (crossAng X) :=
      cong2Pi_trans (cong2Pi_symm hφ) (by rwa [← h1])
    have haX : a = X := eq_of_inc_of_cong2Pi hα hB hab.1 hX hc
    subst haX
    refine ⟨.nil a, .single ⟨p, hab⟩, by simp [dphiSum, h1],
      by simp [single, dphiSum, h1], by simp [single, wtSum]⟩
  · by_cases h2 : t = φ + dphi a b
    · have hc : Cong2Pi (crossAng b) (crossAng X) := by
        have hb : Cong2Pi (φ + dphi a b) (crossAng b) := by
          have := cong2Pi_add hφ (cong2Pi_dphi a b)
          simpa [add_sub_cancel] using this
        exact cong2Pi_trans (cong2Pi_symm hb) (by rwa [← h2])
      have hbX : b = X := eq_of_inc_of_cong2Pi hα hB hab.2.1 hX hc
      subst hbX
      refine ⟨.single ⟨p, hab⟩, .nil b, by simp [single, dphiSum, h2],
        by simp [dphiSum, h2], by simp [single, wtSum]⟩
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
      · simp [single, wtSum]; exact wt_tri haX hXb hab

private def OneTurnBound (M : ℕ) (S : Finset ℂ) : Prop :=
  ∀ {v : V S} (p : Walk S v v), p.dphiSum = 2 * π → p.wtSum ≤ (M : ℤ)

private theorem uncross_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : OneTurnBound M S) :
    ∀ W : ℕ, 1 ≤ W → ∀ {v0 : V S} (p : Walk S v0 v0),
      p.dphiSum = (W : ℝ) * (2 * π) → p.wtSum ≤ (M : ℤ) * (W : ℤ) := by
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
        p.split_twice φ0 t (t + 2 * π) hplen ht1_lo ht2_hi (by linarith [Real.pi_pos])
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
            split_edge_at hα hB hab' hcd'.1 hφa hc_cong hord (by linarith)
          let C1 : Walk S c c := w2.append mid
          let C2 : Walk S c c := (Walk.single hcd).append (suff.append (pref.append w1))
          have hC1_d : C1.dphiSum = (1 : ℕ) * (2 * π) := by
            simp only [C1, dphiSum_append, hw2_d, φc]; norm_num; ring
          have hC2_d : C2.dphiSum = ((W - 1 : ℕ) : ℝ) * (2 * π) := by
            simp only [C2, single, dphiSum_append, dphiSum, hw1_d, hW_sub, φc, φa]
            linarith [hd_eq, hd]
          have hC1_w := ih 1 (by omega) (by omega) C1 hC1_d
          have hC2_w := ih (W - 1) (by omega) (by omega) C2 hC2_d
          have hsum_w : p.wtSum ≤ C1.wtSum + C2.wtSum := by
            simp only [C1, C2, single, wtSum_append, wtSum]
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
            split_edge_at hα hB hcd' hab'.1 hφc ha_cong (by linarith) (by linarith)
          let C1 : Walk S a a := (Walk.single hab).append (mid.append w3)
          let C2 : Walk S a a := w4.append (suff.append pref)
          have hC1_d : C1.dphiSum = (1 : ℕ) * (2 * π) := by
            simp only [C1, single, dphiSum_append, dphiSum, hw3_d, φc, φa]; norm_num; ring
          have hC2_d : C2.dphiSum = ((W - 1 : ℕ) : ℝ) * (2 * π) := by
            simp only [C2, dphiSum_append, hw4_d, hW_sub, φc, φa]
            linarith [hd_eq, hd]
          have hC1_w := ih 1 (by omega) (by omega) C1 hC1_d
          have hC2_w := ih (W - 1) (by omega) (by omega) C2 hC2_d
          have hsum_w : p.wtSum ≤ C1.wtSum + C2.wtSum := by
            simp only [C1, C2, single, wtSum_append, wtSum]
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
          split_edge_at hα hB (edgePt_spec hab) hXp1 hφa htX ha1 ha2
        obtain ⟨w3, w4, hw3_d, hw4_d, hw34⟩ :=
          split_edge_at hα hB (edgePt_spec hcd) hXp2 hφc ht2X hc1 hc2
        let C1 : Walk S X X := w2.append (mid.append w3)
        let C2 : Walk S X X := w4.append (suff.append (pref.append w1))
        have hC1_d : C1.dphiSum = (1 : ℕ) * (2 * π) := by
          simp only [C1, dphiSum_append, hw2_d, hw3_d, φc, φa]; norm_num; ring
        have hC2_d : C2.dphiSum = ((W - 1 : ℕ) : ℝ) * (2 * π) := by
          simp only [C2, dphiSum_append, hw4_d, hw1_d, hW_sub, φc, φa]
          linarith [hd_eq, hd]
        have hC1_w := ih 1 (by omega) (by omega) C1 hC1_d
        have hC2_w := ih (W - 1) (by omega) (by omega) C2 hC2_d
        have hsum_w : p.wtSum ≤ C1.wtSum + C2.wtSum := by
          simp only [C1, C2, wtSum_append]
          linarith [hw_eq, hw12, hw34]
        have hMW : (M : ℤ) * (1 : ℤ) + (M : ℤ) * ((W - 1 : ℕ) : ℤ) = (M : ℤ) * (W : ℤ) := by
          have : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
          rw [this]; ring
        push_cast at hC1_w
        linarith

/-- Main uncrossing theorem: for a closed walk of positive winding `W`, `p.wtSum ≤ M * W`. -/
theorem uncross {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S) :
    ∀ W : ℕ, 1 ≤ W → ∀ {v : V S} (p : Walk S v v),
      p.dphiSum = (W : ℝ) * (2 * π) → p.wtSum ≤ (M : ℤ) * (W : ℤ) :=
  uncross_of_one_turn hα hB (fun p hp => base_winding_one hα hMα hB p hp)

/-- A walk of at most half a turn has weight at most `k` under budget `2k + 1`. -/
lemma half_turn_wt_le {α : ℝ} {k : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hscale : 2 * π ≤ (((2 * k + 1 : ℕ) : ℝ) + 1) * α) (hB : StrictAngleBound α S)
    {u v : V S} (p : Walk S u v) (hp : p.dphiSum ≤ π) : p.wtSum ≤ (k : ℤ) := by
  by_contra! h
  have hw := (p.dphiSum_ge_wtSum_mul hα hB).2 (by omega)
  have hmono : (k : ℝ) + 1 ≤ (p.wtSum : ℝ) := by exact_mod_cast (show (k : ℤ) + 1 ≤ p.wtSum by omega)
  have hprod := mul_le_mul_of_nonneg_right hmono hα.le
  push_cast at hscale
  linarith

/-- A saturated odd-weight walk does not meet its antipodal image. -/
theorem critical_antipodal_gap {α : ℝ} {k : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hscale : 2 * π ≤ (((2 * k + 1 : ℕ) : ℝ) + 1) * α) (hB : StrictAngleBound α S)
    {v : V S} (p : Walk S v v) (hd : p.dphiSum = 2 * π) (hw : p.wtSum = ((2 * k + 1 : ℕ) : ℤ))
    {t : ℝ} (ht : t ∈ Set.Icc (crossAng v) (crossAng v + π)) :
    p.evalY (crossAng v) t + p.evalY (crossAng v) (t + π) ≠ 0 := by
  intro heq
  let φ := crossAng v
  have hl : 0 < p.len := by cases p <;> simp_all [len, dphiSum, Real.pi_ne_zero]
  obtain ⟨a, b, c, d, hab, hcd, pref, mid, suff, ha1, ha2, hc1, hc2, hy1, hy2, hds, hws⟩ :=
    p.split_twice φ t (t + π) hl ht.1 (by linarith [ht.2, hd]) le_rfl
  let φa := φ + pref.dphiSum
  let φc := φa + dphi a b + mid.dphiSum
  have hφa : Cong2Pi φa (crossAng a) := by
    have h := cong2Pi_add (cong2Pi_refl φ) pref.cong2Pi_dphiSum
    simpa [φ, φa, add_sub_cancel] using h
  have hφc : Cong2Pi φc (crossAng c) := by
    have hb : Cong2Pi (φa + dphi a b) (crossAng b) := by
      simpa [add_sub_cancel] using cong2Pi_add hφa (cong2Pi_dphi a b)
    simpa [φc, add_sub_cancel] using cong2Pi_add hb mid.cong2Pi_dphiSum
  let p₁ := edgePt hab
  let p₂ := edgePt hcd
  have hp₁ : EdgeOn p₁ a b := edgePt_spec hab
  have hp₂ : EdgeOn p₂ c d := edgePt_spec hcd
  change φa ≤ t at ha1
  change t ≤ φa + dphi a b at ha2
  change φc ≤ t + π at hc1
  change t + π ≤ φc + dphi c d at hc2
  have hex : ∃ (s : ℝ) (X : V S), Inc p₁ X ∧ Inc p₂ (bar X) ∧ Cong2Pi s (crossAng X) ∧
      φa ≤ s ∧ s ≤ φa + dphi a b ∧ φc ≤ s + π ∧ s + π ≤ φc + dphi c d := by
    by_cases hsame : p₁ = p₂
    · rcases le_total φc (φa + π) with hac | hca
      · exact ⟨φa, a, hp₁.1, hsame ▸ inc_bar hp₁.1, hφa,
          le_rfl, ha1.trans ha2, hac, by linarith⟩
      · have hshift : Cong2Pi (φc - π) (φc + π) := ⟨-1, by ring⟩
        have hbar := cong2Pi_trans (cong2Pi_add hφc (cong2Pi_refl π))
          (cong2Pi_symm (cong2Pi_crossAng_bar c))
        exact ⟨φc - π, bar c, hsame.symm ▸ inc_bar hp₂.1, by simpa [bar_bar] using hp₂.1,
          cong2Pi_trans hshift hbar, by linarith, by linarith, by linarith, by linarith⟩
    · have hneg : wave (p₂ : ℂ) (t + π) = -wave (p₂ : ℂ) t := by
        rw [wave_eq, wave_eq, Real.cos_add_pi, Real.sin_add_pi]; ring
      change p.evalY φ t + p.evalY φ (t + π) = 0 at heq
      rw [hy1, hy2, hneg] at heq
      have hxy : wave (p₁ : ℂ) t = wave (p₂ : ℂ) t := by linarith
      rcases (wave_eq_iff_cong2Pi hsame t).mp hxy with hX | hX
      · exact ⟨t, ⟨(p₁, p₂), hsame⟩, Or.inl rfl, Or.inl rfl, hX, ha1, ha2, hc1, hc2⟩
      · exact ⟨t, ⟨(p₂, p₁), Ne.symm hsame⟩, Or.inr rfl, Or.inr rfl, hX, ha1, ha2, hc1, hc2⟩
  obtain ⟨s, X, hX₁, hX₂, hsX, hs₁, hs₂, hs₃, hs₄⟩ := hex
  have hsbar := cong2Pi_trans (cong2Pi_add hsX (cong2Pi_refl π))
    (cong2Pi_symm (cong2Pi_crossAng_bar X))
  obtain ⟨w₁, w₂, hd₁, hd₂, hw₁₂⟩ := split_edge_at hα hB hp₁ hX₁ hφa hsX hs₁ hs₂
  obtain ⟨w₃, w₄, hd₃, hd₄, hw₃₄⟩ := split_edge_at hα hB hp₂ hX₂ hφc hsbar hs₃ hs₄
  let q₁ := w₂.append (mid.append w₃)
  let q₂ := w₄.append (suff.append (pref.append w₁))
  have hq₁ : q₁.dphiSum ≤ π := by simp only [q₁, dphiSum_append, hd₂, hd₃, φc]; linarith
  have hq₂ : q₂.dphiSum ≤ π := by
    simp only [q₂, dphiSum_append, hd₄, hd₁, φc, φa]
    linarith
  have h₁ := half_turn_wt_le hα hscale hB q₁ hq₁
  have h₂ := half_turn_wt_le hα hscale hB q₂ hq₂
  simp only [q₁, q₂, wtSum_append] at h₁ h₂
  omega

end Walk

/-! ### 4. Wrap Counters, Bellman–Ford Potential, and Antipodal Symmetrization -/

/-- Wrap indicator: `1` if `phi v < phi u`, else `0`. -/
noncomputable def wrap {S : Finset ℂ} (u v : V S) : ℤ :=
  if phi v < phi u then 1 else 0

/-- Upper-half-circle indicator: `1` if `π ≤ phi v`, else `0`. -/
noncomputable def half {S : Finset ℂ} (v : V S) : ℤ :=
  if π ≤ phi v then 1 else 0

lemma phi_bar_eq {S : Finset ℂ} (v : V S) :
    phi (bar v) = phi v + π - 2 * π * (half v : ℝ) := by
  have hc : Cong2Pi (phi (bar v)) (phi v + π - 2 * π * (half v : ℝ)) := by
    have h1 := cong2Pi_phi (bar v)
    have h2 := cong2Pi_crossAng_bar v
    have h3 := cong2Pi_phi v
    have h4 : Cong2Pi (phi (bar v)) (phi v + π) :=
      cong2Pi_trans h1 (cong2Pi_trans h2 (cong2Pi_add (cong2Pi_symm h3) (cong2Pi_refl π)))
    exact cong2Pi_trans h4 ⟨half v, by ring⟩
  have hlo := phi_nonneg v
  have hhi := phi_lt_two_pi v
  have hblo := phi_nonneg (bar v)
  have hbhi := phi_lt_two_pi (bar v)
  unfold half at hc ⊢
  split_ifs at hc ⊢ with hpi
  · norm_num at hc ⊢
    exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
  · norm_num at hc ⊢
    exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])

lemma half_bar {S : Finset ℂ} (v : V S) : half (bar v) = 1 - half v := by
  have hb := phi_bar_eq v
  have hlo := phi_nonneg v
  have hhi := phi_lt_two_pi v
  unfold half at hb ⊢
  split_ifs at hb ⊢ with h1 h2 h2 <;> norm_num at hb ⊢ <;> linarith [Real.pi_pos]

lemma dphi_eq_phi_sub_add_wrap {S : Finset ℂ} {u v : V S} (h : Edge u v) :
    dphi u v = phi v - phi u + 2 * π * (wrap u v : ℝ) := by
  have hpos := (edgePt_spec h).2.2.1
  have hlt := (edgePt_spec h).2.2.2
  have hc : Cong2Pi (dphi u v) (phi v - phi u + 2 * π * (wrap u v : ℝ)) := by
    have h1 := cong2Pi_dphi u v
    have h2 := cong2Pi_sub (cong2Pi_phi v) (cong2Pi_phi u)
    have h3 := cong2Pi_trans h1 (cong2Pi_symm h2)
    exact cong2Pi_trans h3 ⟨-(wrap u v), by push_cast; ring⟩
  have hu0 := phi_nonneg u; have hu2 := phi_lt_two_pi u
  have hv0 := phi_nonneg v; have hv2 := phi_lt_two_pi v
  have hne : phi u ≠ phi v := by
    intro heq
    have h0 : Cong2Pi (dphi u v) 0 := by
      have h1 := cong2Pi_dphi u v
      have h2 := cong2Pi_sub (cong2Pi_phi v) (cong2Pi_phi u)
      rw [heq, sub_self] at h2
      exact cong2Pi_trans h1 (cong2Pi_symm h2)
    have : dphi u v = 0 := eq_of_cong2Pi_of_abs_lt h0 (by
      rw [sub_zero, abs_of_nonneg hpos.le]; linarith [Real.pi_pos])
    linarith
  unfold wrap at hc ⊢
  split_ifs at hc ⊢ with hlt_uv
  · norm_num at hc ⊢
    exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
  · norm_num at hc ⊢
    have hgt_uv : phi u < phi v := lt_of_le_of_ne (not_lt.mp hlt_uv) hne
    exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])

lemma wrap_add_wrap_bar {S : Finset ℂ} {u v : V S} (h : Edge u v) :
    wrap u v + wrap (bar u) (bar v) = 2 * wrap u v + half v - half u := by
  have h1 := dphi_eq_phi_sub_add_wrap h
  have h2 := dphi_eq_phi_sub_add_wrap (edge_bar h)
  rw [dphi_bar_bar, phi_bar_eq u, phi_bar_eq v] at h2
  have hreal : (wrap u v + wrap (bar u) (bar v) : ℝ) * (2 * π) =
      (2 * wrap u v + half v - half u : ℝ) * (2 * π) := by linarith
  have hreal' : (wrap u v + wrap (bar u) (bar v) : ℝ) = (2 * wrap u v + half v - half u : ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' hreal
  exact_mod_cast hreal'

lemma wrap_add_wrap_to_bar {S : Finset ℂ} {p : S} {u v : V S} (hp : EdgeOn p u v) :
    wrap u v + wrap v (bar u) = half u := by
  have h1 := dphi_eq_phi_sub_add_wrap ⟨p, hp⟩
  have h2 := dphi_eq_phi_sub_add_wrap ⟨p, edge_to_bar hp⟩
  rw [dphi_to_bar_of_lt_pi hp.2.2.1 hp.2.2.2, phi_bar_eq u] at h2
  have hreal : (wrap u v + wrap v (bar u) : ℝ) * (2 * π) = (half u : ℝ) * (2 * π) := by linarith
  have hreal' : (wrap u v + wrap v (bar u) : ℝ) = (half u : ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' hreal
  exact_mod_cast hreal'

/-- Edge cost `M * wrap u v - wt u v` for Bellman–Ford. -/
noncomputable def edgeCost (M : ℕ) {S : Finset ℂ} (u v : V S) : ℤ :=
  (M : ℤ) * wrap u v - wt u v

namespace Walk

noncomputable def wrapSum {S : Finset ℂ} : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | _, _, @Walk.cons _ u v _ _ t => wrap u v + t.wrapSum

noncomputable def costSum (M : ℕ) {S : Finset ℂ} : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | _, _, @Walk.cons _ u v _ _ t => edgeCost M u v + t.costSum M

lemma costSum_append (M : ℕ) {S : Finset ℂ} {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).costSum M = p.costSum M + q.costSum M := by
  induction p with
  | nil _ => simp [append, costSum]
  | cons _ _ ih => simp [append, costSum, ih, add_assoc]

lemma costSum_eq (M : ℕ) {S : Finset ℂ} {u w : V S} (p : Walk S u w) :
    p.costSum M = (M : ℤ) * p.wrapSum - p.wtSum := by
  induction p with
  | nil _ => simp [costSum, wrapSum, wtSum]
  | @cons u v w _ t ih => simp only [costSum, wrapSum, wtSum, edgeCost, ih]; ring

lemma dphiSum_eq_phi_sub_add_wrapSum {S : Finset ℂ} {u w : V S} (p : Walk S u w) :
    p.dphiSum = phi w - phi u + 2 * π * (p.wrapSum : ℝ) := by
  induction p with
  | nil u => simp [dphiSum, wrapSum]
  | @cons u v w h t ih =>
    have h1 := dphi_eq_phi_sub_add_wrap h
    simp only [dphiSum, wrapSum, Int.cast_add]
    linarith

private lemma closed_costSum_nonneg_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : OneTurnBound M S)
    {v0 : V S} (p : Walk S v0 v0) : 0 ≤ p.costSum M := by
  by_cases hl : p.len = 0
  · cases p with
    | nil _ => simp [costSum]
    | cons _ _ => simp [len] at hl
  · have hpos : 0 < p.len := Nat.pos_of_ne_zero hl
    obtain ⟨W, hW, hd⟩ := p.closed_dphiSum_eq_nat_mul_two_pi hpos
    have hws : p.wrapSum = (W : ℤ) := by
      have h1 := p.dphiSum_eq_phi_sub_add_wrapSum
      rw [sub_self, zero_add] at h1
      have hreal : (p.wrapSum : ℝ) * (2 * π) = (W : ℝ) * (2 * π) := by linarith
      have hreal' : (p.wrapSum : ℝ) = (W : ℝ) := mul_right_cancel₀ Real.two_pi_pos.ne' hreal
      exact_mod_cast hreal'
    have hwt := uncross_of_one_turn hα hB hOne W hW p hd
    rw [p.costSum_eq M, hws]
    linarith

lemma closed_costSum_nonneg {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S)
    {v : V S} (p : Walk S v v) : 0 ≤ p.costSum M :=
  closed_costSum_nonneg_of_one_turn hα hB (fun q hq => base_winding_one hα hMα hB q hq) p

/-- List of vertices visited by a walk (length = `p.len + 1`). -/
def verts {S : Finset ℂ} : {u w : V S} → Walk S u w → List (V S)
  | u, _, .nil _ => [u]
  | u, _, .cons _ t => u :: t.verts

lemma verts_length {S : Finset ℂ} {u w : V S} (p : Walk S u w) :
    p.verts.length = p.len + 1 := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [verts, len, ih]

/-- Split a walk at vertex index `i ≤ p.len`. -/
lemma split_at_idx {S : Finset ℂ} {u w : V S} (p : Walk S u w) (i : ℕ) (hi : i ≤ p.len) :
    ∃ (z : V S) (p₁ : Walk S u z) (p₂ : Walk S z w),
      p₁.append p₂ = p ∧
      p.verts[i]'(by rw [p.verts_length]; omega) = z ∧
      p₁.len = i := by
  induction p generalizing i with
  | nil u =>
    have hi0 : i = 0 := by simp [len] at hi; omega
    subst hi0
    exact ⟨u, .nil u, .nil u, rfl, rfl, rfl⟩
  | @cons u v w h t ih =>
    cases i with
    | zero =>
      exact ⟨u, .nil u, .cons h t, rfl, rfl, rfl⟩
    | succ i' =>
      have hi' : i' ≤ t.len := by simp [len] at hi; omega
      obtain ⟨z, p₁, p₂, happ, hz, hl1⟩ := ih i' hi'
      refine ⟨z, .cons h p₁, p₂, ?_, ?_, by simp [len, hl1]⟩
      · simp [append, happ]
      · simpa [verts] using hz

lemma verts_append_right {S : Finset ℂ} {x y z : V S} (w₁ : Walk S x y) (w₂ : Walk S y z)
    (k : ℕ) (hk : k ≤ w₂.len) :
    (w₁.append w₂).verts[w₁.len + k]'(by rw [verts_length, len_append]; omega) =
      w₂.verts[k]'(by rw [verts_length]; omega) := by
  induction w₁ with
  | nil _ => simp [append, len]
  | cons _ _ ih => simpa [append, verts, len, Nat.succ_add] using ih w₂ hk

lemma verts_getElem_congr {S : Finset ℂ} {u w : V S} {p q : Walk S u w} (hpq : p = q)
    {k l : ℕ} (hkl : k = l) (hk : k < p.verts.length) :
    p.verts[k]'hk = q.verts[l]'(by subst hpq hkl; exact hk) := by
  subst hpq hkl; rfl

/-- Shorten any walk to length `≤ Fintype.card (V S)` without increasing its cost. -/
private lemma shorten_to_card_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : OneTurnBound M S) :
    ∀ n : ℕ, ∀ {u w : V S} (p : Walk S u w), p.len = n →
      ∃ q : Walk S u w, q.len ≤ Fintype.card (V S) ∧ q.costSum M ≤ p.costSum M := by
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
      have hcyc : 0 ≤ p2.costSum M := closed_costSum_nonneg_of_one_turn hα hB hOne p2
      have hcost_eq : p.costSum M = p1.costSum M + p2.costSum M + p3.costSum M := by
        rw [← happ1, costSum_append, ← happ2, costSum_append]; ring
      let p' : Walk S u w := p1.append p3
      have hlen_p' : p'.len < n := by
        have hlen23 : p2.len + p3.len = p23.len := by rw [← len_append, happ2]
        have : p'.len = p1.len + p3.len := len_append p1 p3
        omega
      have hcost_p' : p'.costSum M ≤ p.costSum M := by
        rw [costSum_append]; linarith
      obtain ⟨q, hq_len, hq_cost⟩ := ih p'.len hlen_p' p' rfl
      exact ⟨q, hq_len, le_trans hq_cost hcost_p'⟩

lemma shorten_to_card {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S) :
    ∀ n : ℕ, ∀ {u w : V S} (p : Walk S u w), p.len = n →
      ∃ q : Walk S u w, q.len ≤ Fintype.card (V S) ∧ q.costSum M ≤ p.costSum M :=
  shorten_to_card_of_one_turn hα hB (fun p hp => base_winding_one hα hMα hB p hp)

end Walk

/-! ### 5. Bellman–Ford Potential and Symmetrized Antipodal Labeling -/

section BellmanFord

open Classical

/-- Bellman–Ford shortest-walk DP of at most `k` steps ending at `v`. -/
noncomputable def bfDP (M : ℕ) (S : Finset ℂ) : ℕ → V S → ℤ
  | 0, _ => 0
  | k + 1, v =>
      (insert (bfDP M S k v)
        ((Finset.univ.filter fun u : V S => Edge u v).image
          fun u => bfDP M S k u + edgeCost M u v)).min' (Finset.insert_nonempty _ _)

lemma bfDP_le_prev (M : ℕ) (S : Finset ℂ) (k : ℕ) (v : V S) :
    bfDP M S (k + 1) v ≤ bfDP M S k v :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

lemma bfDP_anti (M : ℕ) (S : Finset ℂ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (v : V S) :
    bfDP M S k₂ v ≤ bfDP M S k₁ v := by
  induction hk with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (bfDP_le_prev M S _ v) ih

lemma bfDP_step (M : ℕ) (S : Finset ℂ) (k : ℕ) {u v : V S} (h : Edge u v) :
    bfDP M S (k + 1) v ≤ bfDP M S k u + edgeCost M u v := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, ?_, rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩

lemma bfDP_nonpos (M : ℕ) (S : Finset ℂ) (k : ℕ) (v : V S) : bfDP M S k v ≤ 0 :=
  le_trans (bfDP_anti M S (Nat.zero_le k) v) (by simp [bfDP])

lemma bfDP_le_walk (M : ℕ) {S : Finset ℂ} :
    ∀ k : ℕ, ∀ {u v : V S} (p : Walk S u v), p.len ≤ k → bfDP M S k v ≤ p.costSum M := by
  intro k
  induction k with
  | zero =>
    intro u v p hl
    cases p with
    | nil _ => simp [bfDP, Walk.costSum]
    | cons _ _ => simp [Walk.len] at hl
  | succ k ih =>
    intro u v p hl
    -- Split off the last edge if `p.len > 0`!
    by_cases h0 : p.len = 0
    · cases p with
      | nil _ => exact bfDP_nonpos M S (k + 1) _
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
          have h1 : bfDP M S k z ≤ p₁.costSum M := ih p₁ (by omega)
          have h2 : bfDP M S (k + 1) v ≤ bfDP M S k z + edgeCost M z v := bfDP_step M S k he
          have hc : p.costSum M = p₁.costSum M + edgeCost M z v := by
            rw [← happ, Walk.costSum_append]; simp [Walk.costSum]
          linarith
        | cons _ _ => simp [Walk.len] at hl2

lemma bfDP_exists_walk (M : ℕ) (S : Finset ℂ) :
    ∀ k : ℕ, ∀ v : V S, ∃ (u : V S) (p : Walk S u v), p.len ≤ k ∧ bfDP M S k v = p.costSum M := by
  intro k
  induction k with
  | zero =>
    intro v
    exact ⟨v, .nil v, le_refl 0, by simp [bfDP, Walk.costSum]⟩
  | succ k ih =>
    intro v
    have hmem := Finset.min'_mem
      (insert (bfDP M S k v)
        ((Finset.univ.filter fun u : V S => Edge u v).image
          fun u => bfDP M S k u + edgeCost M u v))
      (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with hprev | himg
    · obtain ⟨u, p, hl, hc⟩ := ih v
      exact ⟨u, p, by omega, by rw [bfDP, hprev, hc]⟩
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp himg
      have hedge : Edge u v := (Finset.mem_filter.mp hu).2
      obtain ⟨w, p, hl, hc⟩ := ih u
      refine ⟨w, p.append (Walk.single hedge), ?_, ?_⟩
      · rw [Walk.len_append]; simp [Walk.single, Walk.len]; omega
      · rw [Walk.costSum_append]; simp only [Walk.single, Walk.costSum, add_zero]
        rw [bfDP, ← heq, hc]

private lemma exists_potential_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hB : StrictAngleBound α S) (hOne : Walk.OneTurnBound M S) :
    ∃ ψ : V S → ℤ, ∀ u v : V S, Edge u v → ψ v ≤ ψ u + (M : ℤ) * wrap u v - wt u v := by
  let Nv := Fintype.card (V S)
  refine ⟨bfDP M S Nv, ?_⟩
  intro u v h
  have hstab : bfDP M S (Nv + 1) v = bfDP M S Nv v := by
    apply le_antisymm (bfDP_le_prev M S Nv v)
    obtain ⟨w, p, _, hp⟩ := bfDP_exists_walk M S (Nv + 1) v
    obtain ⟨q, hq_len, hq_cost⟩ := Walk.shorten_to_card_of_one_turn hα hB hOne p.len p rfl
    have hle := bfDP_le_walk M Nv q hq_len
    linarith
  have hstep := bfDP_step M S Nv h
  rw [hstab] at hstep
  simpa [edgeCost, add_sub_assoc] using hstep

lemma exists_potential {α : ℝ} {M : ℕ} {S : Finset ℂ} (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S) :
    ∃ ψ : V S → ℤ, ∀ u v : V S, Edge u v → ψ v ≤ ψ u + (M : ℤ) * wrap u v - wt u v :=
  exists_potential_of_one_turn hα hB (fun p hp => Walk.base_winding_one hα hMα hB p hp)

/-- Antipodal mod-`2M` labeling obtained by symmetrizing the Bellman–Ford potential. -/
private lemma exists_antipodal_label_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ}
    (hM : 2 ≤ M) (hα : 0 < α) (hB : StrictAngleBound α S) (hOne : Walk.OneTurnBound M S) :
    ∃ r : V S → ℕ,
      (∀ v, r v < 2 * M) ∧
      (∀ v, r (bar v) = (r v + M) % (2 * M)) ∧
      (∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u = sgn p v →
        (r v + 2 * M - r u) % (2 * M) ≤ M - 2) ∧
      (∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u ≠ sgn p v →
        2 ≤ (r v + 2 * M - r u) % (2 * M) ∧ (r v + 2 * M - r u) % (2 * M) ≤ M) := by
  obtain ⟨ψ, hψ⟩ := exists_potential_of_one_turn hα hB hOne
  let H : V S → ℤ := fun v => -ψ v - ψ (bar v) + (M : ℤ) * half v
  have hMpos : (0 : ℤ) < 2 * (M : ℤ) := by omega
  let r : V S → ℕ := fun v => ((H v) % (2 * (M : ℤ))).toNat
  have hr_cast : ∀ v, (r v : ℤ) = (H v) % (2 * (M : ℤ)) := fun v =>
    Int.toNat_of_nonneg (Int.emod_nonneg (H v) (by omega))
  have hr_lt : ∀ v, r v < 2 * M := by
    intro v
    have hlt := Int.emod_lt_of_pos (H v) hMpos
    have : (r v : ℤ) < (2 * M : ℕ) := by push_cast; linarith [hr_cast v]
    exact_mod_cast this
  have hH_bar : ∀ v, H (bar v) = H v + (M : ℤ) - 2 * (M : ℤ) * half v := by
    intro v
    dsimp only [H]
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
  -- Main difference inequality on any edge `u → v`: `2 * wt u v ≤ H v - H u + 2M * wrap u v`.
  have hH_edge : ∀ {u v : V S}, Edge u v →
      2 * wt u v ≤ H v - H u + 2 * (M : ℤ) * wrap u v := by
    intro u v h
    have h1 := hψ u v h
    have h2 := hψ (bar u) (bar v) (edge_bar h)
    rw [wt_bar h] at h2
    have hwrap := wrap_add_wrap_bar h
    dsimp only [H]
    have hmul : (M : ℤ) * (wrap u v + wrap (bar u) (bar v)) =
        2 * (M : ℤ) * wrap u v + (M : ℤ) * half v - (M : ℤ) * half u := by
      rw [hwrap]; ring
    linarith
  -- Double-sided bound for `EdgeOn p u v`: `2 * wt u v ≤ Δ ≤ M - 2 * (1 - wt u v)`.
  have hΔ_bounds : ∀ {p : S} {u v : V S} (hp : EdgeOn p u v),
      let Δ := H v - H u + 2 * (M : ℤ) * wrap u v
      2 * wt u v ≤ Δ ∧ Δ ≤ (M : ℤ) - 2 * wt v (bar u) := by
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
    have hwt1 := wt_nonneg u v
    have hwt2 := wt_nonneg v (bar u)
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
  refine ⟨r, hr_lt, hr_bar, ?_, ?_⟩
  · intro p u v hp hsgn
    have hb := hΔ_bounds hp
    have hmod := hΔ_eq_mod hp
    have hw0 : wt u v = 0 := by rw [wt_of_edgeOn hp, if_pos hsgn]
    have hw1 : wt v (bar u) = 1 := by have := wt_to_bar_add hp; omega
    omega
  · intro p u v hp hsgn
    have hb := hΔ_bounds hp
    have hmod := hΔ_eq_mod hp
    have hw1 : wt u v = 1 := by rw [wt_of_edgeOn hp, if_neg hsgn]
    have hw0 : wt v (bar u) = 0 := by have := wt_to_bar_add hp; omega
    omega

lemma exists_antipodal_label {α : ℝ} {M : ℕ} {S : Finset ℂ} (hM : 2 ≤ M) (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S) :
    ∃ r : V S → ℕ,
      (∀ v, r v < 2 * M) ∧
      (∀ v, r (bar v) = (r v + M) % (2 * M)) ∧
      (∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u = sgn p v →
        (r v + 2 * M - r u) % (2 * M) ≤ M - 2) ∧
      (∀ {p : S} {u v : V S}, EdgeOn p u v → sgn p u ≠ sgn p v →
        2 ≤ (r v + 2 * M - r u) % (2 * M) ∧ (r v + 2 * M - r u) % (2 * M) ≤ M) :=
  exists_antipodal_label_of_one_turn hM hα hB (fun p hp => Walk.base_winding_one hα hMα hB p hp)

end BellmanFord

/-! ### 6. Combinatorial `TBConfig` Structure and Extraction -/

/-- A discrete sweep labeling on `N` ordered elements with `M` cyclic steps satisfying
triangle betweenness `(TB)`, non-adjacency `(NZ)`, and wrap-around exclusion `(WAR)/(WAL)`. -/
structure TBConfig (N M : ℕ) where
  a : Fin N → Fin N → Fin M
  tb : ∀ i j k : Fin N, i < j → j < k →
    min (a i j).val (a j k).val ≤ (a i k).val ∧
    (a i k).val ≤ max (a i j).val (a j k).val
  nz : ∀ i j k : Fin N, i < j → j < k →
    (a i j).val + 2 ≤ (a j k).val ∨ (a j k).val + 2 ≤ (a i j).val
  war : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
    ¬ ((a j k₁).val = 0 ∧ (a j k₂).val = M - 1)
  wal : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
    ¬ ((a i₁ j).val = 0 ∧ (a i₂ j).val = M - 1)

private lemma nat_add_mod_two_mul {x M : ℕ} (hx : x < 2 * M) :
    (x + M) % (2 * M) = if x < M then x + M else x - M := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt (by omega)
  · have h1 : x + M = (x - M) + 2 * M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma nat_sub_mod_two_mul {a b M : ℕ} (ha : a < 2 * M) (hb : b < 2 * M) :
    (b + 2 * M - a) % (2 * M) = if a ≤ b then b - a else b + 2 * M - a := by
  split_ifs with hle
  · have h1 : b + 2 * M - a = (b - a) + 2 * M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem exists_tbConfig_of_one_turn {α : ℝ} {M : ℕ} {S : Finset ℂ}
    (hM : 2 ≤ M) (hα : 0 < α) (hB : StrictAngleBound α S) (hOne : Walk.OneTurnBound M S) :
    Nonempty (TBConfig S.card M) := by
  classical
  obtain ⟨r, hr_lt, hr_bar, hsame, hopp⟩ := exists_antipodal_label_of_one_turn hM hα hB hOne
  have hnoPi := strictAngleBound_lt_pi hα hB
  let ltR : S → S → Prop := fun x y => ∃ h : x ≠ y, r ⟨(x, y), h⟩ < M
  have hlt_asymm : ∀ x y : S, ltR x y → ¬ ltR y x := by
    rintro x y ⟨hxy, hlt⟩ ⟨hyx, hlt'⟩
    have hbar := hr_bar ⟨(x, y), hxy⟩
    have hveq : bar (⟨(x, y), hxy⟩ : V S) = ⟨(y, x), hyx⟩ := rfl
    rw [hveq, nat_add_mod_two_mul (hr_lt ⟨(x, y), hxy⟩), if_pos hlt] at hbar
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
      rw [hveq, nat_add_mod_two_mul hlt2, if_neg h] at hbar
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
      rw [nat_sub_mod_two_mul (hr_lt u₁) (hr_lt u₂)] at ho12
      have h12_ord : r u₁ + 2 ≤ r u₂ := by
        split_ifs at ho12 with hle <;> omega
      have hd_1_b3 : 0 < dphi u₁ (bar u₃) ∧ dphi u₁ (bar u₃) < π := by
        rw [dphi_to_bar_of_lt_pi hp31 hl31]; constructor <;> linarith
      have he_1_b3 : EdgeOn x u₁ (bar u₃) := ⟨Or.inl rfl, Or.inl rfl, hd_1_b3.1, hd_1_b3.2⟩
      have hs_1_b3 : sgn x u₁ = sgn x (bar u₃) := by simp [sgn, u₁, bar, u₃]
      have hδ1 := hsame he_1_b3 hs_1_b3
      rw [nat_sub_mod_two_mul (hr_lt u₁) (hr_lt (bar u₃))] at hδ1
      have hd_b3_2 : 0 < dphi (bar u₃) u₂ ∧ dphi (bar u₃) u₂ < π := by
        have hbar_eq : dphi (bar u₃) u₂ = dphi u₃ (bar u₂) := by
          rw [← dphi_bar_bar (bar u₃) u₂, bar_bar]
        rw [hbar_eq, dphi_to_bar_of_lt_pi hp23 hl23]; constructor <;> linarith
      have he_b3_2 : EdgeOn z (bar u₃) u₂ := ⟨Or.inr rfl, Or.inr rfl, hd_b3_2.1, hd_b3_2.2⟩
      have hs_b3_2 : sgn z (bar u₃) = sgn z u₂ := by
        simp [sgn, bar, u₃, u₂, hxz, hyz]
      have hδ2 := hsame he_b3_2 hs_b3_2
      rw [nat_sub_mod_two_mul (hr_lt (bar u₃)) (hr_lt u₂)] at hδ2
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
      rw [nat_sub_mod_two_mul (hr_lt u₂) (hr_lt u₁)] at ho21
      have h21_ord : r u₂ + 2 ≤ r u₁ := by
        split_ifs at ho21 with hle <;> omega
      have hd_2_b3 : 0 < dphi u₂ (bar u₃) ∧ dphi u₂ (bar u₃) < π := by
        rw [dphi_to_bar_of_lt_pi hp32 hl32]; constructor <;> linarith
      have he_2_b3 : EdgeOn z u₂ (bar u₃) := ⟨Or.inr rfl, Or.inr rfl, hd_2_b3.1, hd_2_b3.2⟩
      have hs_2_b3 : sgn z u₂ = sgn z (bar u₃) := by simp [sgn, u₂, bar, u₃, hyz, hxz]
      have hδ1 := hsame he_2_b3 hs_2_b3
      rw [nat_sub_mod_two_mul (hr_lt u₂) (hr_lt (bar u₃))] at hδ1
      have hd_b3_1 : 0 < dphi (bar u₃) u₁ ∧ dphi (bar u₃) u₁ < π := by
        have hbar_eq : dphi (bar u₃) u₁ = dphi u₃ (bar u₁) := by
          rw [← dphi_bar_bar (bar u₃) u₁, bar_bar]
        rw [hbar_eq, dphi_to_bar_of_lt_pi hp13 hl13]; constructor <;> linarith
      have he_b3_1 : EdgeOn x (bar u₃) u₁ := ⟨Or.inl rfl, Or.inl rfl, hd_b3_1.1, hd_b3_1.2⟩
      have hs_b3_1 : sgn x (bar u₃) = sgn x u₁ := by simp [sgn, bar, u₃, u₁]
      have hδ2 := hsame he_b3_1 hs_b3_1
      rw [nat_sub_mod_two_mul (hr_lt (bar u₃)) (hr_lt u₁)] at hδ2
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
  refine ⟨⟨a, ?_, ?_, ?_, ?_⟩⟩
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
      rw [nat_sub_mod_two_mul (hr_lt u) (hr_lt v), hru, hrv] at hb
      split_ifs at hb <;> omega
    · have hpos : 0 < dphi v u := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith [dphi_lt_two_pi u v]
      have hlt' : dphi v u < π := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith
      have hb := hsame (p := eInv j) (u := v) (v := u) ⟨Or.inl rfl, Or.inl rfl, hpos, hlt'⟩ hs.symm
      rw [nat_sub_mod_two_mul (hr_lt v) (hr_lt u), hru, hrv] at hb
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
      rw [nat_sub_mod_two_mul (hr_lt u) (hr_lt v), hru, hrv] at hb
      split_ifs at hb <;> omega
    · have hpos : 0 < dphi v u := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith [dphi_lt_two_pi u v]
      have hlt' : dphi v u < π := by
        rw [dphi_swap_of_pos (by linarith [Real.pi_pos])]; linarith
      have hb := hsame (p := eInv j) (u := v) (v := u) ⟨Or.inr rfl, Or.inr rfl, hpos, hlt'⟩ hs.symm
      rw [nat_sub_mod_two_mul (hr_lt v) (hr_lt u), hru, hrv] at hb
      split_ifs at hb <;> omega

/-- Extract a `TBConfig S.card M` from `StrictAngleBound α S` whenever `2π ≤ (M + 1) * α`. -/
theorem exists_tbConfig {α : ℝ} {M : ℕ} {S : Finset ℂ} (hM : 2 ≤ M) (hα : 0 < α)
    (hMα : 2 * π ≤ ((M : ℝ) + 1) * α) (hB : StrictAngleBound α S) :
    Nonempty (TBConfig S.card M) :=
  exists_tbConfig_of_one_turn hM hα hB (fun p hp => Walk.base_winding_one hα hMα hB p hp)

/-! ### 7. Even-`M` Cardinality Bound and Immediate Geometric Corollaries -/

/-- For even `M = 2k`, `(NZ)` alone forces `N ≤ 2 ^ k` via the binary bucket code
`i ↦ (s ↦ ∃ j > i, a i j / 2 = s)`. -/
theorem TBConfig.card_le_two_pow_of_even {N k : ℕ} (C : TBConfig N (2 * k)) :
    N ≤ 2 ^ k := by
  classical
  let code : Fin N → (Fin k → Bool) := fun i s =>
    decide (∃ j : Fin N, i < j ∧ (C.a i j).val / 2 = s.val)
  have hinj : Function.Injective code := by
    intro i j hcode
    by_contra hne
    have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
    have hcontra : ∀ u v : Fin N, u < v → code u = code v → False := by
      intro u v huv heq
      let s : Fin k := ⟨(C.a u v).val / 2, by have := (C.a u v).isLt; omega⟩
      have hu : code u s = true := by
        simp only [code, decide_eq_true_eq]
        exact ⟨v, huv, rfl⟩
      have hv : code v s = true := by rw [← heq]; exact hu
      simp only [code, decide_eq_true_eq] at hv
      obtain ⟨w, hvw, hdiv⟩ := hv
      have hnz := C.nz u v w huv hvw
      have : s.val = (C.a u v).val / 2 := rfl
      omega
    rcases hlt_or with hlt | hgt
    · exact hcontra i j hlt hcode
    · exact hcontra j i hgt hcode.symm
  have hcard := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using hcard

/-- Above the binary bound, the planar crossing graph contains a saturated one-turn walk. -/
theorem exists_critical_winding_one {α : ℝ} {k : ℕ} {S : Finset ℂ} (hk : 1 ≤ k)
    (hα : 0 < α) (hscale : 2 * π ≤ (((2 * k + 1 : ℕ) : ℝ) + 1) * α)
    (hB : StrictAngleBound α S) (hcard : 2 ^ k < S.card) :
    ∃ (v : V S) (p : Walk S v v), p.dphiSum = 2 * π ∧ p.wtSum = ((2 * k + 1 : ℕ) : ℤ) := by
  by_contra! hnone
  have hOne : Walk.OneTurnBound (2 * k) S := by
    intro v p hp
    have hle := Walk.base_winding_one hα hscale hB p hp
    have hne := hnone v p hp
    omega
  obtain ⟨C⟩ := exists_tbConfig_of_one_turn (by omega) hα hB hOne
  exact (not_lt_of_ge C.card_le_two_pow_of_even) hcard

/-- Above the binary bound there is a saturated walk separated from its antipodal image. -/
theorem exists_separated_critical_winding_one {α : ℝ} {k : ℕ} {S : Finset ℂ} (hk : 1 ≤ k)
    (hα : 0 < α) (hscale : 2 * π ≤ (((2 * k + 1 : ℕ) : ℝ) + 1) * α)
    (hB : StrictAngleBound α S) (hcard : 2 ^ k < S.card) :
    ∃ (v : V S) (p : Walk S v v), p.dphiSum = 2 * π ∧ p.wtSum = ((2 * k + 1 : ℕ) : ℤ) ∧
      (∀ t ∈ Set.Icc (crossAng v) (crossAng v + π),
        p.evalY (crossAng v) t + p.evalY (crossAng v) (t + π) ≠ 0) := by
  obtain ⟨v, p, hd, hw⟩ := exists_critical_winding_one hk hα hscale hB hcard
  exact ⟨v, p, hd, hw, fun _ ht => p.critical_antipodal_gap hα hscale hB hd hw ht⟩


/-- First-band lower bound (`H2`): for `n ≥ 2` and any finite `S ⊂ ℂ` with `|S| > 2^(n-1)`,
some distinct triple in `S` has angle at least `(1 - 2 / (2n - 1)) * π`. -/
theorem first_band_lower (n : ℕ) (hn : 2 ≤ n) (S : Finset ℂ) (hS : 2 ^ (n - 1) < S.card) :
    ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
      (1 - 2 / (2 * (n : ℝ) - 1)) * π ≤ EuclideanGeometry.angle x z y := by
  by_contra h
  push Not at h
  let M := 2 * (n - 1)
  let α := 2 * π / (2 * (n : ℝ) - 1)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hα : 0 < α := by dsimp only [α]; positivity
  have hM : 2 ≤ M := by dsimp only [M]; omega
  have hMα : 2 * π ≤ ((M : ℝ) + 1) * α := by
    have hMcast : (M : ℝ) = 2 * (n : ℝ) - 2 := by
      dsimp only [M]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hMcast]; dsimp only [α]
    have : (2 * (n : ℝ) - 2 + 1) * (2 * π / (2 * (n : ℝ) - 1)) = 2 * π := by
      field_simp [hden.ne']; ring
    linarith
  have hB : StrictAngleBound α S := by
    intro x hx z hz y hy hxz hyz hxy
    have hlt := h x hx z hz y hy hxz hyz hxy
    have heq : (1 - 2 / (2 * (n : ℝ) - 1)) * π = π - α := by dsimp only [α]; ring
    linarith
  obtain ⟨C⟩ := exists_tbConfig hM hα hMα hB
  have hle : S.card ≤ 2 ^ (n - 1) := C.card_le_two_pow_of_even
  omega

/-- Szekeres lower bound: for `n ≥ 1` and any finite `S ⊂ ℂ` with `|S| > 2^n`,
some distinct triple in `S` has angle at least `(1 - 1 / n) * π`. -/
theorem szekeres_lower_bound (n : ℕ) (hn : 1 ≤ n) (S : Finset ℂ) (hS : 2 ^ n < S.card) :
    ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
      (1 - 1 / (n : ℝ)) * π ≤ EuclideanGeometry.angle x z y := by
  by_contra h
  push Not at h
  let M := 2 * n
  let α := π / (n : ℝ)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα : 0 < α := by dsimp only [α]; positivity
  have hM : 2 ≤ M := by dsimp only [M]; omega
  have hMα : 2 * π ≤ ((M : ℝ) + 1) * α := by
    have hMcast : (M : ℝ) = 2 * (n : ℝ) := by dsimp only [M]; push_cast; ring
    rw [hMcast]; dsimp only [α]
    have h1 : (2 * (n : ℝ) + 1) * (π / (n : ℝ)) = 2 * π + π / (n : ℝ) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith]
    linarith [hα]
  have hB : StrictAngleBound α S := by
    intro x hx z hz y hy hxz hyz hxy
    have hlt := h x hx z hz y hy hxz hyz hxy
    have heq : (1 - 1 / (n : ℝ)) * π = π - α := by dsimp only [α]; ring
    linarith
  obtain ⟨C⟩ := exists_tbConfig hM hα hMα hB
  have hle : S.card ≤ 2 ^ n := C.card_le_two_pow_of_even
  omega

/-- Second-band reduction: for `n ≥ 2`, if every distinct triple in `S` has angle
`< (1 - 1 / n) * π`, then `S` yields a `TBConfig S.card (2 * n - 1)`. -/
theorem second_band_to_tb (n : ℕ) (hn : 2 ≤ n) (S : Finset ℂ)
    (hB : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < (1 - 1 / (n : ℝ)) * π) :
    Nonempty (TBConfig S.card (2 * n - 1)) := by
  let M := 2 * n - 1
  let α := π / (n : ℝ)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα : 0 < α := by dsimp only [α]; positivity
  have hM : 2 ≤ M := by dsimp only [M]; omega
  have hMα : 2 * π ≤ ((M : ℝ) + 1) * α := by
    have hMcast : (M : ℝ) = 2 * (n : ℝ) - 1 := by
      dsimp only [M]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hMcast]; dsimp only [α]
    have h1 : (2 * (n : ℝ) - 1 + 1) * (π / (n : ℝ)) = 2 * π := by
      field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hB' : StrictAngleBound α S := by
    intro x hx z hz y hy hxz hyz hxy
    have hlt := hB x hx z hz y hy hxz hyz hxy
    have heq : (1 - 1 / (n : ℝ)) * π = π - α := by dsimp only [α]; ring
    linarith
  exact exists_tbConfig hM hα hMα hB'

end Erdos504.Crossing

