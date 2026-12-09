import Erdos504.OneSharpBound
import Erdos504.Track3Scope

/-!
# Conditional Sendov bridges at a hull-edge cell (`v5.4.1` Wave 13)

Write `u = π / n`, `U = 2 ^ (n - 3)`, `θ = arg (q - p)` for a counterclockwise hull edge
`p → q`, and `φ` for a direction in its `+ε` cell (`EpsAfter`).

* `TL`, `BL`, `BR`, `TR`: the four quadrants of `S \ {p, q}` cut by the window chords `z → q`
  and `p → z`; `WingA = {p} ∪ TL ∪ BL`, `WingB = {q} ∪ BR ∪ BL`.
* Cell facts (Opus-43 `W2D(1)`): `p` minimises `coneL (φ - u)`, `q` minimises `coneL (φ + u)`.
* `TL_BR_window` (`W2D(2)`), `peak_side` (`PS`), `card_q_union_BR_le`, `card_p_union_TL_le`
  and `lemma_R_prime` (Opus-52 `R'`).
* `WingA_sharp`, `WingA_card_le`: `q` is a strictly `u`-sharp apex of `{q} ∪ WingA`.
* `WingB_card_le` (Opus-48 `B(2)`): rotating `q` about `p` by a small `η` makes `p` a strictly
  sharp apex of a valid set of size `|WingB| + 1`.
* `card_le_five_mul_of_W2_hullEdge` (Opus-43 Theorem R): `W2` at a hull-edge cell gives `5U`.
* `exists_longestHullEdgeEpsCell` (Opus-48 Theorem A).
* `sendov_of_no_base`, `sendov_of_wt3`: the two conditional Sendov bridges.
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing

/-! ### 1. Quadrants -/

/-- `TL`: `z → q` is a window chord and `p → z` is not. -/
noncomputable def TL (n : ℕ) (S : Finset ℂ) (p q : ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun z => z ≠ q ∧ InWindow n φ (q - z) ∧ ¬ InWindow n φ (z - p))
    (Classical.decPred _) (S.erase p)

/-- `BL`: both `z → q` and `p → z` are window chords. -/
noncomputable def BL (n : ℕ) (S : Finset ℂ) (p q : ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun z => z ≠ q ∧ InWindow n φ (q - z) ∧ InWindow n φ (z - p))
    (Classical.decPred _) (S.erase p)

/-- `BR`: `p → z` is a window chord and `z → q` is not. -/
noncomputable def BR (n : ℕ) (S : Finset ℂ) (p q : ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun z => z ≠ q ∧ ¬ InWindow n φ (q - z) ∧ InWindow n φ (z - p))
    (Classical.decPred _) (S.erase p)

/-- `TR`: neither `z → q` nor `p → z` is a window chord. -/
noncomputable def TR (n : ℕ) (S : Finset ℂ) (p q : ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun z => z ≠ q ∧ ¬ InWindow n φ (q - z) ∧ ¬ InWindow n φ (z - p))
    (Classical.decPred _) (S.erase p)

noncomputable def WingA (n : ℕ) (S : Finset ℂ) (p q : ℂ) (φ : ℝ) : Finset ℂ :=
  insert p (TL n S p q φ ∪ BL n S p q φ)

noncomputable def WingB (n : ℕ) (S : Finset ℂ) (p q : ℂ) (φ : ℝ) : Finset ℂ :=
  insert q (BR n S p q φ ∪ BL n S p q φ)

section Quadrants

variable {n : ℕ} {S : Finset ℂ} {p q z : ℂ} {φ : ℝ}

lemma mem_TL : z ∈ TL n S p q φ ↔
    z ∈ S ∧ z ≠ p ∧ z ≠ q ∧ InWindow n φ (q - z) ∧ ¬ InWindow n φ (z - p) := by
  simp only [TL, Finset.mem_filter, Finset.mem_erase]; tauto

lemma mem_BL : z ∈ BL n S p q φ ↔
    z ∈ S ∧ z ≠ p ∧ z ≠ q ∧ InWindow n φ (q - z) ∧ InWindow n φ (z - p) := by
  simp only [BL, Finset.mem_filter, Finset.mem_erase]; tauto

lemma mem_BR : z ∈ BR n S p q φ ↔
    z ∈ S ∧ z ≠ p ∧ z ≠ q ∧ ¬ InWindow n φ (q - z) ∧ InWindow n φ (z - p) := by
  simp only [BR, Finset.mem_filter, Finset.mem_erase]; tauto

lemma mem_TR : z ∈ TR n S p q φ ↔
    z ∈ S ∧ z ≠ p ∧ z ≠ q ∧ ¬ InWindow n φ (q - z) ∧ ¬ InWindow n φ (z - p) := by
  simp only [TR, Finset.mem_filter, Finset.mem_erase]; tauto

end Quadrants

/-! ### 2. Lifts and cone forms -/

lemma coneL_lift_self {t : ℝ} {z : ℂ} (ht : Cong2Pi t (Complex.arg z)) : coneL t z = 0 := by
  rw [coneL_lift ht, sub_self, Real.sin_zero, mul_zero]

lemma coneL_neg (a : ℝ) (z : ℂ) : coneL a (-z) = -coneL a z := by
  simp only [coneL, Complex.neg_im, Complex.neg_re]; ring

lemma exists_lift_of_coneL_pos {a : ℝ} {z : ℂ} (h : 0 < coneL a z) :
    ∃ t, Cong2Pi t (Complex.arg z) ∧ a < t ∧ t < a + π := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (a - π) (Complex.arg z)
  have ht := cong2Pi_toIcoMod (a - π) (Complex.arg z)
  obtain ⟨h1, h2⟩ := lift_of_coneL_pos ht h (by linarith [hmem.1]) (by linarith [hmem.2])
  exact ⟨_, ht, h1, h2⟩

lemma exists_lift_of_coneL_neg {a : ℝ} {z : ℂ} (h : coneL a z < 0) :
    ∃ t, Cong2Pi t (Complex.arg z) ∧ a - π < t ∧ t < a := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (a - π) (Complex.arg z)
  have ht := cong2Pi_toIcoMod (a - π) (Complex.arg z)
  obtain ⟨h1, h2⟩ := lift_of_coneL_neg ht h (by linarith [hmem.1]) (by linarith [hmem.2])
  exact ⟨_, ht, h1, h2⟩

lemma polar_of_lift {z : ℂ} {t : ℝ} (ht : Cong2Pi t (Complex.arg z)) :
    z = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  rw [cong2Pi_iff_exp_eq.mp ht]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

lemma u_facts {n : ℕ} (hn : 3 ≤ n) : 0 < π / n ∧ 2 * (π / n) < π := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]

/-! ### 3. Rotating one site keeps a strict angle bound -/

lemma strictAngleBound_insert {α : ℝ} {P : Finset ℂ} {w : ℂ} (hP : StrictAngleBound α P)
    (h1 : ∀ z ∈ P, ∀ y ∈ P, z ≠ y → EuclideanGeometry.angle w z y < π - α)
    (h2 : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → EuclideanGeometry.angle x w y < π - α) :
    StrictAngleBound α (insert w P) := by
  intro x hx z hz y hy hxz hyz hxy
  rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hz with hz | hz <;>
    rcases Finset.mem_insert.mp hy with hy | hy
  · exact absurd (hx.trans hz.symm) hxz
  · exact absurd (hx.trans hz.symm) hxz
  · exact absurd (hx.trans hy.symm) hxy
  · rw [hx]; exact h1 z hz y hy (Ne.symm hyz)
  · exact absurd (hy.trans hz.symm) hyz
  · rw [hz]; exact h2 x hx y hy hxy
  · rw [hy, EuclideanGeometry.angle_comm]; exact h1 z hz x hx (Ne.symm hxz)
  · exact hP x hx z hz y hy hxz hyz hxy

/-- Rotating `q` about `p` by a small angle keeps it off `P` and keeps the strict angle bound
of `{q} ∪ P` (finitely many strict inequalities, each continuous at a non-degenerate triple). -/
lemma eventually_rotate_valid {α : ℝ} {P : Finset ℂ} {p q : ℂ} (hqP : q ∉ P)
    (hB : StrictAngleBound α (insert q P)) :
    ∀ᶠ (η : ℝ) in nhds 0, p + (q - p) * Complex.exp ((η : ℂ) * Complex.I) ∉ P ∧
      StrictAngleBound α (insert (p + (q - p) * Complex.exp ((η : ℂ) * Complex.I)) P) := by
  set f : ℝ → ℂ := fun η => p + (q - p) * Complex.exp ((η : ℂ) * Complex.I) with hf
  have hf0 : f 0 = q := by simp [hf]
  have hfc : Continuous f := by fun_prop
  have hP : StrictAngleBound α P := strictAngleBound_mono hB (Finset.subset_insert _ _)
  have hne : ∀ z ∈ P, ∀ᶠ η in nhds (0 : ℝ), f η ≠ z := fun z hz =>
    hfc.continuousAt.eventually_ne (by rw [hf0]; exact fun h => hqP (h ▸ hz))
  have h1 : ∀ z ∈ P, ∀ y ∈ P, ∀ᶠ η in nhds (0 : ℝ),
      z ≠ y → EuclideanGeometry.angle (f η) z y < π - α := by
    intro z hz y hy
    by_cases hzy : z = y
    · exact Filter.Eventually.of_forall fun _ h => absurd hzy h
    have hzq : z ≠ q := fun h => hqP (h ▸ hz)
    have hyq : y ≠ q := fun h => hqP (h ▸ hy)
    have hg := EuclideanGeometry.continuousAt_angle (x := (q, z, y)) (Ne.symm hzq) (Ne.symm hzy)
    have hF : ContinuousAt (fun η : ℝ => (f η, z, y)) 0 := by fun_prop
    have hc := hg.comp_of_eq hF (by simp [hf0])
    have hlt : ((fun w : ℂ × ℂ × ℂ => EuclideanGeometry.angle w.1 w.2.1 w.2.2) ∘
        (fun η : ℝ => (f η, z, y))) 0 < π - α := by
      simp only [Function.comp, hf0]
      exact hB q (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) y
        (Finset.mem_insert_of_mem hy) (Ne.symm hzq) (Ne.symm hzy) (Ne.symm hyq)
    exact (hc.eventually_lt continuousAt_const hlt).mono fun _ h _ => h
  have h2 : ∀ x ∈ P, ∀ y ∈ P, ∀ᶠ η in nhds (0 : ℝ),
      x ≠ y → EuclideanGeometry.angle x (f η) y < π - α := by
    intro x hx y hy
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall fun _ h => absurd hxy h
    have hxq : x ≠ q := fun h => hqP (h ▸ hx)
    have hyq : y ≠ q := fun h => hqP (h ▸ hy)
    have hg := EuclideanGeometry.continuousAt_angle (x := (x, q, y)) hxq hyq
    have hF : ContinuousAt (fun η : ℝ => (x, f η, y)) 0 := by fun_prop
    have hc := hg.comp_of_eq hF (by simp [hf0])
    have hlt : ((fun w : ℂ × ℂ × ℂ => EuclideanGeometry.angle w.1 w.2.1 w.2.2) ∘
        (fun η : ℝ => (x, f η, y))) 0 < π - α := by
      simp only [Function.comp, hf0]
      exact hB x (Finset.mem_insert_of_mem hx) q (Finset.mem_insert_self _ _) y
        (Finset.mem_insert_of_mem hy) hxq hyq hxy
    exact (hc.eventually_lt continuousAt_const hlt).mono fun _ h _ => h
  have hA := (Filter.eventually_all_finset P).2 hne
  have hB1 := (Filter.eventually_all_finset P).2 fun z hz => (Filter.eventually_all_finset P).2 (h1 z hz)
  have hB2 := (Filter.eventually_all_finset P).2 fun x hx => (Filter.eventually_all_finset P).2 (h2 x hx)
  filter_upwards [hA, hB1, hB2] with η ha hb1 hb2
  exact ⟨fun h => ha _ h rfl, strictAngleBound_insert hP hb1 hb2⟩

/-! ### 4. Cell facts at a counterclockwise hull edge -/

section Cell

variable {n : ℕ} {S : Finset ℂ} {p q : ℂ} {φ : ℝ}

/-- The `+ε` cell is shorter than `u`: the bearing `θ + u` is not generic. -/
lemma eps_lt (hn : 3 ≤ n) (hE : IsCCWHullEdge S p q)
    (hEps : EpsAfter n S (Complex.arg (q - p)) φ) : φ < Complex.arg (q - p) + π / n := by
  by_contra h
  have h := not_lt.mp h
  have hG := hEps.2 (Complex.arg (q - p) + π / n) (by linarith [(u_facts hn).1]) h
  have := (hG p hE.1 q hE.2.1 hE.2.2.1).2.1
  rw [add_sub_cancel_right, coneL_lift_self (cong2Pi_refl _)] at this
  exact this rfl

lemma left_of_edge (hE : IsCCWHullEdge S p q) {z : ℂ} (hz : z ∈ S) (hzp : z ≠ p) (hzq : z ≠ q) :
    0 < coneL (Complex.arg (q - p)) (z - p) :=
  hE.2.2.2 z hz hzp hzq

lemma coneL_q_sub (hE : IsCCWHullEdge S p q) {z : ℂ} (hz : z ∈ S) (hzp : z ≠ p)
    (hzq : z ≠ q) : 0 < coneL (Complex.arg (q - p)) (z - q) := by
  rw [show z - q = (z - p) - (q - p) by ring, coneL_sub, coneL_lift_self (cong2Pi_refl _),
    sub_zero]
  exact left_of_edge hE hz hzp hzq

variable (hn : 3 ≤ n) (hB : StrictAngleBound (π / n) S) (hE : IsCCWHullEdge S p q)
  (hEps : EpsAfter n S (Complex.arg (q - p)) φ)
include hn hB hE hEps

/-- `W2D(1)`: `p` minimises `coneL (φ - u)`. -/
lemma coneL_minus_pos {z : ℂ} (hz : z ∈ S) (hzp : z ≠ p) : 0 < coneL (φ - π / n) (z - p) := by
  obtain ⟨hu, hu2⟩ := u_facts hn
  have hφ := eps_lt hn hE hEps
  have hθφ := hEps.1
  by_cases hzq : z = q
  · rw [hzq]
    exact coneL_pos_of_lift (sub_ne_zero.mpr hE.2.2.1.symm) (cong2Pi_refl _) (by linarith)
      (by linarith)
  · have hneg : coneL (Complex.arg (q - p)) (p - z) < 0 := by
      rw [show p - z = -(z - p) by ring, coneL_neg]; linarith [left_of_edge hE hz hzp hzq]
    obtain ⟨s, hs, hs1, hs2⟩ := exists_lift_of_coneL_neg hneg
    have hgap := turn_gap (by omega) hB hz hE.1 hE.2.1 hzp hE.2.2.1 hs (cong2Pi_refl _)
    rw [abs_of_neg (by linarith)] at hgap
    have hl := cong2Pi_neg_lift (sub_ne_zero.mpr (Ne.symm hzp)) hs
    rw [neg_sub] at hl
    exact coneL_pos_of_lift (sub_ne_zero.mpr hzp) hl (by linarith) (by linarith)

/-- `W2D(1)`: `q` minimises `coneL (φ + u)`. -/
lemma coneL_plus_pos {z : ℂ} (hz : z ∈ S) (hzq : z ≠ q) : 0 < coneL (φ + π / n) (z - q) := by
  obtain ⟨hu, hu2⟩ := u_facts hn
  have hφ := eps_lt hn hE hEps
  have hθφ := hEps.1
  by_cases hzp : z = p
  · rw [hzp]
    have hl := cong2Pi_neg_lift (sub_ne_zero.mpr hE.2.2.1.symm)
      (cong2Pi_refl (Complex.arg (q - p)))
    rw [neg_sub] at hl
    exact coneL_pos_of_lift (sub_ne_zero.mpr hE.2.2.1) hl (by linarith) (by linarith)
  · obtain ⟨t, ht, ht1, ht2⟩ := exists_lift_of_coneL_pos (coneL_q_sub hE hz hzp hzq)
    have hgap := turn_gap (by omega) hB hE.1 hE.2.1 hz hE.2.2.1 (Ne.symm hzq)
      (cong2Pi_refl _) ht
    rw [abs_of_neg (by linarith)] at hgap
    have hfar : φ + π / n < t := by
      by_contra hle
      have hG := hEps.2 (t - π / n) (by linarith) (by linarith [not_lt.mp hle])
      have := (hG q hE.2.1 z hz (Ne.symm hzq)).2.2
      rw [sub_add_cancel, coneL_lift_self ht] at this
      exact this rfl
    exact coneL_pos_of_lift (sub_ne_zero.mpr hzq) ht hfar (by linarith)

/-- `q` sends no window chord. -/
lemma q_no_out {z : ℂ} (hz : z ∈ S) (hzq : z ≠ q) : ¬ InWindow n φ (z - q) := fun hw =>
  absurd ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hzq, hw⟩).2
    (not_lt.mpr (coneL_plus_pos hn hB hE hEps hz hzq).le)

/-- `p` receives no window chord. -/
lemma p_no_in {z : ℂ} (hz : z ∈ S) (hzp : z ≠ p) : ¬ InWindow n φ (p - z) := by
  intro hw
  have h := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr (Ne.symm hzp), hw⟩).1
  rw [show p - z = -(z - p) by ring, coneL_neg] at h
  linarith [coneL_minus_pos hn hB hE hEps hz hzp]

omit hB in
/-- A window chord `p → z` (`z ≠ q`) has its offset in `H+`. -/
lemma up_offset {z : ℂ} (hz : z ∈ S) (hzp : z ≠ p) (hzq : z ≠ q) (hw : InWindow n φ (z - p)) :
    φ < windowLift φ (z - p) := by
  obtain ⟨hu, hu2⟩ := u_facts hn
  have hφ := eps_lt hn hE hEps
  have hθφ := hEps.1
  obtain ⟨h1, h2⟩ := windowLift_mem (by omega) hw
  have ht := cong2Pi_windowLift φ (z - p)
  have hθ := (lift_of_coneL_pos ht (left_of_edge hE hz hzp hzq) (by linarith)
    (by linarith)).1
  by_contra hle
  have hG := hEps.2 _ hθ (not_lt.mp hle)
  exact (hG p hE.1 z hz (Ne.symm hzp)).1 (coneL_lift_self ht)

omit hB in
/-- A window chord `z → q` (`z ≠ p`) has its offset below `θ`, hence in `H-`. -/
lemma down_lift {z : ℂ} (hz : z ∈ S) (hzp : z ≠ p) (hzq : z ≠ q) (hw : InWindow n φ (q - z)) :
    windowLift φ (q - z) < Complex.arg (q - p) := by
  obtain ⟨hu, hu2⟩ := u_facts hn
  have hφ := eps_lt hn hE hEps
  have hθφ := hEps.1
  obtain ⟨h1, h2⟩ := windowLift_mem (by omega) hw
  have hneg : coneL (Complex.arg (q - p)) (q - z) < 0 := by
    rw [show q - z = -(z - q) by ring, coneL_neg]; linarith [coneL_q_sub hE hz hzp hzq]
  exact (lift_of_coneL_neg (cong2Pi_windowLift φ (q - z)) hneg (by linarith) (by linarith)).2

/-- **`W2D(2)`.** Every `l ∈ TL`, `r ∈ BR` spans a window chord `l → r`. -/
theorem TL_BR_window {l r : ℂ} (hl : l ∈ TL n S p q φ) (hr : r ∈ BR n S p q φ) :
    InWindow n φ (r - l) := by
  obtain ⟨hlS, hlp, hlq, hlw, hln⟩ := mem_TL.mp hl
  obtain ⟨hrS, hrp, hrq, hrn, hrw⟩ := mem_BR.mp hr
  obtain ⟨a1, a2⟩ := (inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr (Ne.symm hlq), hlw⟩
  obtain ⟨b1, b2⟩ := (inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hrp, hrw⟩
  have c1 := coneL_minus_pos hn hB hE hEps hlS hlp
  have c2 := coneL_plus_pos hn hB hE hEps hrS hrq
  have d1 : 0 ≤ coneL (φ + π / n) (l - p) := by
    by_contra h
    exact hln ((inWindow_iff_cone hn).mpr ⟨c1, not_le.mp h⟩).2
  have d2 : coneL (φ - π / n) (q - r) ≤ 0 := by
    by_contra h
    have e : coneL (φ + π / n) (q - r) < 0 := by
      rw [show q - r = -(r - q) by ring, coneL_neg]; linarith
    exact hrn ((inWindow_iff_cone hn).mpr ⟨not_le.mp h, e⟩).2
  refine ((inWindow_iff_cone hn).mpr ⟨?_, ?_⟩).2
  · rw [show r - l = (q - l) - (q - r) by ring, coneL_sub]; linarith
  · rw [show r - l = (r - p) - (l - p) by ring, coneL_sub]; linarith

/-- **`PS`.** `TL` or `BR` holds no peak. -/
theorem peak_side :
    (∀ l ∈ TL n S p q φ, l ∉ RR S n φ) ∨ (∀ r ∈ BR n S p q φ, r ∉ RR S n φ) := by
  by_cases hTL : ∀ l ∈ TL n S p q φ, l ∉ RR S n φ
  · exact Or.inl hTL
  · refine Or.inr fun r hr hrR => hTL fun l hl hlR => ?_
    have hlr : l ≠ r := fun h => (mem_TL.mp hl).2.2.2.2 (h ▸ (mem_BR.mp hr).2.2.2.2)
    exact not_inWindow_of_mem_RR hlR hrR hlr (TL_BR_window hn hB hE hEps hl hr)

/-- A peak-free `BR` site sends no window chord. -/
lemma BR_no_out (hBR : ∀ r ∈ BR n S p q φ, r ∉ RR S n φ) {r w : ℂ} (hr : r ∈ BR n S p q φ)
    (hw : w ∈ S) (hwr : w ≠ r) : ¬ InWindow n φ (w - r) := by
  intro hwin
  obtain ⟨hrS, hrp, hrq, -, hrw⟩ := mem_BR.mp hr
  have hR : r ∈ R S n φ := mem_R.mpr ⟨hrS, ⟨w, hw, hwr, hwin⟩, ⟨p, hE.1, Ne.symm hrp, hrw⟩⟩
  rw [R_eq_RL_union_RR (by omega) hB, Finset.mem_union] at hR
  rcases hR with hL | hRR
  · have := ((mem_RL.mp hL).2 p hE.1 (Ne.symm hrp)).1 hrw
    linarith [up_offset hn hE hEps hrS hrp hrq hrw]
  · exact hBR r hr hRR

/-- A peak-free `TL` site receives no window chord. -/
lemma TL_no_in (hTL : ∀ l ∈ TL n S p q φ, l ∉ RR S n φ) {l w : ℂ} (hl : l ∈ TL n S p q φ)
    (hw : w ∈ S) (hwl : w ≠ l) : ¬ InWindow n φ (l - w) := by
  intro hwin
  obtain ⟨hlS, hlp, hlq, hlw, -⟩ := mem_TL.mp hl
  have hR : l ∈ R S n φ := mem_R.mpr ⟨hlS, ⟨q, hE.2.1, Ne.symm hlq, hlw⟩, ⟨w, hw, hwl, hwin⟩⟩
  rw [R_eq_RL_union_RR (by omega) hB, Finset.mem_union] at hR
  rcases hR with hL | hRR
  · have := ((mem_RL.mp hL).2 q hE.2.1 (Ne.symm hlq)).2 hlw
    linarith [down_lift hn hE hEps hlS hlp hlq hlw, hEps.1]
  · exact hTL l hl hRR

/-- With `BR` peak-free, `{q} ∪ BR` is window-free, so it has at most `2U` sites. -/
theorem card_q_union_BR_le (hBR : ∀ r ∈ BR n S p q φ, r ∉ RR S n φ) :
    (insert q (BR n S p q φ)).card ≤ 2 * 2 ^ (n - 3) := by
  have hsub : insert q (BR n S p q φ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact h ▸ hE.2.1
    · exact (mem_BR.mp h).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) φ ?_
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · rw [ha]; exact q_no_out hn hB hE hEps (mem_BR.mp hb).1 (mem_BR.mp hb).2.2.1
  · rw [hb]; exact (mem_BR.mp ha).2.2.2.1
  · exact BR_no_out hn hB hE hEps hBR ha (mem_BR.mp hb).1 (Ne.symm hab)

/-- With `TL` peak-free, `{p} ∪ TL` is window-free, so it has at most `2U` sites. -/
theorem card_p_union_TL_le (hTL : ∀ l ∈ TL n S p q φ, l ∉ RR S n φ) :
    (insert p (TL n S p q φ)).card ≤ 2 * 2 ^ (n - 3) := by
  have hsub : insert p (TL n S p q φ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact h ▸ hE.1
    · exact (mem_TL.mp h).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) φ ?_
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · rw [ha]; exact (mem_TL.mp hb).2.2.2.2
  · rw [hb]; exact p_no_in hn hB hE hEps (mem_TL.mp ha).1 (mem_TL.mp ha).2.1
  · exact TL_no_in hn hB hE hEps hTL hb (mem_TL.mp ha).1 hab

omit hn hB hE hEps in
lemma quadrant_cases {z : ℂ} (hz : z ∈ S) :
    z = p ∨ z = q ∨ z ∈ TL n S p q φ ∨ z ∈ BL n S p q φ ∨ z ∈ BR n S p q φ ∨
      z ∈ TR n S p q φ := by
  by_cases hzp : z = p
  · exact Or.inl hzp
  by_cases hzq : z = q
  · exact Or.inr (Or.inl hzq)
  by_cases h1 : InWindow n φ (q - z) <;> by_cases h2 : InWindow n φ (z - p)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_BL.mpr ⟨hz, hzp, hzq, h1, h2⟩))))
  · exact Or.inr (Or.inr (Or.inl (mem_TL.mpr ⟨hz, hzp, hzq, h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_BR.mpr ⟨hz, hzp, hzq, h1, h2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_TR.mpr ⟨hz, hzp, hzq, h1, h2⟩)))))

/-- **Lemma R'** (Opus-52). No `W2` hypothesis: `TR` is counted separately. -/
theorem lemma_R_prime :
    ((∀ r ∈ BR n S p q φ, r ∉ RR S n φ) →
        S.card ≤ 2 * 2 ^ (n - 3) + (WingA n S p q φ).card + (TR n S p q φ).card) ∧
      ((∀ l ∈ TL n S p q φ, l ∉ RR S n φ) →
        S.card ≤ 2 * 2 ^ (n - 3) + (WingB n S p q φ).card + (TR n S p q φ).card) := by
  constructor
  · intro hBR
    have hsub : S ⊆ (WingA n S p q φ ∪ insert q (BR n S p q φ)) ∪ TR n S p q φ := by
      intro z hz
      simp only [Finset.mem_union, WingA, Finset.mem_insert]
      rcases quadrant_cases (n := n) (φ := φ) (p := p) (q := q) hz with
        h | h | h | h | h | h <;> tauto
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (WingA n S p q φ ∪ insert q (BR n S p q φ)) (TR n S p q φ)
    have h3 := Finset.card_union_le (WingA n S p q φ) (insert q (BR n S p q φ))
    have h4 := card_q_union_BR_le hn hB hE hEps hBR
    omega
  · intro hTL
    have hsub : S ⊆ (WingB n S p q φ ∪ insert p (TL n S p q φ)) ∪ TR n S p q φ := by
      intro z hz
      simp only [Finset.mem_union, WingB, Finset.mem_insert]
      rcases quadrant_cases (n := n) (φ := φ) (p := p) (q := q) hz with
        h | h | h | h | h | h <;> tauto
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (WingB n S p q φ ∪ insert p (TL n S p q φ)) (TR n S p q φ)
    have h3 := Finset.card_union_le (WingB n S p q φ) (insert p (TL n S p q φ))
    have h4 := card_p_union_TL_le hn hB hE hEps hTL
    omega

omit hB in
/-- **Apex A.** `q` is a strictly `u`-sharp apex of `{q} ∪ WingA` with `θ₀ = φ - u + π`. -/
theorem WingA_sharp : IsSharpApex n (insert q (WingA n S p q φ)) q := by
  obtain ⟨hu, hu2⟩ := u_facts hn
  have hφ := eps_lt hn hE hEps
  have hθφ := hEps.1
  refine ⟨Finset.mem_insert_self _ _, φ - π / n + π, ?_⟩
  intro x hx hxq
  have hxA : x ∈ WingA n S p q φ := (Finset.mem_insert.mp hx).resolve_left hxq
  rcases Finset.mem_insert.mp hxA with hxp | hx'
  · rw [hxp]
    have hl := cong2Pi_neg_lift (sub_ne_zero.mpr hE.2.2.1.symm)
      (cong2Pi_refl (Complex.arg (q - p)))
    rw [neg_sub] at hl
    exact ⟨Complex.arg (q - p) + π, ⟨by linarith, by linarith⟩, _,
      norm_pos_iff.mpr (sub_ne_zero.mpr hE.2.2.1), polar_of_lift hl⟩
  · have hmem : x ∈ S ∧ x ≠ p ∧ x ≠ q ∧ InWindow n φ (q - x) := by
      rcases Finset.mem_union.mp hx' with h | h
      · obtain ⟨a, b, c, d, -⟩ := mem_TL.mp h; exact ⟨a, b, c, d⟩
      · obtain ⟨a, b, c, d, -⟩ := mem_BL.mp h; exact ⟨a, b, c, d⟩
    obtain ⟨hxS, hxp, hxq', hw⟩ := hmem
    have hs1 := (windowLift_mem (by omega) hw).1
    have hs2 := down_lift hn hE hEps hxS hxp hxq' hw
    have hl := cong2Pi_neg_lift (sub_ne_zero.mpr (Ne.symm hxq')) (cong2Pi_windowLift φ (q - x))
    rw [neg_sub] at hl
    exact ⟨windowLift φ (q - x) + π, ⟨by linarith, by linarith⟩, _,
      norm_pos_iff.mpr (sub_ne_zero.mpr hxq'), polar_of_lift hl⟩

/-- **Wing A bound** from `ONE-SHARP_{3U+1}`. -/
theorem WingA_card_le : (WingA n S p q φ).card ≤ 3 * 2 ^ (n - 3) := by
  have hqA : q ∉ WingA n S p q φ := by
    simp only [WingA, Finset.mem_insert, Finset.mem_union, mem_TL, mem_BL]
    rintro (h | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩)
    · exact hE.2.2.1 h.symm
    · exact h rfl
    · exact h rfl
  have hsub : insert q (WingA n S p q φ) ⊆ S := by
    intro z hz
    simp only [WingA, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with h | h | h | h
    · exact h ▸ hE.2.1
    · exact h ▸ hE.1
    · exact (mem_TL.mp h).1
    · exact (mem_BL.mp h).1
  have h := card_le_three_mul_add_one_of_sharp_apex hn (strictAngleBound_mono hB hsub)
    (WingA_sharp hn hE hEps)
  rw [Finset.card_insert_of_notMem hqA] at h
  omega

/-- **Apex B** (Opus-48 `B(2)` `η`-rotation). From `p`, the sites of `BR ∪ BL` lie at lifted
bearings in `(φ, θ + u]` and `q` at `θ`. Rotating `q` about `p` by `0 < η < φ - θ` keeps the set
valid and puts every bearing in `[θ + η, θ + u]`, so `p` becomes a strictly sharp apex. -/
theorem WingB_card_le : (WingB n S p q φ).card ≤ 3 * 2 ^ (n - 3) := by
  obtain ⟨hu, hu2⟩ := u_facts hn
  have hφ := eps_lt hn hE hEps
  have hθφ := hEps.1
  set D := BR n S p q φ ∪ BL n S p q φ with hD
  have hDmem : ∀ x ∈ D, x ∈ S ∧ x ≠ p ∧ x ≠ q ∧ InWindow n φ (x - p) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨a, b, c, -, d⟩ := mem_BR.mp h; exact ⟨a, b, c, d⟩
    · obtain ⟨a, b, c, -, d⟩ := mem_BL.mp h; exact ⟨a, b, c, d⟩
  have hlift : ∀ x ∈ D, φ < windowLift φ (x - p) ∧
      windowLift φ (x - p) ≤ Complex.arg (q - p) + π / n := by
    intro x hx
    obtain ⟨hxS, hxp, hxq, hw⟩ := hDmem x hx
    have h1 := up_offset hn hE hEps hxS hxp hxq hw
    refine ⟨h1, ?_⟩
    by_contra hgt
    have hgt := not_le.mp hgt
    have h2 := (windowLift_mem (by omega) hw).2
    have hG := hEps.2 (windowLift φ (x - p) - π / n) (by linarith) (by linarith)
    have := (hG p hE.1 x hxS (Ne.symm hxp)).2.2
    rw [sub_add_cancel, coneL_lift_self (cong2Pi_windowLift φ (x - p))] at this
    exact this rfl
  have hpD : p ∉ D := fun h => (hDmem p h).2.1 rfl
  have hqD : q ∉ D := fun h => (hDmem q h).2.2.1 rfl
  have hqP : q ∉ insert p D := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hE.2.2.1 h.symm
    · exact hqD h
  have hsub : insert q (insert p D) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact h ▸ hE.2.1
    rcases Finset.mem_insert.mp h with h | h
    · exact h ▸ hE.1
    · exact (hDmem z h).1
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp
    (eventually_rotate_valid (p := p) hqP (strictAngleBound_mono hB hsub))
  have hm : 0 < min ε (φ - Complex.arg (q - p)) := lt_min hε (by linarith)
  have hm1 := min_le_left ε (φ - Complex.arg (q - p))
  have hm2 := min_le_right ε (φ - Complex.arg (q - p))
  set η := min ε (φ - Complex.arg (q - p)) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨hq'P, hval⟩ := hεP (show dist η 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith)
  have hsharp : IsSharpApex n
      (insert (p + (q - p) * Complex.exp ((η : ℂ) * Complex.I)) (insert p D)) p := by
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Complex.arg (q - p) + η / 2, ?_⟩
    intro x hx hxp
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      refine ⟨Complex.arg (q - p) + η, ⟨by linarith, by linarith⟩, ‖q - p‖,
        norm_pos_iff.mpr (sub_ne_zero.mpr hE.2.2.1.symm), ?_⟩
      have e := Complex.norm_mul_exp_arg_mul_I (q - p)
      rw [add_sub_cancel_left]
      calc (q - p) * Complex.exp ((η : ℂ) * Complex.I)
          = ((‖q - p‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (q - p) : ℂ) * Complex.I) *
              Complex.exp ((η : ℂ) * Complex.I) := by rw [e]
        _ = ((‖q - p‖ : ℝ) : ℂ) *
              Complex.exp (((Complex.arg (q - p) + η : ℝ) : ℂ) * Complex.I) := by
          push_cast; rw [add_mul, Complex.exp_add]; ring
    · rcases Finset.mem_insert.mp h with h | h
      · exact absurd h hxp
      · obtain ⟨hxS, hxp', hxq, hw⟩ := hDmem x h
        obtain ⟨l1, l2⟩ := hlift x h
        exact ⟨windowLift φ (x - p), ⟨by linarith, by linarith⟩, _,
          norm_pos_iff.mpr (sub_ne_zero.mpr hxp'), polar_of_lift (cong2Pi_windowLift φ (x - p))⟩
  have hcard := card_le_three_mul_add_one_of_sharp_apex hn hval hsharp
  rw [Finset.card_insert_of_notMem hq'P, Finset.card_insert_of_notMem hpD] at hcard
  have hW : (WingB n S p q φ).card = D.card + 1 := by
    rw [WingB, ← hD]; exact Finset.card_insert_of_notMem hqD
  omega

end Cell

/-! ### 5. Theorem R at a `W2` hull-edge cell -/

/-- **Theorem R** (Opus-43, Astra-30 patches). `W2` at the `+ε` cell of a counterclockwise hull
edge gives `|S| ≤ 5U`. -/
theorem card_le_five_mul_of_W2_hullEdge {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) S) {p q : ℂ} {φ : ℝ}
    (hE : IsCCWHullEdge S p q) (hEps : EpsAfter n S (Complex.arg (q - p)) φ)
    (hW2 : TR n S p q φ = ∅) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hA, hBw⟩ := lemma_R_prime hn3 hB hE hEps
  rw [hW2, Finset.card_empty] at hA hBw
  rcases peak_side hn3 hB hE hEps with h | h
  · have h1 := hBw h
    have h2 := WingB_card_le hn3 hB hE hEps
    omega
  · have h1 := hA h
    have h2 := WingA_card_le hn3 hB hE hEps
    omega

/-! ### 6. Theorem A: a longest counterclockwise hull edge with a `+ε` cell -/

/-- Two sites on one ray from `a`, the nearer at `b`: the straight turn at `b` is invalid. -/
lemma false_of_same_ray_lt {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b)
    (hlt : ‖b - a‖ < ‖c - a‖) (harg : Complex.arg (b - a) = Complex.arg (c - a)) : False := by
  have hnb : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hbc : b ≠ c := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ‖c - a‖ / ‖b - a‖ := ⟨_, rfl⟩
  have hk1 : 1 < k := by rw [hk, lt_div_iff₀ hnb]; linarith
  have hca : c - a = (k : ℂ) * (b - a) := by
    rw [hk]
    apply Complex.ext_norm_arg
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hnb.ne']
    · rw [Complex.arg_real_mul _ (by linarith), harg]
  have hcb : c - b = ((k - 1 : ℝ) : ℂ) * (b - a) := by
    rw [show c - b = (c - a) - (b - a) by ring, hca]; push_cast; ring
  have harg2 : Complex.arg (c - b) = Complex.arg (b - a) := by
    rw [hcb]; exact Complex.arg_real_mul _ (by linarith)
  have hgap := turn_gap hn hB ha hb hc hab hbc (cong2Pi_refl _)
    (show Cong2Pi (Complex.arg (b - a)) (Complex.arg (c - b)) by rw [harg2]; exact cong2Pi_refl _)
  rw [sub_self, abs_zero] at hgap
  have : (0 : ℝ) ≤ π / n := div_nonneg Real.pi_pos.le (Nat.cast_nonneg n)
  linarith

lemma false_of_same_ray {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (harg : Complex.arg (b - a) = Complex.arg (c - a)) : False := by
  rcases lt_trichotomy ‖b - a‖ ‖c - a‖ with h | h | h
  · exact false_of_same_ray_lt hn hB ha hb hc hab h harg
  · exact hbc (sub_left_inj.mp (Complex.ext_norm_arg h harg))
  · exact false_of_same_ray_lt hn hB ha hc hb hac h harg.symm

/-- A valid set with two or more sites has a counterclockwise hull edge: the lowest-leftmost
site `p` and the site `q` of least bearing from `p`. -/
theorem exists_ccwHullEdge {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (hS : 2 ≤ S.card) : ∃ p q : ℂ, IsCCWHullEdge S p q := by
  obtain ⟨p, hp, hpmin⟩ := S.exists_min_image (fun z => toLex (z.im, z.re))
    (Finset.card_pos.mp (by omega))
  have hlow : ∀ z ∈ S, z ≠ p → 0 ≤ (z - p).im ∧ Complex.arg (z - p) < π := by
    intro z hz hzp
    have h := Prod.Lex.toLex_le_toLex.mp (hpmin z hz)
    dsimp only at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨by rw [Complex.sub_im]; linarith,
        Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [Complex.sub_im]; exact ne_of_gt (by linarith)))⟩
    · rcases lt_or_eq_of_le h2 with h2 | h2
      · exact ⟨by rw [Complex.sub_im]; linarith,
          Complex.arg_lt_pi_iff.mpr (Or.inl (by rw [Complex.sub_re]; linarith))⟩
      · exact absurd (Complex.ext h2.symm h1.symm) hzp
  have hE' : (S.erase p).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega)
  obtain ⟨q, hq, hqmin⟩ := (S.erase p).exists_min_image (fun z => Complex.arg (z - p)) hE'
  obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq
  refine ⟨p, q, hp, hqS, Ne.symm hqp, fun z hz hzp hzq => ?_⟩
  have hle : Complex.arg (q - p) ≤ Complex.arg (z - p) :=
    hqmin z (Finset.mem_erase.mpr ⟨hzp, hz⟩)
  have hne : Complex.arg (q - p) ≠ Complex.arg (z - p) := fun h =>
    false_of_same_ray hn hB hp hqS hz (Ne.symm hqp) (Ne.symm hzp) (Ne.symm hzq) h
  have hlt := lt_of_le_of_ne hle hne
  have h0 := Complex.arg_nonneg_iff.mpr (hlow q hqS hqp).1
  have hπ := (hlow z hz hzp).2
  rw [coneL_eq]
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzp))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

lemma eventually_sin_ne (x θ : ℝ) :
    ∀ᶠ ψ in nhdsWithin θ (Set.Ioi θ), Real.sin (x - ψ) ≠ 0 := by
  by_cases h : Real.sin (x - θ) = 0
  · have hc : Real.cos (x - θ) ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq (x - θ)
      rw [h, hc] at this; norm_num at this
    have hmem : Set.Ioo θ (θ + π) ∈ nhdsWithin θ (Set.Ioi θ) :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr
        ⟨θ + π, Set.mem_Ioi.mpr (by linarith [Real.pi_pos]), Set.Subset.rfl⟩
    filter_upwards [hmem] with ψ hψ
    rw [show x - ψ = (x - θ) - (ψ - θ) by ring, Real.sin_sub, h, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hc
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.1]) (by linarith [hψ.2])).ne'
  · have hcont : Continuous fun ψ : ℝ => Real.sin (x - ψ) := by fun_prop
    exact (hcont.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

lemma eventually_coneL_ne {θ : ℝ} {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    ∀ᶠ ψ in nhdsWithin θ (Set.Ioi θ), coneL (ψ + c) w ≠ 0 := by
  filter_upwards [eventually_sin_ne (Complex.arg w - c) θ] with ψ h
  rw [coneL_eq, show Complex.arg w - (ψ + c) = Complex.arg w - c - ψ by ring]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hw) h

/-- Every bearing has a `+ε` cell: finitely many pairs, each non-generic only on a discrete set
of bearings. -/
theorem exists_epsAfter (n : ℕ) (S : Finset ℂ) (θ : ℝ) : ∃ φ, EpsAfter n S θ φ := by
  have hG : ∀ᶠ ψ in nhdsWithin θ (Set.Ioi θ), GenericDir n S ψ := by
    have h : ∀ a ∈ S, ∀ b ∈ S, ∀ᶠ ψ in nhdsWithin θ (Set.Ioi θ), a ≠ b →
        coneL ψ (b - a) ≠ 0 ∧ coneL (ψ - π / n) (b - a) ≠ 0 ∧
          coneL (ψ + π / n) (b - a) ≠ 0 := by
      intro a _ b _
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun _ h => absurd hab h
      have hw : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      filter_upwards [eventually_coneL_ne (θ := θ) hw 0,
        eventually_coneL_ne (θ := θ) hw (-(π / n)),
        eventually_coneL_ne (θ := θ) hw (π / n)] with ψ h1 h2 h3 _
      rw [add_zero] at h1
      rw [← sub_eq_add_neg] at h2
      exact ⟨h1, h2, h3⟩
    have h' := (Filter.eventually_all_finset S).2 fun a ha =>
      (Filter.eventually_all_finset S).2 (h a ha)
    filter_upwards [h'] with ψ hψ
    exact fun a ha b hb hab => hψ a ha b hb hab
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hG
  have hu' : θ < u := hu
  exact ⟨(θ + u) / 2, by linarith, fun ψ h1 h2 => hsub ⟨h1, by linarith⟩⟩

/-- **Theorem A** (Opus-48). A valid set with two or more sites has a longest counterclockwise
hull edge, and its bearing has a `+ε` cell. -/
theorem exists_longestHullEdgeEpsCell {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (hS : 2 ≤ S.card) :
    ∃ (p q : ℂ) (φ : ℝ), IsCCWHullEdge S p q ∧
      (∀ p' q' : ℂ, IsCCWHullEdge S p' q' → ‖q' - p'‖ ≤ ‖q - p‖) ∧
      EpsAfter n S (Complex.arg (q - p)) φ := by
  classical
  set Ed := (S ×ˢ S).filter (fun x : ℂ × ℂ => IsCCWHullEdge S x.1 x.2) with hEd
  have hmem : ∀ x : ℂ × ℂ, x ∈ Ed ↔ IsCCWHullEdge S x.1 x.2 := by
    intro x
    rw [hEd, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩
  obtain ⟨p₀, q₀, hE₀⟩ := exists_ccwHullEdge hn hB hS
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ :=
    Ed.exists_max_image (fun x => ‖x.2 - x.1‖) ⟨(p₀, q₀), (hmem _).2 hE₀⟩
  obtain ⟨φ, hφ⟩ := exists_epsAfter n S (Complex.arg (q - p))
  exact ⟨p, q, φ, (hmem _).1 hpq, fun p' q' h => hmax (p', q') ((hmem _).2 h), hφ⟩

/-! ### 7. Conditional Sendov bridges -/

/-- **NO-BASE** at exactly `5U + 1` points: some counterclockwise hull edge has `W2` at a `+ε`
cell. -/
def NoBaseProp : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
    S.card = 5 * 2 ^ (n - 3) + 1 →
      ∃ (p q : ℂ) (φ : ℝ), IsCCWHullEdge S p q ∧ EpsAfter n S (Complex.arg (q - p)) φ ∧
        TR n S p q φ = ∅

/-- **WT3** at exactly `5U + 1` points: at every longest `+ε` cell where `W2` fails, the wing on
the peak side plus `TR` has at most `3U` sites. -/
def WT3Prop : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
    S.card = 5 * 2 ^ (n - 3) + 1 →
      ∀ (p q : ℂ) (φ : ℝ), IsCCWHullEdge S p q →
        (∀ p' q' : ℂ, IsCCWHullEdge S p' q' → ‖q' - p'‖ ≤ ‖q - p‖) →
        EpsAfter n S (Complex.arg (q - p)) φ → TR n S p q φ ≠ ∅ →
        ((∀ r ∈ BR n S p q φ, r ∉ RR S n φ) →
            (WingA n S p q φ).card + (TR n S p q φ).card ≤ 3 * 2 ^ (n - 3)) ∧
          ((∀ l ∈ TL n S p q φ, l ∉ RR S n φ) →
            (WingB n S p q φ).card + (TR n S p q φ).card ≤ 3 * 2 ^ (n - 3))

theorem card_le_five_mul_of_no_base (hNB : NoBaseProp) {n : ℕ} (hn : 7 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) : S.card ≤ 5 * 2 ^ (n - 3) := by
  by_contra h
  obtain ⟨T, hTS, hT⟩ :=
    Finset.exists_subset_card_eq (show 5 * 2 ^ (n - 3) + 1 ≤ S.card by omega)
  have hTB := strictAngleBound_mono hB hTS
  obtain ⟨p, q, φ, hE, hEps, hW2⟩ := hNB n hn T hTB hT
  have := card_le_five_mul_of_W2_hullEdge (by omega) hTB hE hEps hW2
  omega

theorem card_le_five_mul_of_wt3 (hWT : WT3Prop) {n : ℕ} (hn : 7 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) : S.card ≤ 5 * 2 ^ (n - 3) := by
  by_contra h
  obtain ⟨T, hTS, hT⟩ :=
    Finset.exists_subset_card_eq (show 5 * 2 ^ (n - 3) + 1 ≤ S.card by omega)
  have hTB := strictAngleBound_mono hB hTS
  have hU : 0 < 2 ^ (n - 3) := by positivity
  obtain ⟨p, q, φ, hE, hL, hEps⟩ := exists_longestHullEdgeEpsCell (by omega) hTB (by omega)
  by_cases hW2 : TR n T p q φ = ∅
  · have := card_le_five_mul_of_W2_hullEdge (by omega) hTB hE hEps hW2
    omega
  · obtain ⟨hA, hBw⟩ := hWT n hn T hTB hT p q φ hE hL hEps hW2
    obtain ⟨hRA, hRB⟩ := lemma_R_prime (by omega) hTB hE hEps
    rcases peak_side (by omega) hTB hE hEps with hTL | hBR
    · have h1 := hRB hTL
      have h2 := hBw hTL
      omega
    · have h1 := hRA hBR
      have h2 := hA hBR
      omega

/-- **Conditional Sendov bridge from NO-BASE** (Opus-43 Theorem R). -/
theorem sendov_of_no_base (hNB : NoBaseProp) {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun _ _ hm h1 h2 => sendov_of_card_le (by omega) h1 h2
    fun _ hB => card_le_five_mul_of_no_base hNB hm hB) hn h1 h2

/-- **Conditional Sendov bridge from WT3** (Opus-52 Lemma R' at the longest `+ε` cell). -/
theorem sendov_of_wt3 (hWT : WT3Prop) {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun _ _ hm h1 h2 => sendov_of_card_le (by omega) h1 h2
    fun _ hB => card_le_five_mul_of_wt3 hWT hm hB) hn h1 h2

end PlanarWindow

end Erdos504


