import Erdos504.SiteWeightSix
import Batteries.Tactic.OpenPrivate

/-!
# Site weight: polar sides of a high internal site

For `n ≥ 4`, a sharp site `p` and an internal polar site `y` with `a_y ≥ n - 3` force
`a_y = n - 3`, and each polar side of `y` around `p` weighs at most `2 ^ (n - 3)`.
One side is tight; there `p` and `y` are both sharp, and the two-sharp cap applies. On the far
side, a bin cover of chord and slot phases gives the cap through `inherited_cap_of_bins`.
Reflection by complex conjugation swaps the two sides.

This proves `PolarInternalHighProp n` for every `n ≥ 4` and discharges that hypothesis from the
five-site cap, the five-site high-count bound, the deletion lemma and the zero-sharp six-site cap.

Private helpers from `SiteWeightSharp` and `SiteWeightSix` are reused through `open private`.
-/

open scoped Real

namespace Erdos504

namespace SiteWeight

open private phase_lift far_iff_lifts abs_arg_div_lifts phase_mem phase_neg_of_pos polar lift_neg
  exp_add_pi angle_eq_abs_arg_div lift_tie_false two_u_lt_pi far_left_ne_zero far_right_ne_zero
  arg_lift arg_mem_of_im_pos lift_ne_zero from Erdos504.SiteWeightSharp
open private im_div_ne_zero abs_arg_div_lt abs_arg_conj from Erdos504.SiteWeightSix

/-! ### Counting and phase tools -/

/-- Reals in `[A, B)` with pairwise gaps at least `w` number at most `⌈(B - A) / w⌉₊`. -/
private lemma card_le_ceil {ι : Type*} (S : Finset ι) (f : ι → ℝ) {A B w : ℝ} (hw : 0 < w)
    (hmem : ∀ s ∈ S, A ≤ f s ∧ f s < B)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → w ≤ |f s - f t|) :
    S.card ≤ ⌈(B - A) / w⌉₊ := by
  have hmaps : ∀ s ∈ S, ⌊(f s - A) / w⌋₊ ∈ Finset.range ⌈(B - A) / w⌉₊ := by
    intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    rw [Finset.mem_range, Nat.floor_lt (div_nonneg (by linarith) hw.le)]
    calc (f s - A) / w < (B - A) / w := div_lt_div_of_pos_right (by linarith) hw
      _ ≤ ⌈(B - A) / w⌉₊ := Nat.le_ceil _
  have hinj : Set.InjOn (fun s => ⌊(f s - A) / w⌋₊) (S : Set ι) := by
    intro s hs t ht hst
    by_contra hne
    have hs' : s ∈ S := hs
    have ht' : t ∈ S := ht
    have h1 := hsep s hs' t ht' hne
    have ha := Nat.floor_le (div_nonneg (by linarith [(hmem s hs').1] : 0 ≤ f s - A) hw.le)
    have hb := Nat.lt_floor_add_one ((f s - A) / w)
    have hc := Nat.floor_le (div_nonneg (by linarith [(hmem t ht').1] : 0 ≤ f t - A) hw.le)
    have hd := Nat.lt_floor_add_one ((f t - A) / w)
    have he : (⌊(f s - A) / w⌋₊ : ℝ) = ⌊(f t - A) / w⌋₊ := by exact_mod_cast hst
    rw [le_div_iff₀ hw] at ha hc
    rw [div_lt_iff₀ hw] at hb hd
    rw [he] at ha hb
    rcases le_abs'.mp h1 with h | h <;> nlinarith
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_range] at h

private lemma ceil_lt_add_one' {x : ℝ} (hx : -1 < x) : (⌈x⌉₊ : ℝ) < x + 1 := by
  rcases le_or_gt 0 x with h | h
  · exact Nat.ceil_lt_add_one h
  · rw [Nat.ceil_eq_zero.mpr h.le, Nat.cast_zero]; linarith

/-- A point of `(A, A + N w]` lies in one of the `N` closed bins of width `w` starting at `A`. -/
private lemma bin_of_interval {A θ w : ℝ} {N : ℕ} (hw : 0 < w) (h1 : A < θ)
    (h2 : θ ≤ A + N * w) :
    ∃ j ∈ Finset.Icc 1 N, A + ((j : ℝ) - 1) * w ≤ θ ∧ θ ≤ A + j * w := by
  have hx0 : 0 < (θ - A) / w := div_pos (by linarith) hw
  have hxN : (θ - A) / w ≤ N := by rw [div_le_iff₀ hw]; linarith
  have hxw : (θ - A) / w * w = θ - A := div_mul_cancel₀ _ hw.ne'
  have hc1 := Nat.le_ceil ((θ - A) / w)
  have hc2 := Nat.ceil_lt_add_one hx0.le
  refine ⟨⌈(θ - A) / w⌉₊, Finset.mem_Icc.mpr ⟨Nat.ceil_pos.mpr hx0, Nat.ceil_le.mpr hxN⟩, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Absolute argument of a quotient in terms of phases. -/
private lemma abs_arg_div_phase {d z w : ℂ} (hd : d ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    |Complex.arg (z / w)| = |phase d z - phase d w| ∨
      |Complex.arg (z / w)| = π - |phase d z - phase d w| := by
  obtain ⟨κ, hκ, hl, -⟩ := phase_lift hd hz
  obtain ⟨κ', hκ', hl', -⟩ := phase_lift hd hw
  have p := phase_mem d z
  have q := phase_mem d w
  rw [abs_arg_div_lifts hd hκ hκ' hl hl' (by linarith) (by linarith)]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma phase_gap_of_weak {u : ℝ} {d z w : ℂ} (hd : d ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : u ≤ |Complex.arg (z / w)|) (h2 : |Complex.arg (z / w)| ≤ π - u) :
    u ≤ |phase d z - phase d w| ∧ |phase d z - phase d w| ≤ π - u := by
  rcases abs_arg_div_phase hd hz hw with h | h <;> rw [h] at h1 h2 <;> constructor <;> linarith

private lemma phase_gap_of_far' {u : ℝ} {d z w : ℂ} (hd : d ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : projectiveFar u z w) :
    u < |phase d z - phase d w| ∧ |phase d z - phase d w| < π - u := by
  obtain ⟨h1, h2⟩ := h
  rcases abs_arg_div_phase hd hz hw with h | h <;> rw [h] at h1 h2 <;> constructor <;> linarith

private lemma phase_self {d : ℂ} (hd : d ≠ 0) : phase d d = 0 := by
  unfold phase
  rw [div_self hd, Complex.arg_one, if_pos le_rfl]

/-- The phase of a line with lift in `(0, π)` is that lift. -/
private lemma phase_eq_of_lift {d : ℂ} {κ θ : ℝ} (hd : d ≠ 0) (hκ : κ ≠ 0) (h1 : 0 < θ)
    (h2 : θ < π) : phase d (d * (κ * Complex.exp ((θ : ℂ) * Complex.I))) = θ := by
  have e : d * (κ * Complex.exp ((θ : ℂ) * Complex.I)) / d =
      κ * Complex.exp ((θ : ℂ) * Complex.I) := by field_simp
  unfold phase
  rw [e, arg_lift hκ h1 h2]
  split_ifs with h3 h4 h4 <;> first | rfl | (exfalso; linarith) | ring

/-- Two lifts of one vector: the angle difference has zero sine. -/
private lemma lift_eq_trig {D : ℂ} {κ κ' θ θ' : ℝ} (hD : D ≠ 0)
    (h : D * (κ * Complex.exp ((θ : ℂ) * Complex.I)) =
      D * (κ' * Complex.exp ((θ' : ℂ) * Complex.I))) :
    κ' * Real.sin (θ' - θ) = 0 ∧ κ' * Real.cos (θ' - θ) = κ := by
  have h' := mul_left_cancel₀ hD h
  have e : (κ : ℂ) = κ' * Complex.exp (((θ' - θ : ℝ) : ℂ) * Complex.I) := by
    have hexp := Complex.exp_ne_zero ((θ : ℂ) * Complex.I)
    rw [show ((θ' - θ : ℝ) : ℂ) * Complex.I = (θ' : ℂ) * Complex.I - (θ : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_sub, mul_div_assoc', eq_div_iff hexp]
    exact h'
  constructor
  · have h2 := congrArg Complex.im e
    rw [Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
    linarith
  · have h2 := congrArg Complex.re e
    rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
    linarith

private lemma sin_zero_cases {δ : ℝ} (h : Real.sin δ = 0) (h1 : -π < δ) (h2 : δ < 2 * π) :
    δ = 0 ∨ δ = π := by
  rcases lt_or_ge δ π with h3 | h3
  · left; exact (Real.sin_eq_zero_iff_of_lt_of_lt h1 h3).mp h
  · right
    have h4 : Real.sin (δ - π) = 0 := by rw [Real.sin_sub_pi, h, neg_zero]
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)).mp h4
    linarith

/-- **Chord direction from an apex.** Rays `o → i`, `o → j` with bearings `φi < φj < φi + π`
and angles below `π - u` at `i` and `j`: the chord `i → j` has bearing in
`(φi + u, φj + π - u)`. -/
private lemma chord_dir {u : ℝ} {D o i j : ℂ} {ρi ρj φi φj : ℝ} (hD : D ≠ 0) (hρi : 0 < ρi)
    (hρj : 0 < ρj) (hi : i - o = D * (ρi * Complex.exp ((φi : ℂ) * Complex.I)))
    (hj : j - o = D * (ρj * Complex.exp ((φj : ℂ) * Complex.I))) (h1 : φi < φj)
    (h2 : φj < φi + π) (hai : EuclideanGeometry.angle o i j < π - u)
    (haj : EuclideanGeometry.angle o j i < π - u) :
    ∃ τ θ : ℝ, 0 < τ ∧ j - i = D * (τ * Complex.exp ((θ : ℂ) * Complex.I)) ∧
      φi + u < θ ∧ θ < φj + π - u := by
  have hpi := Real.pi_pos
  set w : ℂ := (ρj : ℂ) * Complex.exp (((φj - φi : ℝ) : ℂ) * Complex.I) - ρi with hw
  have hwim : 0 < w.im := by
    rw [hw, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
    exact mul_pos hρj (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hwim; exact lt_irrefl _ hwim
  obtain ⟨ha1, ha2⟩ := arg_mem_of_im_pos hwim
  have hτ : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hji : j - i = D * ((‖w‖ : ℂ) *
      Complex.exp (((φi + Complex.arg w : ℝ) : ℂ) * Complex.I)) := by
    have e1 : j - i = (j - o) - (i - o) := by ring
    have e2 : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w :=
      Complex.norm_mul_exp_arg_mul_I w
    have e3 : ((φi + Complex.arg w : ℝ) : ℂ) * Complex.I =
        (φi : ℂ) * Complex.I + (Complex.arg w : ℂ) * Complex.I := by push_cast; ring
    have e4 : ((φj - φi : ℝ) : ℂ) * Complex.I = (φj : ℂ) * Complex.I - (φi : ℂ) * Complex.I := by
      push_cast; ring
    have hexp := Complex.exp_ne_zero ((φi : ℂ) * Complex.I)
    rw [e1, hi, hj, e3, Complex.exp_add]
    calc D * (ρj * Complex.exp (φj * Complex.I)) - D * (ρi * Complex.exp (φi * Complex.I))
        = D * (Complex.exp (φi * Complex.I) * w) := by
          rw [hw, e4, Complex.exp_sub]; field_simp
      _ = D * (Complex.exp (φi * Complex.I) *
            (‖w‖ * Complex.exp ((Complex.arg w : ℂ) * Complex.I))) := by rw [e2]
      _ = D * (‖w‖ * (Complex.exp (φi * Complex.I) *
            Complex.exp ((Complex.arg w : ℂ) * Complex.I))) := by ring
  have hoi : o - i = D * (((-ρi : ℝ) : ℂ) * Complex.exp ((φi : ℂ) * Complex.I)) := by
    rw [← neg_sub, hi]; push_cast; ring
  have hoj : o - j = D * (((-ρj : ℝ) : ℂ) * Complex.exp ((φj : ℂ) * Complex.I)) := by
    rw [← neg_sub, hj]; push_cast; ring
  have hij : i - j = D * (((-‖w‖ : ℝ) : ℂ) *
      Complex.exp (((φi + Complex.arg w : ℝ) : ℂ) * Complex.I)) := by
    rw [← neg_sub, hji]; push_cast; ring
  have hio : o ≠ i := fun h => lift_ne_zero hD (neg_ne_zero.mpr hρi.ne') hoi (by rw [h, sub_self])
  have hjo : o ≠ j := fun h => lift_ne_zero hD (neg_ne_zero.mpr hρj.ne') hoj (by rw [h, sub_self])
  have hij' : j ≠ i := fun h => lift_ne_zero hD hτ.ne' hji (by rw [h, sub_self])
  refine ⟨‖w‖, φi + Complex.arg w, hτ, hji, ?_, ?_⟩
  · rw [angle_eq_abs_arg_div hio hij', abs_arg_div_lifts hD (neg_ne_zero.mpr hρi.ne') hτ.ne' hoi
      hji (by linarith) (by linarith),
      if_neg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)),
      show φi - (φi + Complex.arg w) = -Complex.arg w by ring, abs_neg, abs_of_pos ha1] at hai
    linarith
  · rw [angle_eq_abs_arg_div hjo hij'.symm, abs_arg_div_lifts hD (neg_ne_zero.mpr hρj.ne')
      (neg_ne_zero.mpr hτ.ne') hoj hij (by linarith) (by linarith),
      if_pos (div_pos_of_neg_of_neg (by linarith) (by linarith))] at haj
    have := neg_abs_le (φj - (φi + Complex.arg w))
    linarith

/-! ### Slot counts of narrow and of spread pencils -/

/-- **Three lines.** For `n ≥ 4`, three pencil lines pairwise at projective distance at least
`π / n` (closed bound) leave at most `n - 4` slots. -/
private lemma pencilSlotCount_le_sub_four_of_weak {n : ℕ} (hn : 4 ≤ n) {D' : Finset ℂ}
    {d₁ d₂ d₃ : ℂ} (h₁ : d₁ ∈ D') (h₂ : d₂ ∈ D') (h₃ : d₃ ∈ D') (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hd₃ : d₃ ≠ 0)
    (h₂₁ : π / n ≤ |Complex.arg (d₂ / d₁)| ∧ |Complex.arg (d₂ / d₁)| ≤ π - π / n)
    (h₃₁ : π / n ≤ |Complex.arg (d₃ / d₁)| ∧ |Complex.arg (d₃ / d₁)| ≤ π - π / n)
    (h₃₂ : π / n ≤ |Complex.arg (d₃ / d₂)| ∧ |Complex.arg (d₃ / d₂)| ≤ π - π / n) :
    pencilSlotCount n D' ≤ n - 4 := by
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu : (n : ℝ) * (π / n) = π := by field_simp
  apply pencilSlotCount_le_of
  intro F hF
  by_contra hlt
  have hcard : n - 3 ≤ F.card := by omega
  obtain ⟨s, hs⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
  have hF0 : ∀ f ∈ F, f ≠ 0 := hF.1
  set φ : ℂ → ℝ := fun z => phase d₁ z with hφ
  have hfar_d : ∀ f ∈ F, ∀ e ∈ D', π / n < |φ f - φ e| ∧ |φ f - φ e| < π - π / n :=
    fun f hf e he => phase_gap_of_far' hd₁ (hF0 f hf) (far_right_ne_zero hu (hF.2.2 f hf e he))
      (hF.2.2 f hf e he)
  have h0 : φ d₁ = 0 := phase_self hd₁
  have hw₂ := phase_gap_of_weak hd₁ hd₂ hd₁ h₂₁.1 h₂₁.2
  have hw₃ := phase_gap_of_weak hd₁ hd₃ hd₁ h₃₁.1 h₃₁.2
  have hw₃₂ := phase_gap_of_weak hd₁ hd₃ hd₂ h₃₂.1 h₃₂.2
  simp only [← hφ, h0, sub_zero] at hw₂ hw₃
  have pm : ∀ z, 0 ≤ φ z ∧ φ z ≤ π := fun z => phase_mem d₁ z
  rw [abs_of_nonneg (pm d₂).1] at hw₂
  rw [abs_of_nonneg (pm d₃).1] at hw₃
  -- slots lie in `(u, π - u)`
  have hslot : ∀ f ∈ F, π / n < φ f ∧ φ f < π - π / n := by
    intro f hf
    have h := hfar_d f hf d₁ h₁
    rw [h0, sub_zero, abs_of_nonneg (pm f).1] at h
    exact h
  have hd₂F : d₂ ∉ F := fun h => by
    have := (hfar_d d₂ h d₂ h₂).1; rw [sub_self, abs_zero] at this; linarith
  have hd₃F : d₃ ∉ F := fun h => by
    have := (hfar_d d₃ h d₃ h₃).1; rw [sub_self, abs_zero] at this; linarith
  have hd₂₃ : d₂ ≠ d₃ := fun h => by
    rw [h, sub_self, abs_zero] at hw₃₂; linarith [hw₃₂.1]
  set P : Finset ℂ := insert d₂ (insert d₃ (F.erase s)) with hP
  have hPcard : n - 2 ≤ P.card := by
    have h1 : d₃ ∉ F.erase s := fun h => hd₃F (Finset.mem_of_mem_erase h)
    have h2 : d₂ ∉ insert d₃ (F.erase s) := by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact hd₂₃ h
      · exact hd₂F (Finset.mem_of_mem_erase h)
    rw [hP, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
      Finset.card_erase_of_mem hs]
    omega
  -- every point of `P` is at least `u` above `0`, at most `π - u`, and more than `u` from `s`
  have hPmem : ∀ z ∈ P, π / n ≤ φ z ∧ φ z ≤ π - π / n ∧ π / n < |φ z - φ s| := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · refine ⟨hw₂.1, hw₂.2, ?_⟩
      have := (hfar_d s hs z h₂).1; rwa [abs_sub_comm] at this
    rcases Finset.mem_insert.mp hz with rfl | hz
    · refine ⟨hw₃.1, hw₃.2, ?_⟩
      have := (hfar_d s hs z h₃).1; rwa [abs_sub_comm] at this
    obtain ⟨hzs, hzF⟩ := Finset.mem_erase.mp hz
    obtain ⟨a1, a2⟩ := hslot z hzF
    refine ⟨a1.le, a2.le, ?_⟩
    have := phase_gap_of_far' hd₁ (hF0 z hzF) (hF0 s hs) (hF.2.1 z hzF s hs hzs)
    exact this.1
  have hPsep : ∀ z ∈ P, ∀ w ∈ P, z ≠ w → π / n ≤ |φ z - φ w| := by
    intro z hz w hw hzw
    have key : ∀ z ∈ P, z = d₂ ∨ z = d₃ ∨ z ∈ F := by
      intro z hz
      rcases Finset.mem_insert.mp hz with h | hz
      · exact Or.inl h
      rcases Finset.mem_insert.mp hz with h | hz
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_of_mem_erase hz))
    rcases key z hz with rfl | rfl | hzF <;> rcases key w hw with rfl | rfl | hwF
    · exact absurd rfl hzw
    · rw [abs_sub_comm]; exact hw₃₂.1
    · rw [abs_sub_comm]; exact (hfar_d w hwF z h₂).1.le
    · exact hw₃₂.1
    · exact absurd rfl hzw
    · rw [abs_sub_comm]; exact (hfar_d w hwF z h₃).1.le
    · exact (hfar_d z hzF w h₂).1.le
    · exact (hfar_d z hzF w h₃).1.le
    · exact (phase_gap_of_far' hd₁ (hF0 z hzF) (hF0 w hwF) (hF.2.1 z hzF w hwF hzw)).1.le
  have hP1 := card_le_ceil (P.filter fun z => φ z < φ s) φ hu
    (A := π / n) (B := φ s - π / n)
    (fun z hz => by
      obtain ⟨hzP, hzs⟩ := Finset.mem_filter.mp hz
      obtain ⟨a1, -, a3⟩ := hPmem z hzP
      rw [abs_of_neg (by linarith)] at a3
      exact ⟨a1, by linarith⟩)
    (fun z hz w hw hzw => hPsep z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1 hzw)
  have hP2 := card_le_ceil (P.filter fun z => ¬ φ z < φ s) (fun z => -φ z) hu
    (A := -(π - π / n)) (B := -(φ s + π / n))
    (fun z hz => by
      obtain ⟨hzP, hzs⟩ := Finset.mem_filter.mp hz
      obtain ⟨-, a2, a3⟩ := hPmem z hzP
      rw [abs_of_nonneg (by linarith)] at a3
      exact ⟨by linarith, by linarith⟩)
    (fun z hz w hw hzw => by
      have := hPsep z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1 hzw
      rwa [show -φ z - -φ w = -(φ z - φ w) by ring, abs_neg])
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun z => φ z < φ s)
  obtain ⟨s1, s2⟩ := hslot s hs
  have c1 := ceil_lt_add_one' (x := (φ s - π / n - π / n) / (π / n))
    (by rw [lt_div_iff₀ hu]; linarith)
  have c2 := ceil_lt_add_one' (x := (-(φ s + π / n) - -(π - π / n)) / (π / n))
    (by rw [lt_div_iff₀ hu]; linarith)
  have e1 : (φ s - π / n - π / n) / (π / n) * (π / n) = φ s - π / n - π / n :=
    div_mul_cancel₀ _ hu.ne'
  have e2 : (-(φ s + π / n) - -(π - π / n)) / (π / n) * (π / n) =
      -(φ s + π / n) - -(π - π / n) := div_mul_cancel₀ _ hu.ne'
  have hsum : (n : ℝ) - 2 ≤ ⌈(φ s - π / n - π / n) / (π / n)⌉₊ +
      ⌈(-(φ s + π / n) - -(π - π / n)) / (π / n)⌉₊ := by
    have h : n - 2 ≤ ⌈(φ s - π / n - π / n) / (π / n)⌉₊ +
        ⌈(-(φ s + π / n) - -(π - π / n)) / (π / n)⌉₊ := by omega
    have h' : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← h']; exact_mod_cast h
  nlinarith

/-- **Narrow pencil.** If every line of `D'` has a lift in `[0, w]` relative to `d₀`, with
`w < π / n`, then `D'` has at least `n - 2` slots: `n - 2` directions spaced by
`(π - w) / (n - 1) > π / n` above `w`. -/
private lemma le_pencilSlotCount_of_narrow {n : ℕ} (hn : 3 ≤ n) {D' : Finset ℂ} {d₀ : ℂ}
    (hd₀ : d₀ ≠ 0) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < π / n)
    (hD : ∀ e ∈ D', ∃ κ θ : ℝ, κ ≠ 0 ∧ 0 ≤ θ ∧ θ ≤ w ∧
      e = d₀ * (κ * Complex.exp ((θ : ℂ) * Complex.I))) :
    n - 2 ≤ pencilSlotCount n D' := by
  have hpi := Real.pi_pos
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hu : (0 : ℝ) < π / n := by positivity
  have hnu : (n : ℝ) * (π / n) = π := by field_simp
  set u := π / n with hu_def
  set g := (π - w) / ((n : ℝ) - 1) with hg_def
  have hgn : g * ((n : ℝ) - 1) = π - w := div_mul_cancel₀ _ hn1.ne'
  have hug : u < g := by
    rw [hg_def, lt_div_iff₀ hn1]; nlinarith
  have hg3 : ((n : ℝ) - 3) * g < π - u := by
    have h1 : ((n : ℝ) - 3) * g * ((n : ℝ) - 1) < (π - u) * ((n : ℝ) - 1) := by
      rw [mul_assoc, hgn]; nlinarith
    exact lt_of_mul_lt_mul_right h1 hn1.le
  have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  set s : ℕ → ℂ := fun j => d₀ * (((1 : ℝ) : ℂ) * Complex.exp (((w + j * g : ℝ) : ℂ) * Complex.I))
    with hs
  have hpair : ∀ i j : ℕ, i ≤ n - 2 → j ≤ n - 2 → 1 ≤ i → 1 ≤ j → i ≠ j →
      projectiveFar u (s i) (s j) := by
    intro i j hi hj hi1 hj1 hij
    have hi' : (i : ℝ) ≤ (n : ℝ) - 2 := by rw [← hc]; exact_mod_cast hi
    have hj' : (j : ℝ) ≤ (n : ℝ) - 2 := by rw [← hc]; exact_mod_cast hj
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hm1 : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      have h : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
      exact_mod_cast h
    have hm2 : |(i : ℝ) - (j : ℝ)| ≤ (n : ℝ) - 3 := by
      rw [abs_le]; constructor <;> linarith
    have e : w + i * g - (w + j * g) = ((i : ℝ) - j) * g := by ring
    have habs : |w + i * g - (w + j * g)| = |(i : ℝ) - j| * g := by
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < g)]
    have h1 : g ≤ |(i : ℝ) - j| * g := by nlinarith
    have h2 : |(i : ℝ) - j| * g ≤ ((n : ℝ) - 3) * g := by nlinarith
    rw [far_iff_lifts hd₀ one_ne_zero one_ne_zero rfl rfl (by
      have := neg_abs_le (w + i * g - (w + j * g)); linarith) (by
      have := le_abs_self (w + i * g - (w + j * g)); linarith), habs]
    constructor <;> linarith
  have hcross : ∀ j : ℕ, j ≤ n - 2 → 1 ≤ j → ∀ e ∈ D', projectiveFar u (s j) e := by
    intro j hj hj1 e he
    obtain ⟨κ, θ, hκ, hθ0, hθw, rfl⟩ := hD e he
    have hj' : (j : ℝ) ≤ (n : ℝ) - 2 := by rw [← hc]; exact_mod_cast hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h1 : g ≤ j * g := by nlinarith
    have h2 : (j : ℝ) * g ≤ ((n : ℝ) - 2) * g := by nlinarith
    have h3 : ((n : ℝ) - 2) * g = π - w - g := by linarith
    rw [far_iff_lifts hd₀ one_ne_zero hκ rfl rfl (by linarith) (by linarith),
      abs_of_pos (by linarith)]
    constructor <;> linarith
  have hinj : Set.InjOn s (Finset.Ico 1 (n - 1) : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    have hi' := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
    have h := (hpair i j (by omega) (by omega) hi'.1 hj'.1 hne).1
    have hs0 : s j ≠ 0 := mul_ne_zero hd₀ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    rw [hij, div_self hs0, Complex.arg_one, abs_zero] at h
    linarith
  have hslots : pencilSlots u D' ((Finset.Ico 1 (n - 1)).image s) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      exact mul_ne_zero hd₀ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    · intro t ht t' ht' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht'
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      exact hpair i j (by omega) (by omega) hi'.1 hj'.1 (fun h => hne (by rw [h]))
    · intro t ht e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hj' := Finset.mem_Ico.mp hj
      exact hcross j (by omega) hj'.1 e he
  have hcard : ((Finset.Ico 1 (n - 1)).image s).card = n - 2 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]; omega
  have hle := card_le_pencilSlotCount hn hslots
  omega

/-! ### Sign words on a cover by bins -/

/-- **Inherited-weight cap from a bin cover.** Let `Q` be valid, `n ≥ 4`, and measure phases
from a base direction `d`. If every chord of `C ⊆ Q` has phase in `(0, π)`, and every chord of
`C` and every slot direction at a site of `C` has phase in one of the closed windows
`[ℓ j, ℓ j + π / n]`, `1 ≤ j ≤ m`, then `∑ v ∈ C, 2 ^ a_v(Q) ≤ 2 ^ m`. -/
theorem inherited_cap_of_bins {n m : ℕ} (hn : 4 ≤ n) {Q C : Finset ℂ} {d : ℂ} (hd : d ≠ 0)
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q) (ℓ : ℕ → ℝ)
    (hchord : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 0 < phase d (y - x) ∧ phase d (y - x) < π ∧
      ∃ j ∈ Finset.Icc 1 m, ℓ j ≤ phase d (y - x) ∧ phase d (y - x) ≤ ℓ j + π / n)
    (hslot : ∀ v ∈ C, ∀ f : ℂ, f ≠ 0 → (∀ e ∈ pencil Q v, projectiveFar (π / n) f e) →
      ∃ j ∈ Finset.Icc 1 m, ℓ j ≤ phase d f ∧ phase d f ≤ ℓ j + π / n) :
    ∑ v ∈ C, 2 ^ siteSlotCount n Q v ≤ 2 ^ m := by
  classical
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  set P : ℝ → ℕ → Prop := fun θ j => j ∈ Finset.Icc 1 m ∧ ℓ j ≤ θ ∧ θ ≤ ℓ j + π / n with hP
  set R : ℝ → ℕ := fun θ => if h : ∃ j, P θ j then Nat.find h else 0 with hR
  have hRspec : ∀ θ, (∃ j, P θ j) → P θ (R θ) := by
    intro θ h
    simp only [hR, dif_pos h]
    exact Nat.find_spec h
  have hRnear : ∀ θ θ', (∃ j, P θ j) → (∃ j, P θ' j) → R θ = R θ' → |θ - θ'| ≤ π / n := by
    intro θ θ' h h' he
    obtain ⟨-, a1, a2⟩ := hRspec θ h
    obtain ⟨-, b1, b2⟩ := hRspec θ' h'
    rw [he] at a1 a2
    rw [abs_le]; constructor <;> linarith
  choose F hF using fun y : ℂ => exists_pencilSlots_card_eq hn3 (pencil Q y)
  have hfar : ∀ {z w : ℂ}, projectiveFar (π / n) z w → π / n < |phase d z - phase d w| :=
    fun h => (phase_gap_of_far' hd (far_left_ne_zero hu h) (far_right_ne_zero hu h) h).1
  have hslotP : ∀ y ∈ C, ∀ f ∈ F y, ∃ j, P (phase d f) j := by
    intro y hy f hf
    obtain ⟨j, hj, h1, h2⟩ := hslot y hy f ((hF y).1.1 f hf) ((hF y).1.2.2 f hf)
    exact ⟨j, hj, h1, h2⟩
  have hchordP : ∀ y ∈ C, ∀ x ∈ C, x ≠ y → ∃ j, P (phase d (x - y)) j := by
    intro y hy x hx hxy
    obtain ⟨-, -, j, hj, h1, h2⟩ := hchord y hy x hx hxy.symm
    exact ⟨j, hj, h1, h2⟩
  have hk := kraft (C := C) (m := m) (F := F) (r := fun z => R (phase d z))
    (sg := fun z => 0 ≤ Complex.arg (z / d))
    (fun y hy f hf => (hRspec _ (hslotP y hy f hf)).1)
    (fun y hy x hx hxy => (hRspec _ (hchordP y hy x hx hxy)).1)
    (fun y hy f hf g hg hr => by
      by_contra hne
      have h1 := hfar ((hF y).1.2.1 f hf g hg hne)
      have h2 := hRnear _ _ (hslotP y hy f hf) (hslotP y hy g hg) hr
      linarith)
    (fun y hy f hf x hx hxy hr => by
      have h1 := hfar ((hF y).1.2.2 f hf (x - y) (mem_pencil.mpr ⟨x, hCQ hx, hxy, rfl⟩))
      have h2 := hRnear _ _ (hslotP y hy f hf) (hchordP y hy x hx hxy) hr
      linarith)
    (fun y hy x hx x' hx' hxy hx'y hr hs => by
      by_contra hns
      have hxx' : x ≠ x' := fun h => hns (h ▸ hs)
      have hc := hchord y hy x hx hxy.symm
      have hc' := hchord y hy x' hx' hx'y.symm
      have hnear := hRnear _ _ (hchordP y hy x hx hxy) (hchordP y hy x' hx' hx'y) hr
      obtain ⟨κ, hκ, hl, hsg⟩ := phase_lift hd (sub_ne_zero.mpr hxy)
      obtain ⟨κ', hκ', hl', hsg'⟩ := phase_lift hd (sub_ne_zero.mpr hx'y)
      have hκpos : 0 < κ := hsg.mpr hs
      have hκ'neg : κ' < 0 := lt_of_le_of_ne (not_lt.mp fun h => hns (hsg'.mp h)) hκ'
      have hang := hB x (hCQ hx) y (hCQ hy) x' (hCQ hx') hxy hx'y hxx'
      rw [angle_eq_abs_arg_div hxy hx'y,
        abs_arg_div_lifts hd hκ hκ' hl hl' (by linarith) (by linarith),
        if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inl ⟨hκpos.le, hκ'neg.le⟩)))] at hang
      linarith)
    (fun y hy x hx hxy => by
      have hc := hchord y hy x hx hxy.symm
      have hneg := phase_neg_of_pos hd (sub_ne_zero.mpr hxy) (by linarith) (by linarith)
      rw [neg_sub] at hneg
      refine ⟨by simp only [hneg.1], fun h h' => (hneg.2.mp h') h,
        fun h => by_contra fun h' => h (hneg.2.mpr h')⟩)
  have hle : ∀ v ∈ C, 2 ^ siteSlotCount n Q v ≤ 2 ^ (F v).card := fun v _ =>
    Nat.pow_le_pow_right (by norm_num) (by
      rw [(hF v).2]
      unfold siteSlotCount
      split_ifs
      · exact le_refl _
      · exact Nat.zero_le _)
  exact (Finset.sum_le_sum hle).trans hk

/-! ### Lines seen from two apexes -/

/-- A vector with line lifts `θ ∈ (a + u, b + π - u)` and `θ' ∈ (c + u, d + π - u)`, where
`0 < a`, `b < u`, `b < c` and `d < π`: `θ` is its phase and lies in `(a + u, d - u)` or in
`(c + u, b + π - u)`. -/
private lemma two_chart {D z : ℂ} {u κ κ' θ θ' a b c d : ℝ} (hD : D ≠ 0) (hu : 0 < u)
    (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h1 : z = D * (κ * Complex.exp ((θ : ℂ) * Complex.I)))
    (h2 : z = D * (κ' * Complex.exp ((θ' : ℂ) * Complex.I)))
    (hθ1 : a + u < θ) (hθ2 : θ < b + π - u) (hθ'1 : c + u < θ') (hθ'2 : θ' < d + π - u)
    (ha : 0 < a) (hbu : b < u) (hbc : b < c) (hd : d < π) :
    phase D z = θ ∧ ((a + u < θ ∧ θ < d - u) ∨ (c + u < θ ∧ θ < b + π - u)) := by
  have hpi := Real.pi_pos
  refine ⟨by rw [h1]; exact phase_eq_of_lift hD hκ (by linarith) (by linarith), ?_⟩
  obtain ⟨hs, -⟩ := lift_eq_trig hD (h1.symm.trans h2)
  have hs' : Real.sin (θ' - θ) = 0 := (mul_eq_zero.mp hs).resolve_left hκ'
  rcases sin_zero_cases hs' (by linarith) (by linarith) with h | h
  · right; constructor <;> linarith
  · left; constructor <;> linarith

/-- Two lifts of one vector with positive radii differ by a multiple of `2π`. -/
private lemma lift_pos_false {D : ℂ} {τ τ' θ θ' : ℝ} (hD : D ≠ 0) (hτ : 0 < τ) (hτ' : 0 < τ')
    (h : D * (τ * Complex.exp ((θ : ℂ) * Complex.I)) =
      D * (τ' * Complex.exp ((θ' : ℂ) * Complex.I)))
    (h1 : 0 < θ' - θ) (h2 : θ' - θ < 2 * π) : False := by
  obtain ⟨hs, hc⟩ := lift_eq_trig hD h
  have hs' : Real.sin (θ' - θ) = 0 := (mul_eq_zero.mp hs).resolve_left hτ'.ne'
  rcases sin_zero_cases hs' (by linarith [Real.pi_pos]) h2 with h3 | h3
  · linarith
  · rw [h3, Real.cos_pi] at hc; linarith

/-- The line of a chord seen from an apex `o` whose rays to the two ends have bearings in
`[A, B]`, `B < A + π`: a line lift in `(A + u, B + π - u)`. -/
private lemma chord_line {u : ℝ} {D o i j : ℂ} {ρi ρj φi φj A B : ℝ} (hD : D ≠ 0) (hu : 0 < u)
    (hρi : 0 < ρi) (hρj : 0 < ρj) (hi : i - o = D * (ρi * Complex.exp ((φi : ℂ) * Complex.I)))
    (hj : j - o = D * (ρj * Complex.exp ((φj : ℂ) * Complex.I))) (hij : i ≠ j)
    (hAi : A ≤ φi) (hAj : A ≤ φj) (hBi : φi ≤ B) (hBj : φj ≤ B) (hAB : B < A + π)
    (h1 : EuclideanGeometry.angle o i j < π - u) (h2 : EuclideanGeometry.angle o j i < π - u) :
    ∃ κ θ : ℝ, κ ≠ 0 ∧ j - i = D * (κ * Complex.exp ((θ : ℂ) * Complex.I)) ∧
      A + u < θ ∧ θ < B + π - u := by
  rcases lt_trichotomy φi φj with h | h | h
  · obtain ⟨τ, θ, hτ, he, h3, h4⟩ := chord_dir hD hρi hρj hi hj h (by linarith) h1 h2
    exact ⟨τ, θ, hτ.ne', he, by linarith, by linarith⟩
  · rw [h] at hi
    exact (lift_tie_false hD hu hρi hρj hi hj hij h1 h2).elim
  · obtain ⟨τ, θ, hτ, he, h3, h4⟩ := chord_dir hD hρj hρi hj hi h (by linarith) h2 h1
    refine ⟨-τ, θ, neg_ne_zero.mpr hτ.ne', ?_, by linarith, by linarith⟩
    rw [← neg_sub, he]; push_cast; ring

/-! ### The tight side -/

/-- **Tight side.** Let `p` be sharp in a valid `Q`, `y ∈ Q`, and `E ⊆ Q \ {p, y}` such that
every line `yx`, `x ∈ E`, has a lift in `[0, π / n)` relative to `y - p`. Then `p` and `y` are
both sharp on `{p, y} ∪ E`, and the two-sharp cap gives `∑ x ∈ E, 2 ^ a_x(Q) ≤ 2 ^ (n - 3)`. -/
private lemma polar_side_tight {n : ℕ} (hn : 4 ≤ n) {Q E : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hpy : p ≠ y) (hEQ : E ⊆ Q) (hpE : p ∉ E) (hyE : y ∉ E)
    (hnarrow : ∀ x ∈ E, ∃ κ θ : ℝ, κ ≠ 0 ∧ 0 ≤ θ ∧ θ < π / n ∧
      x - y = (y - p) * (κ * Complex.exp ((θ : ℂ) * Complex.I))) :
    ∑ x ∈ E, 2 ^ siteSlotCount n Q x ≤ 2 ^ (n - 3) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hu : (0 : ℝ) < π / n := (two_u_lt_pi hn).1
  set K := insert p (insert y E) with hK
  have hKQ : K ⊆ Q := Finset.insert_subset hp.1 (Finset.insert_subset hy hEQ)
  have hK2 : 2 ≤ K.card := Finset.one_lt_card.mpr
    ⟨p, Finset.mem_insert_self _ _, y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hpy⟩
  have hBK := PlanarWindow.strictAngleBound_mono hB hKQ
  have hD : y - p ≠ 0 := sub_ne_zero.mpr hpy.symm
  choose! κ θ hdata using hnarrow
  obtain ⟨w, hw0, hwu, hwmax⟩ : ∃ w : ℝ, 0 ≤ w ∧ w < π / n ∧ ∀ x ∈ E, θ x ≤ w := by
    rcases E.eq_empty_or_nonempty with hE | hE
    · exact ⟨0, le_rfl, hu, by simp [hE]⟩
    · obtain ⟨x₁, hx₁, hmax⟩ := E.exists_max_image θ hE
      exact ⟨θ x₁, (hdata x₁ hx₁).2.1, (hdata x₁ hx₁).2.2.1, hmax⟩
  have hpK : isSharp n K p := by
    refine ⟨Finset.mem_insert_self _ _, le_antisymm (siteSlotCount_le_sub_two hn3 K p) ?_⟩
    rw [← hp.2]; exact siteSlotCount_le_of_subset hn3 hKQ hK2 p
  have hyK : isSharp n K y := by
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      le_antisymm (siteSlotCount_le_sub_two hn3 K y) ?_⟩
    unfold siteSlotCount
    rw [if_pos hK2]
    apply le_pencilSlotCount_of_narrow hn3 hD hw0 hwu
    intro e he
    obtain ⟨v, hv, hvy, rfl⟩ := mem_pencil.mp he
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨-1, 0, by norm_num, le_rfl, hw0, ?_⟩
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact absurd rfl hvy
    · obtain ⟨hκ, hθ0, -, he'⟩ := hdata v hv
      exact ⟨κ v, θ v, hκ, hθ0, hwmax v hv, he'⟩
  have hcap := two_sharp_cap hn K hBK hpK hyK hpy
  rw [siteWeight_eq_of_two_sharp hn3 hpy hpK hyK] at hcap
  have hrest : (K.erase p).erase y = E := by
    ext z
    simp only [hK, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hzy, hzp, h | h | h⟩
      · exact absurd h hzp
      · exact absurd h hzy
      · exact h
    · intro hz
      exact ⟨fun h => hyE (h ▸ hz), fun h => hpE (h ▸ hz), Or.inr (Or.inr hz)⟩
  rw [hrest] at hcap
  calc ∑ x ∈ E, 2 ^ siteSlotCount n Q x ≤ ∑ x ∈ E, 2 ^ siteSlotCount n K x :=
        Finset.sum_le_sum fun x _ =>
          Nat.pow_le_pow_right (by norm_num) (siteSlotCount_le_of_subset hn3 hKQ hK2 x)
    _ ≤ 2 ^ (n - 3) := by omega

/-! ### The far side -/

set_option maxHeartbeats 2000000 in
/-- **Far side.** Measure bearings from `y - p` (`u = π / n`). Let `x₀ ∈ Q` give the line `yx₀`
with lift `L ∈ (0, u)`, and let every `t ∈ T` have bearing `α t ∈ (0, L)` from `p` and bearing
`lam t ∈ (L + u, α t + π - u)` from `y`, with the bearings from `y` within `u` of each other.
If `a_y(Q) ≥ n - 3`, then `∑ t ∈ T, 2 ^ a_t(Q) ≤ 2 ^ (n - 3)`.

The slots at `y` split into `k₁ ≤ ⌈X⌉₊` slots in `(L + u, c - u)` and `k₂ ≤ ⌈Y⌉₊` slots in
`(d + u, π - u)` (`c`, `d` the extreme bearings from `y`). Every chord and slot of `T` has
phase in `(a + u, d - u) ∪ (c + u, b + π - u)` (`a`, `b` the extreme bearings from `p`), which
`n - 3 - ⌈Y⌉₊` and `n - 3 - ⌈X⌉₊` bins of width `u` cover; in the case `d ≥ π - u` the order
reversal between the two charts bounds the first window. -/
private lemma polar_side_far {n : ℕ} (hn : 4 ≤ n) {Q T : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y x₀ : ℂ}
    (hp : p ∈ Q) (hy : y ∈ Q) (hx₀ : x₀ ∈ Q) (hTQ : T ⊆ Q) (hpT : p ∉ T) (hyT : y ∉ T)
    (hpy : p ≠ y) (hx₀y : x₀ ≠ y) (hh : n - 3 ≤ siteSlotCount n Q y)
    {L τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hL0 : 0 < L) (hLu : L < π / n)
    (hx₀l : x₀ - y = (y - p) * (((-τ₀ : ℝ) : ℂ) * Complex.exp ((L : ℂ) * Complex.I)))
    {α ρ lam τ : ℂ → ℝ}
    (hα : ∀ t ∈ T, 0 < ρ t ∧
      t - p = (y - p) * ((ρ t : ℂ) * Complex.exp ((α t : ℂ) * Complex.I)) ∧ 0 < α t ∧ α t < L)
    (hlam : ∀ t ∈ T, 0 < τ t ∧
      t - y = (y - p) * ((τ t : ℂ) * Complex.exp ((lam t : ℂ) * Complex.I)) ∧
      L + π / n < lam t ∧ lam t < α t + π - π / n)
    (hrow : ∀ t ∈ T, ∀ t' ∈ T, |lam t - lam t'| < π / n) :
    ∑ t ∈ T, 2 ^ siteSlotCount n Q t ≤ 2 ^ (n - 3) := by
  rcases T.eq_empty_or_nonempty with hT | hTne
  · rw [hT, Finset.sum_empty]; exact Nat.zero_le _
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hpi := Real.pi_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu : (n : ℝ) * (π / n) = π := by field_simp
  set u := π / n with hu_def
  set D := y - p with hD_def
  have hD : D ≠ 0 := sub_ne_zero.mpr hpy.symm
  have hTQ' : ∀ t ∈ T, t ∈ Q ∧ t ≠ p ∧ t ≠ y := fun t ht =>
    ⟨hTQ ht, fun h => hpT (h ▸ ht), fun h => hyT (h ▸ ht)⟩
  have hlamπ : ∀ t ∈ T, lam t < π := fun t ht => by
    linarith [(hlam t ht).2.2.2, (hα t ht).2.2.2]
  -- extreme bearings
  obtain ⟨ta, hta, hamin⟩ := T.exists_min_image α hTne
  obtain ⟨tb, htb, hbmax⟩ := T.exists_max_image α hTne
  obtain ⟨tc, htc, hcmin⟩ := T.exists_min_image lam hTne
  obtain ⟨td, htd, hdmax⟩ := T.exists_max_image lam hTne
  have ha0 : 0 < α ta := (hα ta hta).2.2.1
  have hbL : α tb < L := (hα tb htb).2.2.2
  have hcL : L + u < lam tc := (hlam tc htc).2.2.1
  have hdπ : lam td < π := hlamπ td htd
  have hdc : lam td - lam tc < u := by
    have := hrow td htd tc htc; rw [abs_lt] at this; linarith
  -- slots at `y`
  obtain ⟨F, hF, hFcard⟩ := exists_pencilSlots_card_eq hn3 (pencil Q y)
  have hQ2 : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨p, hp, y, hy, hpy⟩
  have hFge : n - 3 ≤ F.card := by
    rw [hFcard]; unfold siteSlotCount at hh; rwa [if_pos hQ2] at hh
  have hpy_l : p - y = D * (((-1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, hD_def]; push_cast; ring
  have hmemP : ∀ v ∈ Q, v ≠ y → v - y ∈ pencil Q y := fun v hv hne =>
    mem_pencil.mpr ⟨v, hv, hne, rfl⟩
  have hslotφ : ∀ f ∈ F, u < phase D f ∧ phase D f < π - u ∧ L + u < phase D f ∧
      u < |phase D f - lam tc| ∧ u < |phase D f - lam td| := by
    intro f hf
    obtain ⟨κ, hκ, hl, -⟩ := phase_lift hD (hF.1 f hf)
    have pm := phase_mem D f
    have far1 := hF.2.2 f hf _ (hmemP p hp hpy)
    rw [far_iff_lifts hD hκ (by norm_num) hl hpy_l (by linarith) (by linarith), sub_zero,
      abs_of_nonneg pm.1] at far1
    have far2 := hF.2.2 f hf _ (hmemP x₀ hx₀ hx₀y)
    rw [far_iff_lifts hD hκ (neg_ne_zero.mpr hτ₀.ne') hl hx₀l (by linarith) (by linarith),
      abs_of_pos (by linarith)] at far2
    have far3 := hF.2.2 f hf _ (hmemP tc (hTQ' tc htc).1 (hTQ' tc htc).2.2)
    rw [far_iff_lifts hD hκ (hlam tc htc).1.ne' hl (hlam tc htc).2.1
      (by linarith [hlamπ tc htc]) (by linarith)] at far3
    have far4 := hF.2.2 f hf _ (hmemP td (hTQ' td htd).1 (hTQ' td htd).2.2)
    rw [far_iff_lifts hD hκ (hlam td htd).1.ne' hl (hlam td htd).2.1
      (by linarith [hlamπ td htd]) (by linarith [(hlam td htd).2.2.1])] at far4
    exact ⟨far1.1, far1.2, by linarith [far2.1], far3.1, far4.1⟩
  have hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → u ≤ |phase D f - phase D g| := fun f hf g hg hfg =>
    (phase_gap_of_far' hD (hF.1 f hf) (hF.1 g hg) (hF.2.1 f hf g hg hfg)).1.le
  have hF1 := card_le_ceil (F.filter fun f => phase D f < lam tc) (fun f => phase D f) hu
    (A := L + u) (B := lam tc - u)
    (fun f hf => by
      obtain ⟨hfF, hfc⟩ := Finset.mem_filter.mp hf
      obtain ⟨-, -, h3, h4, -⟩ := hslotφ f hfF
      rw [abs_of_neg (by linarith)] at h4
      exact ⟨h3.le, by linarith⟩)
    (fun f hf g hg hfg => hsep f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1 hfg)
  have hF2 := card_le_ceil (F.filter fun f => ¬ phase D f < lam tc) (fun f => phase D f) hu
    (A := lam td + u) (B := π - u)
    (fun f hf => by
      obtain ⟨hfF, hfc⟩ := Finset.mem_filter.mp hf
      obtain ⟨-, h2, -, h4, h5⟩ := hslotφ f hfF
      rw [abs_of_nonneg (by linarith)] at h4
      rw [abs_of_pos (by linarith)] at h5
      exact ⟨by linarith, h2⟩)
    (fun f hf g hg hfg => hsep f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1 hfg)
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun f => phase D f < lam tc)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (lam tc - u - (L + u)) / u := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (π - u - (lam td + u)) / u := ⟨_, rfl⟩
  rw [← hX] at hF1
  rw [← hY] at hF2
  have hXY : n - 3 ≤ ⌈X⌉₊ + ⌈Y⌉₊ := by omega
  have hXu : X * u = lam tc - u - (L + u) := by rw [hX]; exact div_mul_cancel₀ _ hu.ne'
  have hYu : Y * u = π - u - (lam td + u) := by rw [hY]; exact div_mul_cancel₀ _ hu.ne'
  have hX1 : -1 < X := by rw [hX, lt_div_iff₀ hu]; linarith
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = n - 3 - ⌈Y⌉₊ := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N : ℕ, N = n - 3 - ⌈X⌉₊ := ⟨_, rfl⟩
  have hm : N₁ + N₂ ≤ n - 3 := by omega
  have hn3R : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hN₂R : (n : ℝ) - 3 ≤ N₂ + ⌈X⌉₊ := by
    rw [← hn3R]; exact_mod_cast (show n - 3 ≤ N₂ + ⌈X⌉₊ by omega)
  have hN₁R : (n : ℝ) - 3 ≤ N₁ + ⌈Y⌉₊ := by
    rw [← hn3R]; exact_mod_cast (show n - 3 ≤ N₁ + ⌈Y⌉₊ by omega)
  -- second window
  have hwin2 : α tb + π - u ≤ lam tc + u + N₂ * u := by
    have c1 := ceil_lt_add_one' hX1
    have m1 := mul_le_mul_of_nonneg_right hN₂R hu.le
    have m2 := mul_lt_mul_of_pos_right c1 hu
    nlinarith
  -- first window
  have hwin1 : lam td - u ≤ α ta + u + N₁ * u := by
    by_cases hY1 : -1 < Y
    · have c1 := ceil_lt_add_one' hY1
      have m1 := mul_le_mul_of_nonneg_right hN₁R hu.le
      have m2 := mul_lt_mul_of_pos_right c1 hu
      nlinarith
    · have hY0 : ⌈Y⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
      rw [hY0] at hXY
      have hN₁' : N₁ = n - 3 := by rw [hN₁, hY0, Nat.sub_zero]
      have hcX : (n : ℝ) - 3 ≤ ⌈X⌉₊ := by
        rw [← hn3R]; exact_mod_cast (show n - 3 ≤ ⌈X⌉₊ by omega)
      have c1 := ceil_lt_add_one' hX1
      have hcbig : L + π - 2 * u < lam tc := by
        have m := mul_lt_mul_of_pos_right (lt_of_le_of_lt hcX c1) hu
        nlinarith
      rw [hN₁', hn3R]
      -- the site with the least bearing from `p` has the largest bearing from `y`
      suffices hrev : lam td ≤ α ta + π - u by nlinarith
      by_cases hsame : td = ta
      · rw [← hsame]; exact (hlam td htd).2.2.2.le
      · have hαne : α ta ≠ α td := by
          intro he
          obtain ⟨hρa, hra, -⟩ := hα ta hta
          obtain ⟨hρd, hrd, -⟩ := hα td htd
          rw [he] at hra
          exact lift_tie_false hD hu hρa hρd hra hrd (Ne.symm hsame)
            (hB p hp ta (hTQ' ta hta).1 td (hTQ' td htd).1 (hTQ' ta hta).2.1.symm
              hsame (hTQ' td htd).2.1.symm)
            (hB p hp td (hTQ' td htd).1 ta (hTQ' ta hta).1 (hTQ' td htd).2.1.symm
              (Ne.symm hsame) (hTQ' ta hta).2.1.symm)
        have hαlt : α ta < α td := lt_of_le_of_ne (hamin td htd) hαne
        by_contra hcon
        have hlt : lam ta ≤ lam td := hdmax ta hta
        obtain ⟨hρa, hra, -, -⟩ := hα ta hta
        obtain ⟨hρd, hrd, -, hαdL⟩ := hα td htd
        obtain ⟨hτa, hla, hla1, -⟩ := hlam ta hta
        obtain ⟨hτd, hld, -, -⟩ := hlam td htd
        have hya := hB y hy ta (hTQ' ta hta).1 td (hTQ' td htd).1 (hTQ' ta hta).2.2.symm
          hsame (hTQ' td htd).2.2.symm
        have hyd := hB y hy td (hTQ' td htd).1 ta (hTQ' ta hta).1 (hTQ' td htd).2.2.symm
          (Ne.symm hsame) (hTQ' ta hta).2.2.symm
        rcases eq_or_lt_of_le hlt with heq | hlt'
        · rw [heq] at hla
          exact lift_tie_false hD hu hτa hτd hla hld (Ne.symm hsame) hya hyd
        · obtain ⟨τ', θ', hτ', he', h3', h4'⟩ := chord_dir hD hτa hτd hla hld hlt'
            (by linarith [hcmin ta hta]) hya hyd
          obtain ⟨τ, θ, hτ, he, h3, h4⟩ := chord_dir hD hρa hρd hra hrd hαlt
            (by linarith) (hB p hp ta (hTQ' ta hta).1 td (hTQ' td htd).1
              (hTQ' ta hta).2.1.symm hsame (hTQ' td htd).2.1.symm)
            (hB p hp td (hTQ' td htd).1 ta (hTQ' ta hta).1 (hTQ' td htd).2.1.symm
              (Ne.symm hsame) (hTQ' ta hta).2.1.symm)
          exact lift_pos_false hD hτ hτ' (he.symm.trans he')
            (by linarith [hcmin ta hta]) (by linarith [hlamπ td htd])
  -- bins
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ j, ℓ j =
      if j ≤ N₁ then α ta + j * u else lam tc + ((j : ℝ) - N₁) * u := ⟨_, fun _ => rfl⟩
  have hbins : ∀ θ : ℝ, (α ta + u < θ ∧ θ < lam td - u) ∨ (lam tc + u < θ ∧ θ < α tb + π - u) →
      ∃ j ∈ Finset.Icc 1 (N₁ + N₂), ℓ j ≤ θ ∧ θ ≤ ℓ j + u := by
    intro θ hθ
    rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨j, hj, hj1, hj2⟩ := bin_of_interval (N := N₁) hu h1
        (by linarith only [hwin1, h2])
      obtain ⟨hj0, hjN⟩ := Finset.mem_Icc.mp hj
      refine ⟨j, Finset.mem_Icc.mpr ⟨hj0, le_trans hjN (Nat.le_add_right _ _)⟩, ?_, ?_⟩ <;>
        rw [hℓ, if_pos hjN]
      · linarith only [hj1]
      · linarith only [hj2]
    · obtain ⟨j, hj, hj1, hj2⟩ := bin_of_interval (N := N₂) hu h1
        (by linarith only [hwin2, h2])
      obtain ⟨hj0, hjN⟩ := Finset.mem_Icc.mp hj
      have hnot : ¬ N₁ + j ≤ N₁ := Nat.not_le.mpr (Nat.lt_add_of_pos_right hj0)
      refine ⟨N₁ + j, Finset.mem_Icc.mpr ⟨le_trans hj0 (Nat.le_add_left _ _),
        Nat.add_le_add_left hjN _⟩, ?_, ?_⟩ <;> rw [hℓ, if_neg hnot] <;> push_cast
      · linarith only [hj1]
      · linarith only [hj2]
  have hcap := inherited_cap_of_bins (m := N₁ + N₂) hn hD hB hTQ ℓ
    (fun t ht t' ht' htt' => by
      obtain ⟨hρt, hrt, hαt0, hαtL⟩ := hα t ht
      obtain ⟨hρt', hrt', hαt0', hαtL'⟩ := hα t' ht'
      obtain ⟨hτt, hlt, -, -⟩ := hlam t ht
      obtain ⟨hτt', hlt', -, -⟩ := hlam t' ht'
      have hQt := hTQ' t ht
      have hQt' := hTQ' t' ht'
      obtain ⟨κ, θ, hκ, he, h1, h2⟩ := chord_line hD hu hρt hρt' hrt hrt' htt'
        (hamin t ht) (hamin t' ht') (hbmax t ht) (hbmax t' ht') (by linarith)
        (hB p hp t hQt.1 t' hQt'.1 hQt.2.1.symm (Ne.symm htt') hQt'.2.1.symm)
        (hB p hp t' hQt'.1 t hQt.1 hQt'.2.1.symm htt' hQt.2.1.symm)
      obtain ⟨κ', θ', hκ', he', h1', h2'⟩ := chord_line hD hu hτt hτt' hlt hlt' htt'
        (hcmin t ht) (hcmin t' ht') (hdmax t ht) (hdmax t' ht') (by linarith)
        (hB y hy t hQt.1 t' hQt'.1 hQt.2.2.symm (Ne.symm htt') hQt'.2.2.symm)
        (hB y hy t' hQt'.1 t hQt.1 hQt'.2.2.symm htt' hQt.2.2.symm)
      obtain ⟨hph, hpiece⟩ := two_chart hD hu hκ hκ' he he' h1 h2 h1' h2' ha0 (by linarith)
        (by linarith) hdπ
      rw [hph]
      exact ⟨by linarith, by linarith, hbins θ hpiece⟩)
    (fun v hv f hf0 hfar => by
      obtain ⟨hρv, hrv, hαv0, hαvL⟩ := hα v hv
      obtain ⟨hτv, hlv, hlv1, hlv2⟩ := hlam v hv
      have hQv := hTQ' v hv
      obtain ⟨κ, hκ, hl, -⟩ := phase_lift hD hf0
      have pm := phase_mem D f
      have hpv := lift_neg hrv
      have hyv := lift_neg hlv
      rw [neg_sub] at hpv hyv
      have far1 := hfar _ (mem_pencil.mpr ⟨p, hp, hQv.2.1.symm, rfl⟩)
      rw [far_iff_lifts hD hκ (neg_ne_zero.mpr hρv.ne') hl hpv (by linarith) (by linarith)]
        at far1
      have far2 := hfar _ (mem_pencil.mpr ⟨y, hy, hQv.2.2.symm, rfl⟩)
      rw [far_iff_lifts hD hκ (neg_ne_zero.mpr hτv.ne') hl hyv (by linarith)
        (by linarith [hlamπ v hv])] at far2
      have h1 : α v + u < phase D f := by
        rcases lt_abs.mp far1.1 with h | h <;> linarith
      have h2 : phase D f < α v + π - u := by
        have := le_abs_self (phase D f - α v); linarith [far1.2]
      obtain ⟨κ', θ', hκ', he', h1', h2'⟩ : ∃ κ' θ' : ℝ, κ' ≠ 0 ∧
          f = D * (κ' * Complex.exp ((θ' : ℂ) * Complex.I)) ∧
          lam v + u < θ' ∧ θ' < lam v + π - u := by
        rcases lt_abs.mp far2.1 with h | h
        · refine ⟨κ, phase D f, hκ, hl, by linarith, ?_⟩
          have := le_abs_self (phase D f - lam v); linarith [far2.2]
        · refine ⟨-κ, phase D f + π, neg_ne_zero.mpr hκ, ?_, by linarith, ?_⟩
          · rw [exp_add_pi]; push_cast; rw [neg_mul_neg]; exact hl
          · have := neg_abs_le (phase D f - lam v); linarith [far2.2]
      obtain ⟨hph, hpiece⟩ := two_chart (a := α ta) (b := α tb) (c := lam tc) (d := lam td)
        hD hu hκ hκ' hl he' (by linarith [hamin v hv]) (by linarith [hbmax v hv]) (by linarith [hcmin v hv])
        (by linarith [hdmax v hv]) ha0 (by linarith) (by linarith) hdπ
      rw [hph]
      exact hbins _ hpiece)
  exact hcap.trans (Nat.pow_le_pow_right (by norm_num) hm)

/-! ### Polar sides -/

/-- The sites strictly before `y` in the polar order around `p`. -/
noncomputable def polarBefore (Q : Finset ℂ) (p y : ℂ) : Finset ℂ :=
  (Q \ {p, y}).filter fun x => 0 < ((y - p) / (x - p)).im

/-- The sites strictly after `y` in the polar order around `p`. -/
noncomputable def polarAfter (Q : Finset ℂ) (p y : ℂ) : Finset ℂ :=
  (Q \ {p, y}).filter fun t => 0 < ((t - p) / (y - p)).im

lemma mem_polarBefore {Q : Finset ℂ} {p y x : ℂ} :
    x ∈ polarBefore Q p y ↔ x ∈ Q ∧ x ≠ p ∧ x ≠ y ∧ 0 < ((y - p) / (x - p)).im := by
  simp only [polarBefore, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  tauto

lemma mem_polarAfter {Q : Finset ℂ} {p y t : ℂ} :
    t ∈ polarAfter Q p y ↔ t ∈ Q ∧ t ≠ p ∧ t ≠ y ∧ 0 < ((t - p) / (y - p)).im := by
  simp only [polarAfter, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  tauto

private lemma im_neg_of_inv_im_pos {w : ℂ} (h : 0 < (w⁻¹).im) : w.im < 0 := by
  rw [Complex.inv_im] at h
  by_contra hc
  exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (Complex.normSq_nonneg w)))

private lemma inv_im_pos_of_im_neg {w : ℂ} (h : w.im < 0) : 0 < (w⁻¹).im := by
  have hw : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at h; exact lt_irrefl _ h
  rw [Complex.inv_im]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hw)

/-- The witnesses of an internal polar site lie on the two sides. -/
private lemma polarInternal_sides {Q : Finset ℂ} {p y : ℂ} (hy : y ∈ Q) (h : PolarInternal Q p y) :
    p ≠ y ∧ (∃ x, x ∈ polarBefore Q p y) ∧ ∃ t, t ∈ polarAfter Q p y := by
  obtain ⟨x, hx, z, hz, h1, h2⟩ := h
  have hpy : p ≠ y := by
    rintro rfl; rw [sub_self, zero_div, Complex.zero_im] at h1; exact lt_irrefl _ h1
  have hD : y - p ≠ 0 := sub_ne_zero.mpr hpy.symm
  refine ⟨hpy, ⟨x, mem_polarBefore.mpr ⟨hx, ?_, ?_, h1⟩⟩, z, mem_polarAfter.mpr ⟨hz, ?_, ?_, h2⟩⟩
  · rintro rfl; rw [sub_self, div_zero, Complex.zero_im] at h1; exact lt_irrefl _ h1
  · rintro rfl; rw [div_self hD, Complex.one_im] at h1; exact lt_irrefl _ h1
  · rintro rfl; rw [sub_self, zero_div, Complex.zero_im] at h2; exact lt_irrefl _ h2
  · rintro rfl; rw [div_self hD, Complex.one_im] at h2; exact lt_irrefl _ h2

/-- Bearing data of a site from a sharp site `p`, relative to `y - p`. -/
private lemma ray_data {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y v : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hpy : p ≠ y) (hv : v ∈ Q) (hvp : v ≠ p) :
    0 < ‖(v - p) / (y - p)‖ ∧
      v - p = (y - p) * ((‖(v - p) / (y - p)‖ : ℝ) *
        Complex.exp ((Complex.arg ((v - p) / (y - p)) : ℂ) * Complex.I)) ∧
      |Complex.arg ((v - p) / (y - p))| < π / n :=
  ⟨norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hvp) (sub_ne_zero.mpr hpy.symm)),
    polar (sub_ne_zero.mpr hpy.symm) _, abs_arg_div_lt hn hB hp hy hv hpy.symm hvp⟩

/-- Bearings from a sharp site differ by less than `π / n`. -/
private lemma ray_pair {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y v w : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hpy : p ≠ y) (hv : v ∈ Q) (hvp : v ≠ p) (hw : w ∈ Q) (hwp : w ≠ p) :
    |Complex.arg ((w - p) / (y - p)) - Complex.arg ((v - p) / (y - p))| < π / n := by
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  by_cases hvw : v = w
  · rw [hvw, sub_self, abs_zero]; exact hu
  obtain ⟨hρv, hrv, hav⟩ := ray_data hn hB hp hy hpy hv hvp
  obtain ⟨hρw, hrw, haw⟩ := ray_data hn hB hp hy hpy hw hwp
  have h := angle_lt_of_isSharp hn hB hp hv hw hvp hwp hvw
  have hD : y - p ≠ 0 := sub_ne_zero.mpr hpy.symm
  rw [angle_eq_abs_arg_div hwp hvp, abs_arg_div_lifts hD hρw.ne' hρv.ne' hrw hrv
    (by rw [abs_lt] at hav haw; linarith) (by rw [abs_lt] at hav haw; linarith),
    if_pos (div_pos hρw hρv)] at h
  exact h

/-- A site before `y`: negative bearing from `p`, and the line `yx` with lift in
`(α x + u, π - u)`. -/
private lemma before_data {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y x : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hpy : p ≠ y) (hx : x ∈ polarBefore Q p y) :
    Complex.arg ((x - p) / (y - p)) < 0 ∧ ∃ τ l : ℝ, 0 < τ ∧
      y - x = (y - p) * (τ * Complex.exp ((l : ℂ) * Complex.I)) ∧
      Complex.arg ((x - p) / (y - p)) + π / n < l ∧ l < π - π / n := by
  obtain ⟨hxQ, hxp, hxy, him⟩ := mem_polarBefore.mp hx
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hD : y - p ≠ 0 := sub_ne_zero.mpr hpy.symm
  obtain ⟨hρ, hr, ha⟩ := ray_data hn hB hp hy hpy hxQ hxp
  have hneg : Complex.arg ((x - p) / (y - p)) < 0 := by
    rw [Complex.arg_neg_iff]
    apply im_neg_of_inv_im_pos
    rwa [inv_div]
  have hyl : y - p = (y - p) * (((1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
  rw [abs_lt] at ha
  obtain ⟨τ, l, hτ, he, h1, h2⟩ := chord_dir hD hρ one_pos hr hyl hneg (by linarith)
    (hB p hp.1 x hxQ y hy hxp.symm (Ne.symm hxy) hpy)
    (hB p hp.1 y hy x hxQ hpy hxy hxp.symm)
  exact ⟨hneg, τ, l, hτ, he, h1, by linarith⟩

/-- A site after `y`: positive bearing from `p`, and the ray `yt` with lift in
`(u, α t + π - u)`. -/
private lemma after_data {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y t : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hpy : p ≠ y) (ht : t ∈ polarAfter Q p y) :
    0 < Complex.arg ((t - p) / (y - p)) ∧ ∃ τ l : ℝ, 0 < τ ∧
      t - y = (y - p) * (τ * Complex.exp ((l : ℂ) * Complex.I)) ∧
      π / n < l ∧ l < Complex.arg ((t - p) / (y - p)) + π - π / n := by
  obtain ⟨htQ, htp, hty, him⟩ := mem_polarAfter.mp ht
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hD : y - p ≠ 0 := sub_ne_zero.mpr hpy.symm
  obtain ⟨hρ, hr, ha⟩ := ray_data hn hB hp hy hpy htQ htp
  have hpos : 0 < Complex.arg ((t - p) / (y - p)) := (arg_mem_of_im_pos him).1
  have hyl : y - p = (y - p) * (((1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
  rw [abs_lt] at ha
  obtain ⟨τ, l, hτ, he, h1, h2⟩ := chord_dir hD one_pos hρ hyl hr hpos (by linarith)
    (hB p hp.1 y hy t htQ hpy hty htp.symm)
    (hB p hp.1 t htQ y hy htp.symm (Ne.symm hty) hpy)
  exact ⟨hpos, τ, l, hτ, he, by linarith, h2⟩

/-- A site before and a site after `y` are seen from `y` under an angle in `(u, π - u)`. -/
private lemma before_after_far {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y x t : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hpy : p ≠ y) (hx : x ∈ polarBefore Q p y) (ht : t ∈ polarAfter Q p y) :
    projectiveFar (π / n) (t - y) (x - y) := by
  obtain ⟨hxQ, hxp, hxy, -⟩ := mem_polarBefore.mp hx
  obtain ⟨htQ, htp, hty, -⟩ := mem_polarAfter.mp ht
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hD : y - p ≠ 0 := sub_ne_zero.mpr hpy.symm
  obtain ⟨hxa, τx, lx, hτx, hex, hx1, hx2⟩ := before_data hn hB hp hy hpy hx
  obtain ⟨hta, τt, lt, hτt, het, ht1, ht2⟩ := after_data hn hB hp hy hpy ht
  have hpair := ray_pair hn hB hp hy hpy hxQ hxp htQ htp
  have hxt : x ≠ t := fun h => by rw [h] at hxa; linarith
  have hexy := lift_neg hex
  rw [neg_sub] at hexy
  have hang := hB t htQ y hy x hxQ hty hxy (Ne.symm hxt)
  rw [abs_lt] at hpair
  have hb1 : -π ≤ lt - lx := by linarith
  have hb2 : lt - lx ≤ π := by linarith
  rw [angle_eq_abs_arg_div hty hxy, abs_arg_div_lifts hD hτt.ne' (neg_ne_zero.mpr hτx.ne') het
    hexy hb1 hb2, if_neg (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hτt.le (by linarith)))]
    at hang
  unfold projectiveFar
  rw [abs_arg_div_lifts hD hτt.ne' (neg_ne_zero.mpr hτx.ne') het hexy hb1 hb2,
    if_neg (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hτt.le (by linarith)))]
  have habs : |lt - lx| < π - π / n := abs_lt.mpr ⟨by linarith, by linarith⟩
  constructor <;> linarith

/-- **One side is tight.** If `a_y ≥ n - 3`, then all sites before `y`, or all sites after `y`,
are seen from `y` within `π / n` of the line `yp`. -/
private lemma one_side_tight {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hpy : p ≠ y) (hh : n - 3 ≤ siteSlotCount n Q y) :
    (∀ x ∈ polarBefore Q p y, EuclideanGeometry.angle p y x < π / n) ∨
      (∀ t ∈ polarAfter Q p y, EuclideanGeometry.angle p y t < π / n) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hxa⟩, ⟨t, ht, hta⟩⟩ := hcon
  obtain ⟨hxQ, hxp, hxy, -⟩ := mem_polarBefore.mp hx
  obtain ⟨htQ, htp, hty, -⟩ := mem_polarAfter.mp ht
  have hfar := before_after_far hn hB hp hy hpy hx ht
  have hQ2 : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨p, hp.1, y, hy, hpy⟩
  have hle := pencilSlotCount_le_sub_four_of_weak hn (D' := pencil Q y)
    (mem_pencil.mpr ⟨p, hp.1, hpy, rfl⟩) (mem_pencil.mpr ⟨x, hxQ, hxy, rfl⟩)
    (mem_pencil.mpr ⟨t, htQ, hty, rfl⟩) (sub_ne_zero.mpr hpy) (sub_ne_zero.mpr hxy)
    (sub_ne_zero.mpr hty)
    (by
      rw [← angle_eq_abs_arg_div hxy hpy, EuclideanGeometry.angle_comm]
      exact ⟨hxa, (hB p hp.1 y hy x hxQ hpy hxy hxp.symm).le⟩)
    (by
      rw [← angle_eq_abs_arg_div hty hpy, EuclideanGeometry.angle_comm]
      exact ⟨hta, (hB p hp.1 y hy t htQ hpy hty htp.symm).le⟩)
    ⟨hfar.1.le, hfar.2.le⟩
  unfold siteSlotCount at hh
  rw [if_pos hQ2] at hh
  omega

/-- **Core, tight side before `y`.** -/
private theorem polar_core {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hint : PolarInternal Q p y) (hh : n - 3 ≤ siteSlotCount n Q y)
    (htight : ∀ x ∈ polarBefore Q p y, EuclideanGeometry.angle p y x < π / n) :
    ∑ x ∈ polarBefore Q p y, 2 ^ siteSlotCount n Q x ≤ 2 ^ (n - 3) ∧
      ∑ t ∈ polarAfter Q p y, 2 ^ siteSlotCount n Q t ≤ 2 ^ (n - 3) := by
  obtain ⟨hpy, ⟨x₀, hx₀⟩, -⟩ := polarInternal_sides hy hint
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hpi := Real.pi_pos
  have hD : y - p ≠ 0 := sub_ne_zero.mpr hpy.symm
  have hpyl : p - y = (y - p) * (((-1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
  -- lifts of the lines `yx`, `x` before `y`
  have hEdata : ∀ x ∈ polarBefore Q p y, ∃ τ l : ℝ, 0 < τ ∧
      x - y = (y - p) * (((-τ : ℝ) : ℂ) * Complex.exp ((l : ℂ) * Complex.I)) ∧
      Complex.arg ((x - p) / (y - p)) + π / n < l ∧ l < π / n := by
    intro x hx
    obtain ⟨hxQ, hxp, hxy, -⟩ := mem_polarBefore.mp hx
    obtain ⟨-, τ, l, hτ, he, h1, h2⟩ := before_data hn hB hp hy hpy hx
    have he' := lift_neg he
    rw [neg_sub] at he'
    refine ⟨τ, l, hτ, he', h1, ?_⟩
    have ht := htight x hx
    have hl0 : 0 < l := by
      have := (ray_data hn hB hp hy hpy hxQ hxp).2.2
      rw [abs_lt] at this; linarith
    rw [angle_eq_abs_arg_div hpy hxy, abs_arg_div_lifts hD (by norm_num)
      (neg_ne_zero.mpr hτ.ne') hpyl he' (by linarith) (by linarith),
      if_pos (div_pos_of_neg_of_neg (by norm_num) (by linarith)), zero_sub, abs_neg,
      abs_of_pos hl0] at ht
    exact ht
  choose! τE lE hE using hEdata
  have hbefore : polarBefore Q p y ⊆ Q := fun x hx => (mem_polarBefore.mp hx).1
  have hafter : polarAfter Q p y ⊆ Q := fun t ht => (mem_polarAfter.mp ht).1
  refine ⟨polar_side_tight hn hB hp hy hpy hbefore
    (fun h => (mem_polarBefore.mp h).2.1 rfl) (fun h => (mem_polarBefore.mp h).2.2.1 rfl)
    (fun x hx => ⟨-τE x, lE x, neg_ne_zero.mpr (hE x hx).1.ne', ?_, (hE x hx).2.2.2,
      (hE x hx).2.1⟩), ?_⟩
  · have := (ray_data hn hB hp hy hpy (mem_polarBefore.mp hx).1 (mem_polarBefore.mp hx).2.1).2.2
    rw [abs_lt] at this; linarith [(hE x hx).2.2.1]
  -- the far side
  obtain ⟨hx₀Q, hx₀p, hx₀y, -⟩ := mem_polarBefore.mp hx₀
  obtain ⟨hτ₀, hx₀l, hL1, hLu⟩ := hE x₀ hx₀
  have hα₀ := (ray_data hn hB hp hy hpy hx₀Q hx₀p).2.2
  rw [abs_lt] at hα₀
  have hTdata : ∀ t ∈ polarAfter Q p y, ∃ τ l : ℝ, 0 < τ ∧
      t - y = (y - p) * (τ * Complex.exp ((l : ℂ) * Complex.I)) ∧
      lE x₀ + π / n < l ∧ l < Complex.arg ((t - p) / (y - p)) + π - π / n := by
    intro t ht
    obtain ⟨htQ, htp, hty, -⟩ := mem_polarAfter.mp ht
    obtain ⟨-, τ, l, hτ, he, h1, h2⟩ := after_data hn hB hp hy hpy ht
    refine ⟨τ, l, hτ, he, ?_, h2⟩
    have hrt := (ray_data hn hB hp hy hpy htQ htp).2.2
    rw [abs_lt] at hrt
    have hxt : x₀ ≠ t := fun h => by
      have := (after_data hn hB hp hy hpy ht).1
      rw [← h] at this; linarith [(before_data hn hB hp hy hpy hx₀).1]
    have hang := hB t htQ y hy x₀ hx₀Q hty hx₀y (Ne.symm hxt)
    rw [angle_eq_abs_arg_div hty hx₀y, abs_arg_div_lifts hD hτ.ne' (neg_ne_zero.mpr hτ₀.ne') he
      hx₀l (by linarith) (by linarith),
      if_neg (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hτ.le (by linarith))),
      abs_of_pos (by linarith)] at hang
    linarith
  choose! τT lT hT using hTdata
  refine polar_side_far hn hB hp.1 hy hx₀Q hafter (fun h => (mem_polarAfter.mp h).2.1 rfl)
    (fun h => (mem_polarAfter.mp h).2.2.1 rfl) hpy hx₀y hh hτ₀ (by linarith) hLu hx₀l
    (α := fun t => Complex.arg ((t - p) / (y - p)))
    (ρ := fun t => ‖(t - p) / (y - p)‖) (lam := lT) (τ := τT)
    (fun t ht => ?_) (fun t ht => hT t ht) (fun t ht t' ht' => ?_)
  · obtain ⟨htQ, htp, -, -⟩ := mem_polarAfter.mp ht
    obtain ⟨hρ, hr, -⟩ := ray_data hn hB hp hy hpy htQ htp
    have hpair := ray_pair hn hB hp hy hpy hx₀Q hx₀p htQ htp
    rw [abs_lt] at hpair
    exact ⟨hρ, hr, (after_data hn hB hp hy hpy ht).1, by linarith⟩
  · by_contra hcon
    obtain ⟨htQ, htp, hty, -⟩ := mem_polarAfter.mp ht
    obtain ⟨ht'Q, ht'p, ht'y, -⟩ := mem_polarAfter.mp ht'
    have htt' : t ≠ t' := fun h => by rw [h, sub_self, abs_zero] at hcon; linarith
    obtain ⟨hτt, het, -, -⟩ := hT t ht
    obtain ⟨hτt', het', -, -⟩ := hT t' ht'
    have hQ2 : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨p, hp.1, y, hy, hpy⟩
    have f1 := before_after_far hn hB hp hy hpy hx₀ ht
    have f2 := before_after_far hn hB hp hy hpy hx₀ ht'
    have hang := hB t' ht'Q y hy t htQ ht'y hty (Ne.symm htt')
    have hl1 := (hT t ht).2.2.2
    have hl2 := (hT t' ht').2.2.2
    have ha1 := (after_data hn hB hp hy hpy ht).1
    have ha2 := (after_data hn hB hp hy hpy ht').1
    have hr1 := (ray_data hn hB hp hy hpy htQ htp).2.2
    have hr2 := (ray_data hn hB hp hy hpy ht'Q ht'p).2.2
    rw [abs_lt] at hr1 hr2
    have hb1 : -π ≤ lT t' - lT t := by linarith [(hT t ht).2.2.1, (hT t' ht').2.2.1]
    have hb2 : lT t' - lT t ≤ π := by linarith [(hT t ht).2.2.1, (hT t' ht').2.2.1]
    rw [angle_eq_abs_arg_div ht'y hty] at hang
    have hle := pencilSlotCount_le_sub_four_of_weak hn (D' := pencil Q y)
      (mem_pencil.mpr ⟨x₀, hx₀Q, hx₀y, rfl⟩) (mem_pencil.mpr ⟨t, htQ, hty, rfl⟩)
      (mem_pencil.mpr ⟨t', ht'Q, ht'y, rfl⟩) (sub_ne_zero.mpr hx₀y) (sub_ne_zero.mpr hty)
      (sub_ne_zero.mpr ht'y) ⟨f1.1.le, f1.2.le⟩ ⟨f2.1.le, f2.2.le⟩
      (by
        refine ⟨?_, hang.le⟩
        rw [abs_arg_div_lifts hD hτt'.ne' hτt.ne' het' het hb1 hb2, if_pos (div_pos hτt' hτt),
          abs_sub_comm]
        exact not_lt.mp hcon)
    unfold siteSlotCount at hh
    rw [if_pos hQ2] at hh
    omega

/-! ### Reflection -/

private lemma conj_injective : Function.Injective (starRingEnd ℂ) := (starRingEnd ℂ).injective

private lemma angle_conj {a v b : ℂ} (ha : a ≠ v) (hb : b ≠ v) :
    EuclideanGeometry.angle (starRingEnd ℂ a) (starRingEnd ℂ v) (starRingEnd ℂ b) =
      EuclideanGeometry.angle a v b := by
  rw [angle_eq_abs_arg_div ha hb,
    angle_eq_abs_arg_div (fun h => ha (conj_injective h)) (fun h => hb (conj_injective h)),
    ← map_sub, ← map_sub, ← map_div₀, abs_arg_conj]

private lemma far_conj {u : ℝ} {a b : ℂ} :
    projectiveFar u (starRingEnd ℂ a) (starRingEnd ℂ b) ↔ projectiveFar u a b := by
  unfold projectiveFar
  rw [← map_div₀, abs_arg_conj]

private lemma strictAngleBound_conj {α : ℝ} {Q : Finset ℂ} (hB : Crossing.StrictAngleBound α Q) :
    Crossing.StrictAngleBound α (Q.image (starRingEnd ℂ)) := by
  intro a' ha' z' hz' b' hb' haz hbz hab
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  have haz' : a ≠ z := fun h => haz (by rw [h])
  have hbz' : b ≠ z := fun h => hbz (by rw [h])
  rw [angle_conj haz' hbz']
  exact hB a ha z hz b hb haz' hbz' (fun h => hab (by rw [h]))

private lemma pencilSlotCount_conj_le {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) :
    pencilSlotCount n (D.image (starRingEnd ℂ)) ≤ pencilSlotCount n D := by
  apply pencilSlotCount_le_of
  intro F hF
  have hslots : pencilSlots (π / n) D (F.image (starRingEnd ℂ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact (map_ne_zero _).mpr (hF.1 s hs)
    · intro t ht t' ht' hne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp ht'
      rw [far_conj]
      exact hF.2.1 s hs s' hs' (fun h => hne (by rw [h]))
    · intro t ht e he
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      have h := hF.2.2 s hs _ (Finset.mem_image_of_mem (starRingEnd ℂ) he)
      rw [← far_conj, Complex.conj_conj] at h
      exact h
  have h := card_le_pencilSlotCount hn hslots
  rwa [Finset.card_image_of_injective _ conj_injective] at h

private lemma pencilSlotCount_conj {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) :
    pencilSlotCount n (D.image (starRingEnd ℂ)) = pencilSlotCount n D := by
  apply le_antisymm (pencilSlotCount_conj_le hn D)
  have h := pencilSlotCount_conj_le hn (D.image (starRingEnd ℂ))
  rwa [Finset.image_image, show (starRingEnd ℂ) ∘ (starRingEnd ℂ) = id from
    funext Complex.conj_conj, Finset.image_id] at h

private lemma pencil_conj (Q : Finset ℂ) (v : ℂ) :
    pencil (Q.image (starRingEnd ℂ)) (starRingEnd ℂ v) = (pencil Q v).image (starRingEnd ℂ) := by
  ext d
  rw [mem_pencil, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, hne, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨x - v, mem_pencil.mpr ⟨x, hx, fun h => hne (by rw [h]), rfl⟩, by rw [map_sub]⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨x, hx, hxv, rfl⟩ := mem_pencil.mp he
    exact ⟨starRingEnd ℂ x, Finset.mem_image_of_mem _ hx, fun h => hxv (conj_injective h),
      by rw [map_sub]⟩

private lemma siteSlotCount_conj {n : ℕ} (hn : 3 ≤ n) (Q : Finset ℂ) (v : ℂ) :
    siteSlotCount n (Q.image (starRingEnd ℂ)) (starRingEnd ℂ v) = siteSlotCount n Q v := by
  unfold siteSlotCount
  rw [Finset.card_image_of_injective _ conj_injective, pencil_conj, pencilSlotCount_conj hn]

private lemma conj_inv_im_pos_iff (w : ℂ) : 0 < (starRingEnd ℂ (w⁻¹)).im ↔ 0 < w.im := by
  rw [Complex.conj_im, Complex.inv_im, neg_div, neg_neg]
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hc)
      (Complex.normSq_nonneg w)))
  · intro h
    have hw : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at h; exact lt_irrefl _ h
    exact div_pos h (Complex.normSq_pos.mpr hw)

private lemma polarBefore_conj (Q : Finset ℂ) (p y : ℂ) :
    polarBefore (Q.image (starRingEnd ℂ)) (starRingEnd ℂ p) (starRingEnd ℂ y) =
      (polarAfter Q p y).image (starRingEnd ℂ) := by
  ext z
  simp only [mem_polarBefore, Finset.mem_image]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hzp, hzy, him⟩
    refine ⟨t, mem_polarAfter.mpr ⟨ht, fun h => hzp (by rw [h]), fun h => hzy (by rw [h]), ?_⟩,
      rfl⟩
    rwa [← map_sub, ← map_sub, ← map_div₀, ← inv_div (t - p) (y - p), conj_inv_im_pos_iff] at him
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htQ, htp, hty, him⟩ := mem_polarAfter.mp ht
    refine ⟨⟨t, htQ, rfl⟩, fun h => htp (conj_injective h),
      fun h => hty (conj_injective h), ?_⟩
    rwa [← map_sub, ← map_sub, ← map_div₀, ← inv_div (t - p) (y - p), conj_inv_im_pos_iff]

private lemma polarAfter_conj (Q : Finset ℂ) (p y : ℂ) :
    polarAfter (Q.image (starRingEnd ℂ)) (starRingEnd ℂ p) (starRingEnd ℂ y) =
      (polarBefore Q p y).image (starRingEnd ℂ) := by
  ext z
  simp only [mem_polarAfter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hzp, hzy, him⟩
    refine ⟨x, mem_polarBefore.mpr ⟨hx, fun h => hzp (by rw [h]), fun h => hzy (by rw [h]), ?_⟩,
      rfl⟩
    rwa [← map_sub, ← map_sub, ← map_div₀, ← inv_div (y - p) (x - p), conj_inv_im_pos_iff] at him
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxQ, hxp, hxy, him⟩ := mem_polarBefore.mp hx
    refine ⟨⟨x, hxQ, rfl⟩, fun h => hxp (conj_injective h),
      fun h => hxy (conj_injective h), ?_⟩
    rwa [← map_sub, ← map_sub, ← map_div₀, ← inv_div (y - p) (x - p), conj_inv_im_pos_iff]

private lemma sum_conj {n : ℕ} (hn : 3 ≤ n) (Q S : Finset ℂ) :
    ∑ v ∈ S.image (starRingEnd ℂ), 2 ^ siteSlotCount n (Q.image (starRingEnd ℂ)) v =
      ∑ v ∈ S, 2 ^ siteSlotCount n Q v := by
  rw [Finset.sum_image fun a _ b _ h => conj_injective h]
  exact Finset.sum_congr rfl fun v _ => by rw [siteSlotCount_conj hn]

/-! ### Main results -/

/-- **`A2_POLAR_INTERNAL_HIGH`, both sides.** For `n ≥ 4`, let `p` be a sharp site of a valid
`Q` and `y ∈ Q` an internal polar site with `a_y ≥ n - 3`. Then `a_y = n - 3`, and the sites
before `y` and the sites after `y` in the polar order around `p` each weigh at most
`2 ^ (n - 3)` in `Q`. -/
theorem polar_internal_high_sides {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hint : PolarInternal Q p y) (hh : n - 3 ≤ siteSlotCount n Q y) :
    siteSlotCount n Q y = n - 3 ∧
      ∑ x ∈ polarBefore Q p y, 2 ^ siteSlotCount n Q x ≤ 2 ^ (n - 3) ∧
      ∑ t ∈ polarAfter Q p y, 2 ^ siteSlotCount n Q t ≤ 2 ^ (n - 3) := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hpy, ⟨x₀, hx₀⟩, ⟨t₀, ht₀⟩⟩ := polarInternal_sides hy hint
  obtain ⟨hx₀Q, hx₀p, hx₀y, -⟩ := mem_polarBefore.mp hx₀
  obtain ⟨ht₀Q, ht₀p, ht₀y, -⟩ := mem_polarAfter.mp ht₀
  have hQ2 : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨p, hp.1, y, hy, hpy⟩
  refine ⟨le_antisymm ?_ hh, ?_⟩
  · unfold siteSlotCount
    rw [if_pos hQ2]
    exact pencilSlotCount_le_sub_three hn3 (mem_pencil.mpr ⟨x₀, hx₀Q, hx₀y, rfl⟩)
      (mem_pencil.mpr ⟨t₀, ht₀Q, ht₀y, rfl⟩) (before_after_far hn hB hp hy hpy hx₀ ht₀)
  rcases one_side_tight hn hB hp hy hpy hh with htight | htight
  · exact polar_core hn hB hp hy hint hh htight
  · set σ := starRingEnd ℂ with hσ
    have hB' := strictAngleBound_conj hB
    have hp' : isSharp n (Q.image σ) (σ p) :=
      ⟨Finset.mem_image_of_mem _ hp.1, by rw [siteSlotCount_conj hn3]; exact hp.2⟩
    have hy' : σ y ∈ Q.image σ := Finset.mem_image_of_mem _ hy
    have hint' : PolarInternal (Q.image σ) (σ p) (σ y) := by
      have h1 := (mem_polarBefore.mp
        ((polarBefore_conj Q p y).symm ▸ Finset.mem_image_of_mem σ ht₀ :
          σ t₀ ∈ polarBefore (Q.image σ) (σ p) (σ y)))
      have h2 := (mem_polarAfter.mp
        ((polarAfter_conj Q p y).symm ▸ Finset.mem_image_of_mem σ hx₀ :
          σ x₀ ∈ polarAfter (Q.image σ) (σ p) (σ y)))
      exact ⟨σ t₀, h1.1, σ x₀, h2.1, h1.2.2.2, h2.2.2.2⟩
    have hh' : n - 3 ≤ siteSlotCount n (Q.image σ) (σ y) := by
      rw [siteSlotCount_conj hn3]; exact hh
    have htight' : ∀ x ∈ polarBefore (Q.image σ) (σ p) (σ y),
        EuclideanGeometry.angle (σ p) (σ y) x < π / n := by
      intro x hx
      rw [polarBefore_conj] at hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨-, htp, hty, -⟩ := mem_polarAfter.mp ht
      rw [angle_conj hpy hty]
      exact htight t ht
    obtain ⟨h1, h2⟩ := polar_core hn hB' hp' hy' hint' hh' htight'
    rw [polarBefore_conj, sum_conj hn3] at h1
    rw [polarAfter_conj, sum_conj hn3] at h2
    exact ⟨h2, h1⟩

/-- The sites other than `p`, `y` split into the two polar sides. -/
private lemma sum_sdiff_polar {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y : ℂ} (hp : p ∈ Q) (hy : y ∈ Q) (hpy : p ≠ y)
    (f : ℂ → ℕ) :
    ∑ v ∈ Q \ {p, y}, f v = ∑ v ∈ polarBefore Q p y, f v + ∑ v ∈ polarAfter Q p y, f v := by
  rw [← Finset.sum_filter_add_sum_filter_not (Q \ {p, y})
    (fun x => 0 < ((y - p) / (x - p)).im)]
  congr 1
  apply Finset.sum_congr _ fun _ _ => rfl
  unfold polarAfter
  apply Finset.filter_congr
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hxQ, hxp, hxy⟩ := hx
  have hne := im_div_ne_zero hn hB hp hxQ hy hxp (Ne.symm hpy) hxy
  rw [← inv_div (y - p) (x - p)]
  constructor
  · intro h
    exact inv_im_pos_of_im_neg (lt_of_le_of_ne (not_lt.mp h) hne)
  · intro h h'
    exact absurd (im_neg_of_inv_im_pos h) (not_lt.mpr h'.le)

/-- **`A2_POLAR_INTERNAL_HIGH`.** For every `n ≥ 4`, a sharp site and an internal polar site
with slot count at least `n - 3` force `W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
theorem polarInternalHighProp (n : ℕ) (hn : 4 ≤ n) : PolarInternalHighProp n := by
  intro Q hB p y hp hy hint hh
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hy3, hE, hT⟩ := polar_internal_high_sides hn hB hp hy hint hh
  obtain ⟨hpy, -, -⟩ := polarInternal_sides hy hint
  have hsplit : siteWeight n Q = 2 ^ siteSlotCount n Q p + 2 ^ siteSlotCount n Q y +
      ∑ v ∈ Q \ {p, y}, 2 ^ siteSlotCount n Q v := by
    have hy' : y ∈ Q.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpy, hy⟩
    have he : (Q.erase p).erase y = Q \ {p, y} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or]
      tauto
    unfold siteWeight
    rw [← Finset.add_sum_erase Q _ hp.1, ← Finset.add_sum_erase (Q.erase p) _ hy', he, add_assoc]
  rw [hsplit, sum_sdiff_polar hn3 hB hp.1 hy hpy, hp.2, hy3]
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  omega

/-! ### Unconditional corollaries -/

/-- **Five-site cap.** For `n ≥ 4`, a valid set of five points has site weight at most
`5 * 2 ^ (n - 3)`. -/
theorem siteWeight_card_five {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ} (hQ : Q.card = 5)
    (hB : Crossing.StrictAngleBound (π / n) Q) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) :=
  siteWeight_card_five_of_polar hn hQ hB (polarInternalHighProp n hn)

/-- For `n ≥ 4`, a sharp site of a valid five-point set leaves at most two other sites with slot
count at least `n - 3`. -/
theorem no_sharp_plus_three_high_card_five_uncond {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hQ : Q.card = 5) (hB : Crossing.StrictAngleBound (π / n) Q) {p : ℂ} (hp : isSharp n Q p) :
    (highSites n Q p).card ≤ 2 :=
  no_sharp_plus_three_high_card_five hn hQ hB (polarInternalHighProp n hn) hp

/-- **Lemma 2 (deletion).** For `n ≥ 4`, if five sites of a valid six-point set have slot count
at least `n - 3`, then no one-point deletion has a sharp site. -/
theorem not_isSharp_erase_of_five_high_uncond {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hQ : Q.card = 6) (hB : Crossing.StrictAngleBound (π / n) Q) {H : Finset ℂ} (hHQ : H ⊆ Q)
    (hH : H.card = 5) (hhigh : ∀ v ∈ H, n - 3 ≤ siteSlotCount n Q v) {y : ℂ} (hy : y ∈ Q)
    (v : ℂ) : ¬ isSharp n (Q.erase y) v :=
  not_isSharp_erase_of_five_high hn hQ hB (polarInternalHighProp n hn) hHQ hH hhigh hy v

/-- **Zero-sharp six-site cap, conditional only on the angle-sum step.** For `n ≥ 4`, a valid
six-point set without sharp sites has site weight at most `5 * 2 ^ (n - 3)`, given
`SixFiveHighExclusion n`. -/
theorem siteWeight_card_six_zero_sharp_of_exclusion_uncond {n : ℕ} (hn : 4 ≤ n)
    {Q : Finset ℂ} (hQ : Q.card = 6) (hB : Crossing.StrictAngleBound (π / n) Q)
    (h0 : ∀ v, ¬ isSharp n Q v) (hX : SixFiveHighExclusion n) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) :=
  siteWeight_card_six_zero_sharp_of_exclusion hn hQ hB h0 (polarInternalHighProp n hn) hX

end SiteWeight

end Erdos504
