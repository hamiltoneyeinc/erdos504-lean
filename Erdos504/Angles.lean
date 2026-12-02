import Erdos504.Defs

/-!
# Crossing Angles, Sine-Wave Projections, and Triangle Orientations

Develops the 2D complex-plane angle machinery for the sine-wave crossing graph:
- `Cong2Pi` (congruence modulo `2π`),
- `wave p t = Re(p * exp(-i t))`,
- `crossAng (p, q) = arg(q - p) - π / 2`,
- `dphi u v ∈ [0, 2π)`,
- exact bridge between `dphi` and `EuclideanGeometry.angle`,
- uniform orientation of every non-collinear triangle.
-/

open Real EuclideanGeometry

namespace Erdos504.Crossing

/-- Congruence modulo `2π`. -/
def Cong2Pi (a b : ℝ) : Prop :=
  ∃ m : ℤ, a - b = (m : ℝ) * (2 * π)

lemma cong2Pi_refl (a : ℝ) : Cong2Pi a a := ⟨0, by simp⟩

lemma cong2Pi_symm {a b : ℝ} (h : Cong2Pi a b) : Cong2Pi b a := by
  obtain ⟨m, hm⟩ := h
  exact ⟨-m, by push_cast; linarith⟩

lemma cong2Pi_trans {a b c : ℝ} (h1 : Cong2Pi a b) (h2 : Cong2Pi b c) : Cong2Pi a c := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  exact ⟨m1 + m2, by push_cast; linarith⟩

lemma cong2Pi_add {a b c d : ℝ} (h1 : Cong2Pi a b) (h2 : Cong2Pi c d) :
    Cong2Pi (a + c) (b + d) := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  exact ⟨m1 + m2, by push_cast; linarith⟩

lemma cong2Pi_sub {a b c d : ℝ} (h1 : Cong2Pi a b) (h2 : Cong2Pi c d) :
    Cong2Pi (a - c) (b - d) := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  exact ⟨m1 - m2, by push_cast; linarith⟩

lemma cong2Pi_iff_exp_eq {a b : ℝ} :
    Cong2Pi a b ↔ Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : (a : ℂ) = (b : ℂ) + (m : ℂ) * (2 * (π : ℂ)) := by
      exact_mod_cast (by linarith : a = b + (m : ℝ) * (2 * π))
    rw [h1]; ring
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith

lemma cong2Pi_toIcoMod (a x : ℝ) : Cong2Pi (toIcoMod Real.two_pi_pos a x) x := by
  refine ⟨-(toIcoDiv Real.two_pi_pos a x), ?_⟩
  rw [toIcoMod]
  simp only [zsmul_eq_mul, Int.cast_neg]
  ring

lemma eq_of_cong2Pi_of_abs_lt {a b : ℝ} (h : Cong2Pi a b) (hab : |a - b| < 2 * π) : a = b := by
  obtain ⟨m, hm⟩ := h
  rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have hm1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hm2 : |m| < 1 := by exact_mod_cast hm1
  rw [abs_lt] at hm2
  have hm0 : m = 0 := by omega
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul] at hm
  linarith

lemma toIcoMod_eq_of_cong2Pi {a x y : ℝ} (h : Cong2Pi x y) :
    toIcoMod Real.two_pi_pos a x = toIcoMod Real.two_pi_pos a y := by
  have hc : Cong2Pi (toIcoMod Real.two_pi_pos a x) (toIcoMod Real.two_pi_pos a y) :=
    cong2Pi_trans (cong2Pi_toIcoMod a x) (cong2Pi_trans h (cong2Pi_symm (cong2Pi_toIcoMod a y)))
  have hx := toIcoMod_mem_Ico Real.two_pi_pos a x
  have hy := toIcoMod_mem_Ico Real.two_pi_pos a y
  exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

lemma cos_eq_of_cong2Pi {a b : ℝ} (h : Cong2Pi a b) : Real.cos a = Real.cos b := by
  have he := cong2Pi_iff_exp_eq.mp h
  have hre := congrArg Complex.re he
  simpa [Complex.exp_ofReal_mul_I_re] using hre

lemma sin_eq_of_cong2Pi {a b : ℝ} (h : Cong2Pi a b) : Real.sin a = Real.sin b := by
  have he := cong2Pi_iff_exp_eq.mp h
  have him := congrArg Complex.im he
  simpa [Complex.exp_ofReal_mul_I_im] using him

/-- Orthogonal projection sine wave of a point `p ∈ ℂ` at direction `t ∈ ℝ`. -/
noncomputable def wave (p : ℂ) (t : ℝ) : ℝ :=
  (p * Complex.exp (-(t : ℂ) * Complex.I)).re

lemma wave_eq (p : ℂ) (t : ℝ) : wave p t = p.re * Real.cos t + p.im * Real.sin t := by
  unfold wave
  have hneg : (-(t : ℂ)) * Complex.I = (((-t : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [hneg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg]
  ring

lemma wave_continuous (p : ℂ) : Continuous (wave p) := by
  have : wave p = fun t => p.re * Real.cos t + p.im * Real.sin t := funext (wave_eq p)
  rw [this]
  fun_prop

lemma wave_periodic (p : ℂ) (t : ℝ) : wave p (t + 2 * π) = wave p t := by
  simp only [wave_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma wave_sub (p q : ℂ) (t : ℝ) :
    wave q t - wave p t = ‖q - p‖ * Real.sin (t - (Complex.arg (q - p) - π / 2)) := by
  have hdiff : wave q t - wave p t = wave (q - p) t := by
    simp only [wave_eq, Complex.sub_re, Complex.sub_im]; ring
  rw [hdiff]
  by_cases h0 : q - p = 0
  · simp [h0, wave_eq]
  · have hpolar := (Complex.norm_mul_exp_arg_mul_I (q - p)).symm
    have hre : (q - p).re = ‖q - p‖ * Real.cos (Complex.arg (q - p)) := by
      have := congrArg Complex.re hpolar
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at this
      exact this
    have him : (q - p).im = ‖q - p‖ * Real.sin (Complex.arg (q - p)) := by
      have := congrArg Complex.im hpolar
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at this
      exact this
    rw [wave_eq, hre, him]
    have hsin : Real.sin (t - (Complex.arg (q - p) - π / 2)) =
        Real.cos (Complex.arg (q - p) - t) := by
      have : t - (Complex.arg (q - p) - π / 2) = π / 2 - (Complex.arg (q - p) - t) := by ring
      rw [this, Real.sin_pi_div_two_sub]
    rw [hsin, Real.cos_sub]
    ring

/-- Vertices of the crossing graph: ordered pairs of distinct points in `S`. -/
abbrev V (S : Finset ℂ) := { e : S × S // e.1 ≠ e.2 }

/-- Reversal involution on ordered pairs. -/
def bar {S : Finset ℂ} (v : V S) : V S := ⟨(v.1.2, v.1.1), v.2.symm⟩

@[simp] lemma bar_bar {S : Finset ℂ} (v : V S) : bar (bar v) = v := rfl

lemma bar_ne_self {S : Finset ℂ} (v : V S) : bar v ≠ v := by
  intro h
  have := congrArg (fun x : V S => x.1.1) h
  exact v.2 this.symm

/-- Crossing angle of `v = (p, q)`: the angle where `wave q` rises past `wave p`. -/
noncomputable def crossAng {S : Finset ℂ} (v : V S) : ℝ :=
  Complex.arg ((v.1.2 : ℂ) - (v.1.1 : ℂ)) - π / 2

/-- Wrapped crossing angle in `[0, 2π)`. -/
noncomputable def phi {S : Finset ℂ} (v : V S) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (crossAng v)

lemma phi_nonneg {S : Finset ℂ} (v : V S) : 0 ≤ phi v :=
  (toIcoMod_mem_Ico Real.two_pi_pos 0 (crossAng v)).1

lemma phi_lt_two_pi {S : Finset ℂ} (v : V S) : phi v < 2 * π := by
  have h := (toIcoMod_mem_Ico Real.two_pi_pos 0 (crossAng v)).2
  rw [zero_add] at h
  exact h

lemma cong2Pi_phi {S : Finset ℂ} (v : V S) : Cong2Pi (phi v) (crossAng v) :=
  cong2Pi_toIcoMod 0 (crossAng v)

lemma cong2Pi_crossAng_bar {S : Finset ℂ} (v : V S) :
    Cong2Pi (crossAng (bar v)) (crossAng v + π) := by
  have hne : (v.1.2 : ℂ) - (v.1.1 : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v.2.symm)
  have hneg : (v.1.1 : ℂ) - (v.1.2 : ℂ) = -((v.1.2 : ℂ) - (v.1.1 : ℂ)) := by ring
  rw [cong2Pi_iff_exp_eq]
  have hnorm_pos : (0 : ℝ) < ‖(v.1.2 : ℂ) - (v.1.1 : ℂ)‖ := norm_pos_iff.mpr hne
  have hnorm_ne : (‖(v.1.2 : ℂ) - (v.1.1 : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
  have hnorm_eq : ‖(v.1.1 : ℂ) - (v.1.2 : ℂ)‖ = ‖(v.1.2 : ℂ) - (v.1.1 : ℂ)‖ := by rw [hneg, norm_neg]
  have hp1 := Complex.norm_mul_exp_arg_mul_I ((v.1.2 : ℂ) - (v.1.1 : ℂ))
  have hp2 := Complex.norm_mul_exp_arg_mul_I ((v.1.1 : ℂ) - (v.1.2 : ℂ))
  rw [hnorm_eq] at hp2
  have hexp_arg : Complex.exp ((Complex.arg ((v.1.1 : ℂ) - (v.1.2 : ℂ)) : ℂ) * Complex.I) =
      -Complex.exp ((Complex.arg ((v.1.2 : ℂ) - (v.1.1 : ℂ)) : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ hnorm_ne
    rw [hp2, mul_neg, hp1, hneg]
  have hbar_exp : Complex.exp ((crossAng (bar v) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg ((v.1.1 : ℂ) - (v.1.2 : ℂ)) : ℂ) * Complex.I) *
        (Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I))⁻¹ := by
    dsimp only [crossAng, bar]; push_cast
    rw [sub_mul, Complex.exp_sub, div_eq_mul_inv]
  have hcur_exp : Complex.exp (((crossAng v + π : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((Complex.arg ((v.1.2 : ℂ) - (v.1.1 : ℂ)) : ℂ) * Complex.I) *
        (Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I))⁻¹ := by
    dsimp only [crossAng]; push_cast
    rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I, div_eq_mul_inv]
    ring
  rw [hbar_exp, hcur_exp, hexp_arg]

/-- Forward angular increment `dphi u v ∈ [0, 2π)` from `u` to `v`. -/
noncomputable def dphi {S : Finset ℂ} (u v : V S) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (crossAng v - crossAng u)

lemma dphi_nonneg {S : Finset ℂ} (u v : V S) : 0 ≤ dphi u v :=
  (toIcoMod_mem_Ico Real.two_pi_pos 0 _).1

lemma dphi_lt_two_pi {S : Finset ℂ} (u v : V S) : dphi u v < 2 * π := by
  have h := (toIcoMod_mem_Ico Real.two_pi_pos 0 (crossAng v - crossAng u)).2
  rw [zero_add] at h
  exact h

lemma cong2Pi_dphi {S : Finset ℂ} (u v : V S) :
    Cong2Pi (dphi u v) (crossAng v - crossAng u) :=
  cong2Pi_toIcoMod 0 _

lemma dphi_self {S : Finset ℂ} (u : V S) : dphi u u = 0 := by
  unfold dphi; rw [sub_self]
  exact eq_of_cong2Pi_of_abs_lt (cong2Pi_toIcoMod 0 0) (by
    have h := toIcoMod_mem_Ico Real.two_pi_pos 0 0
    rw [sub_zero, abs_of_nonneg h.1]; linarith [h.2])

lemma dphi_bar_bar {S : Finset ℂ} (u v : V S) : dphi (bar u) (bar v) = dphi u v := by
  apply toIcoMod_eq_of_cong2Pi
  have hu := cong2Pi_crossAng_bar u
  have hv := cong2Pi_crossAng_bar v
  have hsub := cong2Pi_sub hv hu
  simpa [add_sub_add_right_eq_sub] using hsub

lemma dphi_swap_of_pos {S : Finset ℂ} {u v : V S} (hpos : 0 < dphi u v) :
    dphi v u = 2 * π - dphi u v := by
  have hc : Cong2Pi (dphi v u) (2 * π - dphi u v) := by
    have h1 := cong2Pi_dphi v u
    have h2 := cong2Pi_dphi u v
    have h3 : Cong2Pi (crossAng u - crossAng v) (-(dphi u v)) := by
      have := cong2Pi_sub (cong2Pi_refl 0) h2
      simpa using cong2Pi_symm this
    have h4 : Cong2Pi (-(dphi u v)) (2 * π - dphi u v) := ⟨-1, by ring⟩
    exact cong2Pi_trans h1 (cong2Pi_trans h3 h4)
  have hlt1 := dphi_lt_two_pi u v
  have hnn2 := dphi_nonneg v u
  have hlt2 := dphi_lt_two_pi v u
  exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith)

lemma dphi_to_bar_of_lt_pi {S : Finset ℂ} {u v : V S} (hpos : 0 < dphi u v) (hlt : dphi u v < π) :
    dphi v (bar u) = π - dphi u v := by
  have hc : Cong2Pi (dphi v (bar u)) (π - dphi u v) := by
    have h1 := cong2Pi_dphi v (bar u)
    have h2 := cong2Pi_crossAng_bar u
    have h3 := cong2Pi_dphi u v
    have h4 : Cong2Pi (crossAng (bar u) - crossAng v) (π - (crossAng v - crossAng u)) := by
      have := cong2Pi_sub h2 (cong2Pi_refl (crossAng v))
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have h5 : Cong2Pi (π - (crossAng v - crossAng u)) (π - dphi u v) :=
      cong2Pi_sub (cong2Pi_refl π) (cong2Pi_symm h3)
    exact cong2Pi_trans h1 (cong2Pi_trans h4 h5)
  have hnn := dphi_nonneg v (bar u)
  have hlt2 := dphi_lt_two_pi v (bar u)
  exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])

lemma dphi_from_bar_of_lt_pi {S : Finset ℂ} {u v : V S} (hpos : 0 < dphi u v) (hlt : dphi u v < π) :
    dphi (bar u) v = π + dphi u v := by
  have h1 := dphi_to_bar_of_lt_pi hpos hlt
  have hpos' : 0 < dphi v (bar u) := by linarith
  have h2 := dphi_swap_of_pos hpos'
  linarith

lemma dphi_eq_zero_or_pi_iff_wave {S : Finset ℂ} (u v : V S) :
    (dphi u v = 0 ∨ dphi u v = π) ↔
      wave (v.1.2 : ℂ) (crossAng u) = wave (v.1.1 : ℂ) (crossAng u) := by
  have hne : (v.1.2 : ℂ) - (v.1.1 : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v.2.symm)
  have hnorm : 0 < ‖(v.1.2 : ℂ) - (v.1.1 : ℂ)‖ := norm_pos_iff.mpr hne
  conv_rhs => rw [← sub_eq_zero, wave_sub]
  constructor
  · rintro (h0 | hpi)
    · have hc : Cong2Pi (crossAng u - crossAng v) 0 := by
        have := cong2Pi_symm (cong2Pi_dphi u v)
        rw [h0] at this
        have := cong2Pi_sub (cong2Pi_refl 0) this
        simpa using this
      have hsin := sin_eq_of_cong2Pi hc
      simp only [Real.sin_zero] at hsin
      change ‖(v.1.2 : ℂ) - (v.1.1 : ℂ)‖ * Real.sin (crossAng u - crossAng v) = 0
      rw [hsin, mul_zero]
    · have hc : Cong2Pi (crossAng u - crossAng v) (-π) := by
        have := cong2Pi_symm (cong2Pi_dphi u v)
        rw [hpi] at this
        have := cong2Pi_sub (cong2Pi_refl 0) this
        simpa using this
      have hsin := sin_eq_of_cong2Pi hc
      simp only [Real.sin_neg, Real.sin_pi, neg_zero] at hsin
      change ‖(v.1.2 : ℂ) - (v.1.1 : ℂ)‖ * Real.sin (crossAng u - crossAng v) = 0
      rw [hsin, mul_zero]
  · intro hmul
    have hsin0 : Real.sin (crossAng u - crossAng v) = 0 := by
      have := (mul_eq_zero.mp hmul).resolve_left hnorm.ne'
      simpa [crossAng] using this
    have hsin_dphi : Real.sin (dphi u v) = 0 := by
      have hc := cong2Pi_dphi u v
      have h1 := sin_eq_of_cong2Pi hc
      rw [h1, show crossAng v - crossAng u = -(crossAng u - crossAng v) by ring, Real.sin_neg, hsin0, neg_zero]
    rw [Real.sin_eq_zero_iff] at hsin_dphi
    obtain ⟨k, hk⟩ := hsin_dphi
    have hnn := dphi_nonneg u v
    have hlt := dphi_lt_two_pi u v
    have hk0 : (0 : ℝ) ≤ k := by nlinarith [Real.pi_pos]
    have hk2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have hk_int0 : 0 ≤ k := by exact_mod_cast hk0
    have hk_int2 : k < 2 := by exact_mod_cast hk2
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · left; simp at hk; exact hk.symm
    · right; simp at hk; exact hk.symm

/-- Incidence of a point `p ∈ S` with an ordered pair `v = (x, y)`. -/
def Inc {S : Finset ℂ} (p : S) (v : V S) : Prop :=
  v.1.1 = p ∨ v.1.2 = p

lemma inc_bar {S : Finset ℂ} {p : S} {v : V S} (h : Inc p v) : Inc p (bar v) :=
  h.symm

/-- Sign of `p` in `v`: `true` if `p` is the tail `v.1.1`, `false` if `p` is the head `v.1.2`. -/
noncomputable def sgn {S : Finset ℂ} (p : S) (v : V S) : Bool :=
  decide (v.1.1 = p)

lemma sgn_bar {S : Finset ℂ} {p : S} {v : V S} (h : Inc p v) : sgn p (bar v) = !(sgn p v) := by
  unfold sgn bar
  rcases h with h1 | h2
  · have hne : v.1.2 ≠ p := fun h => v.2 (h1.trans h.symm)
    simp [h1, hne]
  · have hne : v.1.1 ≠ p := fun h => v.2 (h.trans h2.symm)
    simp [h2, hne]

/-- The other endpoint of `v` incident to `p`. -/
noncomputable def other {S : Finset ℂ} (p : S) (v : V S) : S :=
  if v.1.1 = p then v.1.2 else v.1.1

lemma other_ne {S : Finset ℂ} {p : S} {v : V S} (h : Inc p v) : other p v ≠ p := by
  unfold other
  split_ifs with h1
  · exact fun h2 => v.2 (h1.trans h2.symm)
  · rcases h with h' | h'
    · exact absurd h' h1
    · exact fun h2 => v.2 (h2.trans h'.symm)

lemma other_bar {S : Finset ℂ} {p : S} {v : V S} (h : Inc p v) : other p (bar v) = other p v := by
  unfold other bar
  rcases h with h1 | h2
  · have hne : v.1.2 ≠ p := fun h => v.2 (h1.trans h.symm)
    simp [h1, hne]
  · have hne : v.1.1 ≠ p := fun h => v.2 (h.trans h2.symm)
    simp [h2, hne]

/-- Polar direction of `(other p v : ℂ) - (p : ℂ)` in terms of `crossAng v` and `sgn p v`. -/
lemma ray_polar {S : Finset ℂ} {p : S} {v : V S} (h : Inc p v) :
    ∃ r : ℝ, 0 < r ∧
      ((other p v : ℂ) - (p : ℂ)) =
        (r : ℂ) * Complex.exp (((crossAng v + π / 2 + if sgn p v then 0 else π : ℝ) : ℂ) * Complex.I) := by
  have hne : ((other p v : ℂ) - (p : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast other_ne h)
  refine ⟨‖(other p v : ℂ) - (p : ℂ)‖, norm_pos_iff.mpr hne, ?_⟩
  rcases h with h1 | h2
  · have hs : sgn p v = true := by simp [sgn, h1]
    have ho : other p v = v.1.2 := by simp [other, h1]
    rw [hs, ho, if_pos rfl, add_zero]
    have hca : crossAng v + π / 2 = Complex.arg ((v.1.2 : ℂ) - (p : ℂ)) := by
      dsimp only [crossAng]; rw [h1]; ring
    rw [hca]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · have hne1 : v.1.1 ≠ p := fun h => v.2 (h.trans h2.symm)
    have hs : sgn p v = false := by simp [sgn, hne1]
    have ho : other p v = v.1.1 := by simp [other, hne1]
    rw [hs, ho, if_neg Bool.false_ne_true]
    have hsub : (v.1.1 : ℂ) - (p : ℂ) = -((v.1.2 : ℂ) - (v.1.1 : ℂ)) := by rw [h2]; ring
    rw [hsub, norm_neg]
    have hca : crossAng v + π / 2 + π = Complex.arg ((v.1.2 : ℂ) - (v.1.1 : ℂ)) + π := by
      dsimp only [crossAng]; ring
    rw [hca, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have hp := Complex.norm_mul_exp_arg_mul_I ((v.1.2 : ℂ) - (v.1.1 : ℂ))
    calc -((v.1.2 : ℂ) - (v.1.1 : ℂ))
        = -(‖(v.1.2 : ℂ) - (v.1.1 : ℂ)‖ * Complex.exp ((Complex.arg ((v.1.2 : ℂ) - (v.1.1 : ℂ)) : ℂ) * Complex.I)) := by
          rw [hp]
      _ = _ := by ring

/-- Exact Euclidean angle between two rays at a shared point `p` with `0 < dphi u v < π`. -/
lemma angle_eq_of_dphi_lt_pi {S : Finset ℂ} {p : S} {u v : V S}
    (hu : Inc p u) (hv : Inc p v) (hpos : 0 < dphi u v) (hlt : dphi u v < π) :
    EuclideanGeometry.angle (other p u : ℂ) (p : ℂ) (other p v : ℂ) =
      if sgn p u = sgn p v then dphi u v else π - dphi u v := by
  obtain ⟨r₁, hr₁, hpol1⟩ := ray_polar hu
  obtain ⟨r₂, hr₂, hpol2⟩ := ray_polar hv
  let α₁ := crossAng u + π / 2 + if sgn p u then 0 else π
  let α₂ := crossAng v + π / 2 + if sgn p v then 0 else π
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub]
  rw [hpol1, hpol2]
  have hn1 : ‖(r₁ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)‖ = r₁ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
  have hn2 : ‖(r₂ : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)‖ = r₂ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr₂.le]
  rw [hn1, hn2]
  have hsmul1 : (r₁ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) =
      r₁ • Complex.exp ((α₁ : ℂ) * Complex.I) := (Complex.real_smul).symm
  have hsmul2 : (r₂ : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I) =
      r₂ • Complex.exp ((α₂ : ℂ) * Complex.I) := (Complex.real_smul).symm
  rw [hsmul1, hsmul2, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hcos_inn : @inner ℝ ℂ _ (Complex.exp ((α₁ : ℂ) * Complex.I))
      (Complex.exp ((α₂ : ℂ) * Complex.I)) = Real.cos (α₂ - α₁) := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_neg, sub_neg_eq_add]
    rw [Real.cos_sub]
  rw [hcos_inn]
  have hcancel : r₁ * (r₂ * Real.cos (α₂ - α₁)) / (r₁ * r₂) = Real.cos (α₂ - α₁) := by
    field_simp [hr₁.ne', hr₂.ne']
  rw [hcancel]
  split_ifs with hsgn
  · have hcong : Cong2Pi (α₂ - α₁) (dphi u v) := by
      have : α₂ - α₁ = crossAng v - crossAng u := by dsimp only [α₁, α₂]; rw [hsgn]; ring
      rw [this]; exact cong2Pi_symm (cong2Pi_dphi u v)
    rw [cos_eq_of_cong2Pi hcong, Real.arccos_cos hpos.le hlt.le]
  · have hcong : Cong2Pi (α₂ - α₁) (dphi u v + π) := by
      have hdiff : Cong2Pi (α₂ - α₁) (crossAng v - crossAng u + π) := by
        dsimp only [α₁, α₂]
        cases hsu : sgn p u <;> cases hsv : sgn p v
        · exact absurd (hsu.trans hsv.symm) hsgn
        · simp only [↓reduceIte, Bool.false_eq_true]; refine ⟨-1, by push_cast; ring⟩
        · simp only [↓reduceIte, Bool.false_eq_true]; refine ⟨0, by push_cast; ring⟩
        · exact absurd (hsu.trans hsv.symm) hsgn
      exact cong2Pi_trans hdiff (cong2Pi_add (cong2Pi_symm (cong2Pi_dphi u v)) (cong2Pi_refl π))
    rw [cos_eq_of_cong2Pi hcong, Real.cos_add_pi, ← Real.cos_pi_sub,
        Real.arccos_cos (by linarith) (by linarith)]

/-- If no triple in `S` has angle `≥ π` (equivalently, all distinct triples have angle `< π`),
then two distinct rays at `p` with `u ≠ v` and `u ≠ bar v` have `dphi u v ∉ {0, π}`. -/
lemma dphi_ne_zero_ne_pi_of_lt_pi {S : Finset ℂ}
    (hnoPi : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < π)
    {p : S} {u v : V S} (hu : Inc p u) (hv : Inc p v) (hne : u ≠ v) (hne_bar : v ≠ bar u) :
    dphi u v ≠ 0 ∧ dphi u v ≠ π := by
  have ho_ne : other p u ≠ other p v := by
    intro heq
    rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
    · have : u.1.2 = v.1.2 := by simpa [other, hu1, hv1] using heq
      exact hne (Subtype.ext (Prod.ext (hu1.trans hv1.symm) this))
    · have hne_v1 : v.1.1 ≠ p := fun h => v.2 (h.trans hv2.symm)
      have : u.1.2 = v.1.1 := by simpa [other, hu1, hne_v1] using heq
      exact hne_bar (Subtype.ext (Prod.ext this.symm (hv2.trans hu1.symm)))
    · have hne_u1 : u.1.1 ≠ p := fun h => u.2 (h.trans hu2.symm)
      have : u.1.1 = v.1.2 := by simpa [other, hne_u1, hv1] using heq
      exact hne_bar (Subtype.ext (Prod.ext (hv1.trans hu2.symm) this.symm))
    · have hne_u1 : u.1.1 ≠ p := fun h => u.2 (h.trans hu2.symm)
      have hne_v1 : v.1.1 ≠ p := fun h => v.2 (h.trans hv2.symm)
      have : u.1.1 = v.1.1 := by simpa [other, hne_u1, hne_v1] using heq
      exact hne (Subtype.ext (Prod.ext this (hu2.trans hv2.symm)))
  -- If `dphi u v = 0` or `π`, then the rays `(other p u - p)` and `(other p v - p)` are collinear,
  -- so one of the three angles of the triple `{other p u, p, other p v}` equals `π`!
  have hcol : ∀ (a b c : ℂ), a ∈ S → b ∈ S → c ∈ S → a ≠ b → c ≠ b → a ≠ c →
      ∀ (r₁ r₂ : ℝ) (α : ℝ), 0 < r₁ → 0 < r₂ →
      (a - b = (r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) →
      (c - b = (r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∨
       c - b = -(r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) → False := by
    intro a b c ha hb hc hab hcb hac r₁ r₂ α hr₁ hr₂ h1 h2
    have hpi_ang : ∀ x y z : ℂ, x ∈ S → y ∈ S → z ∈ S → x ≠ y → z ≠ y → x ≠ z →
        ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
        x - y = (t₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) →
        z - y = -(t₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) → False := by
      intro x y z hx hy hz hxy hzy hxz t₁ t₂ ht₁ ht₂ hxy' hzy'
      have hlt := hnoPi x hx y hy z hz hxy hzy hxz
      have heq_pi : EuclideanGeometry.angle x y z = π := by
        unfold EuclideanGeometry.angle InnerProductGeometry.angle
        simp only [vsub_eq_sub, hxy', hzy']
        have hn1 : ‖(t₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ = t₁ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht₁.le]
        have hn2 : ‖-(t₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ = t₂ := by
          rw [neg_mul, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg ht₂.le]
        rw [hn1, hn2]
        have hs1 : (t₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
            t₁ • Complex.exp ((α : ℂ) * Complex.I) := (Complex.real_smul).symm
        have hs2 : -(t₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
            (-t₂) • Complex.exp ((α : ℂ) * Complex.I) := by
          rw [Complex.real_smul]; push_cast; ring
        rw [hs1, hs2, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
            Complex.norm_exp_ofReal_mul_I]
        simp only [RCLike.conj_to_real, one_pow, mul_one]
        have : t₁ * (-t₂) / (t₁ * t₂) = -1 := by field_simp [ht₁.ne', ht₂.ne']
        rw [this, Real.arccos_neg_one]
      linarith
    rcases h2 with h2 | h2
    · -- Same ray: `a - b = r₁ e^{iα}`, `c - b = r₂ e^{iα}`; whichever of `r₁, r₂` is smaller has angle `π`!
      rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · -- `a` is strictly between `b` and `c`: `b - a = -r₁ e^{iα}`, `c - a = (r₂ - r₁) e^{iα}`!
        have hba : b - a = -(r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
          have : b - a = -(a - b) := by ring
          rw [this, h1]; ring
        have hca : c - a = ((r₂ - r₁ : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
          have : c - a = (c - b) - (a - b) := by ring
          rw [this, h2, h1]; push_cast; ring
        exact hpi_ang c a b hc ha hb hac.symm hab.symm hcb (r₂ - r₁) r₁ (by linarith) hr₁ hca hba
      · subst heq
        have : a = c := by linear_combination h1 - h2
        exact hac this
      · -- `c` is strictly between `b` and `a`!
        have hbc : b - c = -(r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
          have : b - c = -(c - b) := by ring
          rw [this, h2]; ring
        have hac' : a - c = ((r₁ - r₂ : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
          have : a - c = (a - b) - (c - b) := by ring
          rw [this, h1, h2]; push_cast; ring
        exact hpi_ang a c b ha hc hb hac hcb.symm hab (r₁ - r₂) r₂ (by linarith) hr₂ hac' hbc
    · exact hpi_ang a b c ha hb hc hab hcb hac r₁ r₂ hr₁ hr₂ h1 h2
  obtain ⟨r₁, hr₁, hpol1⟩ := ray_polar hu
  obtain ⟨r₂, hr₂, hpol2⟩ := ray_polar hv
  let α₁ := crossAng u + π / 2 + if sgn p u then 0 else π
  let α₂ := crossAng v + π / 2 + if sgn p v then 0 else π
  have hnot_zero_or_pi : ¬ (dphi u v = 0 ∨ dphi u v = π) := by
    intro h0pi
    have hcase : Cong2Pi α₂ α₁ ∨ Cong2Pi α₂ (α₁ + π) := by
      have hd : Cong2Pi (crossAng v - crossAng u) 0 ∨ Cong2Pi (crossAng v - crossAng u) π := by
        rcases h0pi with h0 | hpi
        · left; simpa [h0] using cong2Pi_symm (cong2Pi_dphi u v)
        · right; simpa [hpi] using cong2Pi_symm (cong2Pi_dphi u v)
      dsimp only [α₁, α₂]
      cases hsu : sgn p u <;> cases hsv : sgn p v <;> simp only [↓reduceIte, Bool.false_eq_true]
      · rcases hd with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; exact ⟨m, by linarith⟩
        · right; exact ⟨m, by linarith⟩
      · rcases hd with ⟨m, hm⟩ | ⟨m, hm⟩
        · right; exact ⟨m - 1, by push_cast; linarith⟩
        · left; exact ⟨m, by linarith⟩
      · rcases hd with ⟨m, hm⟩ | ⟨m, hm⟩
        · right; exact ⟨m, by linarith⟩
        · left; exact ⟨m + 1, by push_cast; linarith⟩
      · rcases hd with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; exact ⟨m, by linarith⟩
        · right; exact ⟨m, by linarith⟩
    have hpol2' : (other p v : ℂ) - (p : ℂ) = (r₂ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) ∨
        (other p v : ℂ) - (p : ℂ) = -(r₂ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) := by
      rcases hcase with hc | hc
      · left; rw [hpol2, cong2Pi_iff_exp_eq.mp hc]
      · right
        rw [hpol2, cong2Pi_iff_exp_eq.mp hc]
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    exact hcol (other p u : ℂ) (p : ℂ) (other p v : ℂ)
      (other p u).2 p.2 (other p v).2
      (by exact_mod_cast other_ne hu) (by exact_mod_cast other_ne hv) (by exact_mod_cast ho_ne)
      r₁ r₂ α₁ hr₁ hr₂ hpol1 hpol2'
  exact ⟨fun h => hnot_zero_or_pi (Or.inl h), fun h => hnot_zero_or_pi (Or.inr h)⟩

/-- Uniform triangle orientation: for any 3 distinct points `x, y, z ∈ S` (no angle `π`),
the three forward increments around the cycle `(x,y) → (y,z) → (z,x)` are either all in `(0, π)`
or all in `(π, 2π)`. -/
lemma triangle_uniform_orientation {S : Finset ℂ}
    (hnoPi : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → c ≠ b → a ≠ c →
      EuclideanGeometry.angle a b c < π)
    {x y z : S} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    let u₁ : V S := ⟨(x, y), hxy⟩
    let u₂ : V S := ⟨(y, z), hyz⟩
    let u₃ : V S := ⟨(z, x), hzx⟩
    (0 < dphi u₁ u₂ ∧ dphi u₁ u₂ < π ∧ 0 < dphi u₂ u₃ ∧ dphi u₂ u₃ < π ∧
      0 < dphi u₃ u₁ ∧ dphi u₃ u₁ < π) ∨
    (π < dphi u₁ u₂ ∧ π < dphi u₂ u₃ ∧ π < dphi u₃ u₁) := by
  intro u₁ u₂ u₃
  have h1 := dphi_ne_zero_ne_pi_of_lt_pi hnoPi (p := y) (u := u₁) (v := u₂) (Or.inr rfl) (Or.inl rfl)
    (fun h => hxy (congrArg (fun t : V S => t.1.1) h))
    (fun h => hzx (congrArg (fun t : V S => t.1.2) h))
  have h2 := dphi_ne_zero_ne_pi_of_lt_pi hnoPi (p := z) (u := u₂) (v := u₃) (Or.inr rfl) (Or.inl rfl)
    (fun h => hyz (congrArg (fun t : V S => t.1.1) h))
    (fun h => hxy (congrArg (fun t : V S => t.1.2) h))
  have h3 := dphi_ne_zero_ne_pi_of_lt_pi hnoPi (p := x) (u := u₃) (v := u₁) (Or.inr rfl) (Or.inl rfl)
    (fun h => hzx (congrArg (fun t : V S => t.1.1) h))
    (fun h => hyz (congrArg (fun t : V S => t.1.2) h))
  have hpos1 : 0 < dphi u₁ u₂ := lt_of_le_of_ne (dphi_nonneg _ _) (Ne.symm h1.1)
  have hpos2 : 0 < dphi u₂ u₃ := lt_of_le_of_ne (dphi_nonneg _ _) (Ne.symm h2.1)
  have hpos3 : 0 < dphi u₃ u₁ := lt_of_le_of_ne (dphi_nonneg _ _) (Ne.symm h3.1)
  have hlt1 := dphi_lt_two_pi u₁ u₂
  have hlt2 := dphi_lt_two_pi u₂ u₃
  have hlt3 := dphi_lt_two_pi u₃ u₁
  have hsum_cong : Cong2Pi (dphi u₁ u₂ + dphi u₂ u₃ + dphi u₃ u₁) 0 := by
    have c1 := cong2Pi_dphi u₁ u₂
    have c2 := cong2Pi_dphi u₂ u₃
    have c3 := cong2Pi_dphi u₃ u₁
    have csum := cong2Pi_add (cong2Pi_add c1 c2) c3
    simpa [sub_add_sub_cancel, sub_self] using csum
  obtain ⟨m, hm⟩ := hsum_cong
  rw [sub_zero] at hm
  have hm_pos : 0 < (m : ℝ) := by nlinarith [Real.pi_pos]
  have hm_lt3 : (m : ℝ) < 3 := by nlinarith [Real.pi_pos]
  have hm1 : 1 ≤ m := by exact_mod_cast hm_pos
  have hm2 : m ≤ 2 := by
    have : m < 3 := by exact_mod_cast hm_lt3
    omega
  -- Express each triangle angle via `dphi`:
  have hang_step : ∀ (a b c : S) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a),
      let w₁ : V S := ⟨(a, b), hab⟩
      let w₂ : V S := ⟨(b, c), hbc⟩
      dphi w₁ w₂ ≠ 0 → dphi w₁ w₂ ≠ π →
      EuclideanGeometry.angle (a : ℂ) (b : ℂ) (c : ℂ) =
        if dphi w₁ w₂ < π then π - dphi w₁ w₂ else dphi w₁ w₂ - π := by
    intro a b c hab hbc hca w₁ w₂ h0 hpi
    have hpos : 0 < dphi w₁ w₂ := lt_of_le_of_ne (dphi_nonneg _ _) (Ne.symm h0)
    split_ifs with hlt
    · have h := angle_eq_of_dphi_lt_pi (p := b) (u := w₁) (v := w₂) (Or.inr rfl) (Or.inl rfl) hpos hlt
      have ho1 : other b w₁ = a := by simp [other, w₁, hab]
      have ho2 : other b w₂ = c := by simp [other, w₂]
      have hs1 : sgn b w₁ = false := by simp [sgn, w₁, hab]
      have hs2 : sgn b w₂ = true := by simp [sgn, w₂]
      simpa [ho1, ho2, hs1, hs2] using h
    · have hgt : π < dphi w₁ w₂ := lt_of_le_of_ne (not_lt.mp hlt) hpi.symm
      have hsw : dphi w₂ w₁ = 2 * π - dphi w₁ w₂ := dphi_swap_of_pos hpos
      have hpos' : 0 < dphi w₂ w₁ := by linarith [dphi_lt_two_pi w₁ w₂]
      have hlt' : dphi w₂ w₁ < π := by linarith
      have h := angle_eq_of_dphi_lt_pi (p := b) (u := w₂) (v := w₁) (Or.inl rfl) (Or.inr rfl) hpos' hlt'
      have ho1 : other b w₁ = a := by simp [other, w₁, hab]
      have ho2 : other b w₂ = c := by simp [other, w₂]
      have hs1 : sgn b w₁ = false := by simp [sgn, w₁, hab]
      have hs2 : sgn b w₂ = true := by simp [sgn, w₂]
      rw [ho1, ho2, hs1, hs2, EuclideanGeometry.angle_comm] at h
      simp only [Bool.true_eq_false, ↓reduceIte] at h
      linarith
  have ha1 := hang_step x y z hxy hyz hzx h1.1 h1.2
  have ha2 := hang_step y z x hyz hzx hxy h2.1 h2.2
  have ha3 := hang_step z x y hzx hxy hyz h3.1 h3.2
  have htri : EuclideanGeometry.angle (x : ℂ) (y : ℂ) (z : ℂ) +
      EuclideanGeometry.angle (y : ℂ) (z : ℂ) (x : ℂ) +
      EuclideanGeometry.angle (z : ℂ) (x : ℂ) (y : ℂ) = π := by
    have hxzC : (x : ℂ) ≠ (z : ℂ) := by exact_mod_cast hzx.symm
    have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (y : ℂ) hxzC
    linarith [EuclideanGeometry.angle_comm (z : ℂ) (y : ℂ) (x : ℂ),
      EuclideanGeometry.angle_comm (x : ℂ) (z : ℂ) (y : ℂ),
      EuclideanGeometry.angle_comm (y : ℂ) (x : ℂ) (z : ℂ)]
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases lt_or_gt_of_ne h1.2 with c1 | c1 <;>
  rcases lt_or_gt_of_ne h2.2 with c2 | c2 <;>
  rcases lt_or_gt_of_ne h3.2 with c3 | c3
  · exact Or.inl ⟨hpos1, c1, hpos2, c2, hpos3, c3⟩
  · exfalso
    rw [if_pos c1] at ha1; rw [if_pos c2] at ha2; rw [if_neg (not_lt.mpr c3.le)] at ha3
    rcases hm_cases with rfl | rfl <;> norm_num at hm <;> linarith
  · exfalso
    rw [if_pos c1] at ha1; rw [if_neg (not_lt.mpr c2.le)] at ha2; rw [if_pos c3] at ha3
    rcases hm_cases with rfl | rfl <;> norm_num at hm <;> linarith
  · exfalso
    rw [if_pos c1] at ha1; rw [if_neg (not_lt.mpr c2.le)] at ha2; rw [if_neg (not_lt.mpr c3.le)] at ha3
    rcases hm_cases with rfl | rfl <;> norm_num at hm <;> linarith
  · exfalso
    rw [if_neg (not_lt.mpr c1.le)] at ha1; rw [if_pos c2] at ha2; rw [if_pos c3] at ha3
    rcases hm_cases with rfl | rfl <;> norm_num at hm <;> linarith
  · exfalso
    rw [if_neg (not_lt.mpr c1.le)] at ha1; rw [if_pos c2] at ha2; rw [if_neg (not_lt.mpr c3.le)] at ha3
    rcases hm_cases with rfl | rfl <;> norm_num at hm <;> linarith
  · exfalso
    rw [if_neg (not_lt.mpr c1.le)] at ha1; rw [if_neg (not_lt.mpr c2.le)] at ha2; rw [if_pos c3] at ha3
    rcases hm_cases with rfl | rfl <;> norm_num at hm <;> linarith
  · exact Or.inr ⟨c1, c2, c3⟩

end Erdos504.Crossing
