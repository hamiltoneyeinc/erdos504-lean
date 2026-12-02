import Erdos504.CrossingPotential

/-!
# Strict Erdős–Szekeres Theorem (1960) and Strict Szekeres Lower Bound (1941)

This file proves two verbatim theorems from `FormalConjectures/ErdosProblems/504.lean`:
1. `szekeres_lower_strict`: for `n ≥ 1` and `2^n < S.card`, there exist `p, q, r ∈ S`
   with `p ≠ q`, `r ≠ q`, and `(1 - 1 / n) * π < ∠ p q r`.
   (Immediate 10-line corollary of `CrossingPotential.exists_tbConfig` with `M = 2n`
   and `α = 2π / (2n + 1) < π / n`.)
2. `erdos_szekeres_strict`: for `n ≥ 3` and `S.card = 2^n`, there exist `p, q, r ∈ S`
   with `p ≠ q`, `r ≠ q`, and `(1 - 1 / n) * π < ∠ p q r`.
   (Completely self-contained proof via the `n`-arc hypercube bijection, cyclic sum of
   arc-offset inequalities `∑_b α_k(b) ≤ ∑_b α_{k+1}(b)`, and sign of `Im` on the
   `(0, 1, 2)` 3-subcube at `b* = (0, 1, 0, ..., 0)`.)
-/

open scoped Real EuclideanGeometry

namespace Erdos504

/-- **Szekeres (1941), strict lower bound:** for `n ≥ 1` and `2^n < S.card`, some triple
in `S` determines an angle strictly greater than `(1 - 1 / n) * π`. -/
theorem szekeres_lower_strict {n : ℕ} (hn : 0 < n) (S : Finset ℂ) (hcard : 2 ^ n < S.card) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ r ≠ q ∧
      (1 - 1 / (n : ℝ)) * π < EuclideanGeometry.angle p q r := by
  by_contra h
  push Not at h
  let M := 2 * n
  let α := 2 * π / (2 * (n : ℝ) + 1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) + 1 := by linarith
  have hα : 0 < α := by dsimp only [α]; positivity
  have hM : 2 ≤ M := by dsimp only [M]; omega
  have hMα : 2 * π ≤ ((M : ℝ) + 1) * α := by
    have hMcast : (M : ℝ) = 2 * (n : ℝ) := by dsimp only [M]; push_cast; ring
    rw [hMcast]; dsimp only [α]
    have : (2 * (n : ℝ) + 1) * (2 * π / (2 * (n : ℝ) + 1)) = 2 * π := by
      field_simp [hden.ne']
    linarith
  have hα_lt : α < π / (n : ℝ) := by
    dsimp only [α]
    rw [div_lt_div_iff₀ hden (by linarith)]
    nlinarith [Real.pi_pos]
  have hB : Crossing.StrictAngleBound α S := by
    intro x hx z hz y hy hxz hyz _
    have hle := h x hx z hz y hy hxz hyz
    have h1 : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
    linarith
  obtain ⟨C⟩ := Crossing.exists_tbConfig hM hα hMα hB
  have hle : S.card ≤ 2 ^ n := C.card_le_two_pow_of_even
  omega

namespace ErdosSzekeresStrict

open Crossing

/-- Angle between two nonzero complex vectors expressed in polar form `r₁ e^{i φ₁}`, `r₂ e^{i φ₂}`
with `φ₁ ≤ φ₂ ≤ φ₁ + π` equals `φ₂ - φ₁`. -/
lemma angle_of_polar_le_pi {p q r : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hp : p - q = (r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
    (hr : r - q = (r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
    (h1 : φ₁ ≤ φ₂) (h2 : φ₂ ≤ φ₁ + π) :
    EuclideanGeometry.angle p q r = φ₂ - φ₁ := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub, hp, hr]
  have hn1 : ‖(r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)‖ = r₁ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
  have hn2 : ‖(r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)‖ = r₂ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr₂.le]
  rw [hn1, hn2]
  have hs1 : (r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) =
      r₁ • Complex.exp ((φ₁ : ℂ) * Complex.I) := (Complex.real_smul).symm
  have hs2 : (r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) =
      r₂ • Complex.exp ((φ₂ : ℂ) * Complex.I) := (Complex.real_smul).symm
  rw [hs1, hs2, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hcos : @inner ℝ ℂ _ (Complex.exp ((φ₁ : ℂ) * Complex.I))
      (Complex.exp ((φ₂ : ℂ) * Complex.I)) = Real.cos (φ₂ - φ₁) := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_neg, sub_neg_eq_add]
    rw [Real.cos_sub]
  rw [hcos]
  have hcancel : r₁ * (r₂ * Real.cos (φ₂ - φ₁)) / (r₁ * r₂) = Real.cos (φ₂ - φ₁) := by
    field_simp [hr₁.ne', hr₂.ne']
  rw [hcancel, Real.arccos_cos (by linarith) (by linarith)]

/-- Angle between two nonzero complex vectors in polar form with `φ₁ + π ≤ φ₂ ≤ φ₁ + 2π`
equals `2π - (φ₂ - φ₁)`. -/
lemma angle_of_polar_ge_pi {p q r : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hp : p - q = (r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
    (hr : r - q = (r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
    (h1 : φ₁ + π ≤ φ₂) (h2 : φ₂ ≤ φ₁ + 2 * π) :
    EuclideanGeometry.angle p q r = 2 * π - (φ₂ - φ₁) := by
  have hp' : p - q = (r₁ : ℂ) * Complex.exp (((φ₁ + 2 * π : ℝ) : ℂ) * Complex.I) := by
    rw [hp, cong2Pi_iff_exp_eq.mp (show Cong2Pi φ₁ (φ₁ + 2 * π) from ⟨-1, by ring⟩)]
  rw [EuclideanGeometry.angle_comm]
  have h := angle_of_polar_le_pi hr₂ hr₁ hr hp' h2 (by linarith)
  linarith

/-- Angle between two polar vectors `φ₁, φ₂` with `|φ₂ - φ₁| ≤ π` equals `|φ₂ - φ₁|`. -/
lemma angle_of_polar_abs {p q r : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hp : p - q = (r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
    (hr : r - q = (r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
    (habs : |φ₂ - φ₁| ≤ π) :
    EuclideanGeometry.angle p q r = |φ₂ - φ₁| := by
  rcases le_total φ₁ φ₂ with hle | hle
  · rw [abs_of_nonneg (by linarith)]
    exact angle_of_polar_le_pi hr₁ hr₂ hp hr hle (by rw [abs_of_nonneg (by linarith)] at habs; linarith)
  · rw [abs_of_nonpos (by linarith), EuclideanGeometry.angle_comm]
    have h := angle_of_polar_le_pi hr₂ hr₁ hr hp hle (by rw [abs_of_nonpos (by linarith)] at habs; linarith)
    linarith

/-- Polar representation of `z ≠ 0` with angle normalized into `[θ, θ + 2π)`. -/
lemma polar_in_Ico (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ (r φ : ℝ), 0 < r ∧ θ ≤ φ ∧ φ < θ + 2 * π ∧
      z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  refine ⟨‖z‖, toIcoMod Real.two_pi_pos θ (Complex.arg z), norm_pos_iff.mpr hz,
    (toIcoMod_mem_Ico Real.two_pi_pos θ _).1, (toIcoMod_mem_Ico Real.two_pi_pos θ _).2, ?_⟩
  rw [cong2Pi_iff_exp_eq.mp (cong2Pi_toIcoMod θ (Complex.arg z))]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Existence of a generic base angle `θ` avoiding all grid translates of pairwise directions. -/
lemma exists_generic_theta (n : ℕ) (hn : 0 < n) (S : Finset ℂ) :
    ∃ θ : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ k : ℤ,
      ¬ Cong2Pi (Complex.arg (q - p)) (θ + (k : ℝ) * (π / (n : ℝ))) := by
  -- For any `p ≠ q`, there are at most `2n` residue classes of `θ mod (2π)` hitting `arg(q-p) - k π/n`.
  -- Equivalently, `θ mod (π / n)` only has to avoid the finite set `{toIcoMod (π/n) 0 (arg(q-p))}`!
  have hstep : 0 < π / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  let bad : Finset ℝ :=
    (S ×ˢ S).image (fun pq => toIcoMod hstep 0 (Complex.arg (pq.2 - pq.1)))
  -- Pick `θ` in `(0, π / n)` outside the finite set `bad`!
  have hinf : (Set.Ioo (0 : ℝ) (π / (n : ℝ))).Infinite := Set.Ioo_infinite hstep
  obtain ⟨θ, hθ_mem, hθ_not⟩ := (hinf.sdiff bad.finite_toSet).nonempty
  refine ⟨θ, ?_⟩
  intro p hp q hq hpq k ⟨m, hm⟩
  -- `arg(q - p) - θ = (2*m*n + k) * (π / n)`, so `toIcoMod hstep 0 (arg(q - p)) = θ`!
  have hdiff : Complex.arg (q - p) = θ + ((2 * m * (n : ℤ) + k : ℤ) : ℝ) * (π / (n : ℝ)) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    have : (2 * (m : ℝ) * (n : ℝ) + (k : ℝ)) * (π / (n : ℝ)) =
        (k : ℝ) * (π / (n : ℝ)) + (m : ℝ) * (2 * π) := by field_simp [hn0]; ring
    linarith
  have hmod : toIcoMod hstep 0 (Complex.arg (q - p)) = θ := by
    rw [hdiff, ← zsmul_eq_mul, toIcoMod_add_zsmul hstep 0 θ (2 * m * (n : ℤ) + k),
        (toIcoMod_eq_self hstep).mpr ⟨hθ_mem.1.le, by simpa using hθ_mem.2⟩]
  have hmem : θ ∈ bad := by
    rw [← hmod]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  exact hθ_not hmem

/-- `Im ((r * e^{i φ}) * e^{-i ψ}) = r * sin (φ - ψ)`. -/
lemma im_mul_exp_neg (r φ ψ : ℝ) :
    (((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp (-(ψ : ℂ) * Complex.I)).im =
      r * Real.sin (φ - ψ) := by
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(ψ : ℂ) * Complex.I) =
      Complex.exp (((φ - ψ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc, hexp]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

end ErdosSzekeresStrict

/-- **Erdős–Szekeres (1960), Theorem 1:** for `n ≥ 3` and any `2^n` points in `ℂ`, some
three points determine an angle strictly greater than `(1 - 1 / n) * π`. -/
theorem erdos_szekeres_strict {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ) (hcard : S.card = 2 ^ n) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ r ≠ q ∧
      (1 - 1 / (n : ℝ)) * π < EuclideanGeometry.angle p q r := by
  classical
  by_contra h
  push Not at h
  have hn_pos : 0 < n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hstep : 0 < π / (n : ℝ) := by positivity
  obtain ⟨θ, hθ_gen⟩ := ErdosSzekeresStrict.exists_generic_theta n hn_pos S
  -- Normalized angle `dir p q ∈ [θ, θ + 2π)` for `p ≠ q`.
  let dir : S → S → ℝ := fun p q => toIcoMod Real.two_pi_pos θ (Complex.arg ((q : ℂ) - (p : ℂ)))
  have hdir_lo : ∀ p q : S, θ ≤ dir p q := fun p q =>
    (toIcoMod_mem_Ico Real.two_pi_pos θ _).1
  have hdir_hi : ∀ p q : S, dir p q < θ + 2 * π := fun p q =>
    (toIcoMod_mem_Ico Real.two_pi_pos θ _).2
  have hdir_polar : ∀ {p q : S}, p ≠ q →
      ∃ r : ℝ, 0 < r ∧ (q : ℂ) - (p : ℂ) = (r : ℂ) * Complex.exp ((dir p q : ℂ) * Complex.I) := by
    intro p q hpq
    have hne : (q : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
    refine ⟨‖(q : ℂ) - (p : ℂ)‖, norm_pos_iff.mpr hne, ?_⟩
    rw [Crossing.cong2Pi_iff_exp_eq.mp (Crossing.cong2Pi_toIcoMod θ (Complex.arg ((q : ℂ) - (p : ℂ))))]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hdir_not_grid : ∀ {p q : S}, p ≠ q → ∀ k : ℤ,
      dir p q ≠ θ + (k : ℝ) * (π / (n : ℝ)) := by
    intro p q hpq k heq
    have hc : Crossing.Cong2Pi (Complex.arg ((q : ℂ) - (p : ℂ))) (dir p q) :=
      Crossing.cong2Pi_symm (Crossing.cong2Pi_toIcoMod θ _)
    rw [heq] at hc
    exact hθ_gen (p : ℂ) p.2 (q : ℂ) q.2 (by exact_mod_cast hpq) k hc
  have hdir_rev : ∀ {p q : S}, p ≠ q →
      dir q p = if dir p q < θ + π then dir p q + π else dir p q - π := by
    intro p q hpq
    have hne : (q : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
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
    have hc := Crossing.cong2Pi_iff_exp_eq.mpr hexp
    have hlo1 := hdir_lo p q; have hhi1 := hdir_hi p q
    have hlo2 := hdir_lo q p; have hhi2 := hdir_hi q p
    split_ifs with hlt
    · exact Crossing.eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
    · have hc' : Crossing.Cong2Pi (dir q p) (dir p q - π) :=
        Crossing.cong2Pi_trans hc ⟨1, by ring⟩
      exact Crossing.eq_of_cong2Pi_of_abs_lt hc' (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
  -- Define arc predicates: `InFwd k p q` means `dir p q ∈ (θ + k π/n, θ + (k+1) π/n)`.
  let InFwd : Fin n → S → S → Prop := fun k p q =>
    p ≠ q ∧ θ + (k.val : ℝ) * (π / (n : ℝ)) < dir p q ∧
      dir p q < θ + ((k.val : ℝ) + 1) * (π / (n : ℝ))
  -- No 2-path `p → q → r` in the same arc `k` (otherwise angle at `q` > `(1 - 1/n)π`!).
  have hno_path : ∀ (k : Fin n) (p q r : S), InFwd k p q → InFwd k q r → False := by
    intro k p q r ⟨hpq, h1lo, h1hi⟩ ⟨hqr, h2lo, h2hi⟩
    have hlt_pi : dir p q < θ + π := by
      have hk : ((k.val : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast k.isLt
      have : ((k.val : ℝ) + 1) * (π / (n : ℝ)) ≤ π := by
        calc ((k.val : ℝ) + 1) * (π / (n : ℝ)) ≤ (n : ℝ) * (π / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hk hstep.le
          _ = π := by field_simp [show (n : ℝ) ≠ 0 by linarith]
      linarith
    have hrev : dir q p = dir p q + π := by rw [hdir_rev hpq, if_pos hlt_pi]
    obtain ⟨r1, hr1, hp1⟩ := hdir_polar hpq.symm
    obtain ⟨r2, hr2, hp2⟩ := hdir_polar hqr
    -- Compute `∠ p q r` directly via `angle_of_polar_le_pi` / `angle_of_polar_ge_pi`!
    have hd_lt : dir q r - dir p q < π / (n : ℝ) := by linarith
    have hd_gt : -(π / (n : ℝ)) < dir q r - dir p q := by linarith
    have hstep_lt : π / (n : ℝ) < π := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    have hang_gt : (1 - 1 / (n : ℝ)) * π < EuclideanGeometry.angle (p : ℂ) (q : ℂ) (r : ℂ) := by
      by_cases hcmp : dir p q ≤ dir q r
      · have hang := ErdosSzekeresStrict.angle_of_polar_le_pi hr2 hr1 hp2 hp1
          (by rw [hrev]; linarith) (by rw [hrev]; linarith)
        rw [EuclideanGeometry.angle_comm, hang, hrev]
        have : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
        linarith
      · have hang := ErdosSzekeresStrict.angle_of_polar_ge_pi hr2 hr1 hp2 hp1
          (by rw [hrev]; linarith) (by rw [hrev]; linarith [Real.pi_pos])
        rw [EuclideanGeometry.angle_comm, hang, hrev]
        have : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
        linarith
    have hle := h (p : ℂ) p.2 (q : ℂ) q.2 (r : ℂ) r.2
      (by exact_mod_cast hpq) (by exact_mod_cast hqr.symm)
    linarith
  -- Every pair `p ≠ q` falls into `InFwd k p q` or `InFwd k q p` for a unique `k : Fin n`.
  have hpair_arc : ∀ {p q : S}, p ≠ q → ∃ k : Fin n, InFwd k p q ∨ InFwd k q p := by
    intro p q hpq
    have hnot_pi : dir p q ≠ θ + π := by
      have hgrid := hdir_not_grid hpq n
      have hne0 : (n : ℝ) ≠ 0 := by linarith
      have hmul : ((n : ℤ) : ℝ) * (π / (n : ℝ)) = π := by push_cast; field_simp [hne0]
      rwa [hmul] at hgrid
    -- Helper: if `dir x y ∈ [θ, θ + π)`, it falls in some `InFwd k x y`.
    have hlt_to_arc : ∀ {x y : S}, x ≠ y → dir x y < θ + π → ∃ k : Fin n, InFwd k x y := by
      intro x y hxy hlt
      have hnn : 0 ≤ (dir x y - θ) / (π / (n : ℝ)) :=
        div_nonneg (by linarith [hdir_lo x y]) hstep.le
      let kNat := Nat.floor ((dir x y - θ) / (π / (n : ℝ)))
      have hk_lt_n : kNat < n := by
        have hlt_n : (dir x y - θ) / (π / (n : ℝ)) < (n : ℝ) := by
          rw [div_lt_iff₀ hstep]
          have : (n : ℝ) * (π / (n : ℝ)) = π := by field_simp [show (n : ℝ) ≠ 0 by linarith]
          linarith
        exact (Nat.floor_lt hnn).mpr hlt_n
      refine ⟨⟨kNat, hk_lt_n⟩, hxy, ?_, ?_⟩
      · have hle := Nat.floor_le hnn
        have hle' : (kNat : ℝ) * (π / (n : ℝ)) ≤ dir x y - θ := (le_div_iff₀ hstep).mp hle
        have hne := hdir_not_grid hxy kNat
        have : θ + (kNat : ℝ) * (π / (n : ℝ)) ≤ dir x y := by linarith
        exact lt_of_le_of_ne this (Ne.symm (by simpa using hne))
      · have hlt' := Nat.lt_floor_add_one ((dir x y - θ) / (π / (n : ℝ)))
        have hlt'' : dir x y - θ < ((kNat : ℝ) + 1) * (π / (n : ℝ)) := (div_lt_iff₀ hstep).mp hlt'
        linarith
    rcases lt_or_gt_of_ne hnot_pi with hlt | hgt
    · obtain ⟨k, hk⟩ := hlt_to_arc hpq hlt
      exact ⟨k, Or.inl hk⟩
    · have hrev : dir q p = dir p q - π := by rw [hdir_rev hpq, if_neg (not_lt.mpr hgt.le)]
      have hlt' : dir q p < θ + π := by linarith [hdir_hi p q]
      obtain ⟨k, hk⟩ := hlt_to_arc hpq.symm hlt'
      exact ⟨k, Or.inr hk⟩
  -- Define binary code `c : S → (Fin n → Bool)`: `c p k = true` iff `∃ q, InFwd k q p`.
  let c : S → (Fin n → Bool) := fun p k => decide (∃ q : S, InFwd k q p)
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
  have hcard_eq : Fintype.card S = Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_coe, hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hc_bij : Function.Bijective c := (Fintype.bijective_iff_injective_and_card c).mpr ⟨hc_inj, hcard_eq⟩
  let e : (Fin n → Bool) ≃ S := (Equiv.ofBijective c hc_bij).symm
  have hce : ∀ b : Fin n → Bool, c (e b) = b := fun b => Equiv.apply_symm_apply (Equiv.ofBijective c hc_bij) b
  -- Bit-flip involution on `Fin n → Bool`.
  let flip : (Fin n → Bool) → Fin n → (Fin n → Bool) := fun b k j => if j = k then !b k else b j
  have hflip_self : ∀ b k, flip (flip b k) k = b := by
    intro b k; funext j; dsimp only [flip]; by_cases hjk : j = k <;> simp [hjk]
  have hflip_ne : ∀ b k, flip b k ≠ b := by
    intro b k heq
    have := congrFun heq k
    simp only [flip, ↓reduceIte] at this
    cases b k <;> simp at this
  -- Every cube edge `(b, flip b k)` lies in arc `k`, oriented from `b k = false` to `b k = true`.
  have hcube_arc : ∀ (b : Fin n → Bool) (k : Fin n),
      (b k = false → InFwd k (e b) (e (flip b k))) ∧
      (b k = true → InFwd k (e (flip b k)) (e b)) := by
    intro b k
    have hne : e b ≠ e (flip b k) := fun h => hflip_ne b k (e.injective h).symm
    obtain ⟨j, hfwd | hfwd⟩ := hpair_arc hne
    · have h1 : c (e (flip b k)) j = true := by simp only [c, decide_eq_true_eq]; exact ⟨e b, hfwd⟩
      have h0 : c (e b) j = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [c, decide_eq_true_eq] at ht
        obtain ⟨w, hw⟩ := ht
        exact hno_path j w (e b) (e (flip b k)) hw hfwd
      rw [hce] at h1 h0
      have hjk : j = k := by
        by_contra hne_jk
        have : flip b k j = b j := by simp [flip, hne_jk]
        rw [this, h0] at h1; simp at h1
      subst hjk
      exact ⟨fun _ => hfwd, fun ht => by rw [ht] at h0; simp at h0⟩
    · have h1 : c (e b) j = true := by simp only [c, decide_eq_true_eq]; exact ⟨e (flip b k), hfwd⟩
      have h0 : c (e (flip b k)) j = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [c, decide_eq_true_eq] at ht
        obtain ⟨w, hw⟩ := ht
        exact hno_path j w (e (flip b k)) (e b) hw hfwd
      rw [hce] at h1 h0
      have hjk : j = k := by
        by_contra hne_jk
        have : flip b k j = b j := by simp [flip, hne_jk]
        rw [this, h1] at h0; simp at h0
      subst hjk
      exact ⟨fun hf => by rw [hf] at h1; simp at h1, fun _ => hfwd⟩
  -- Arc offset `α b k ∈ (0, π / n)` of the undirected cube edge `{e b, e (flip b k)}`.
  let α : (Fin n → Bool) → Fin n → ℝ := fun b k =>
    (if b k = false then dir (e b) (e (flip b k)) else dir (e (flip b k)) (e b)) -
      (θ + (k.val : ℝ) * (π / (n : ℝ)))
  have hα_bounds : ∀ b k, 0 < α b k ∧ α b k < π / (n : ℝ) := by
    intro b k
    dsimp only [α]
    cases hbk : b k
    · rw [if_pos rfl]
      have hfwd := (hcube_arc b k).1 hbk
      constructor <;> linarith [hfwd.2.1, hfwd.2.2]
    · rw [if_neg (by decide)]
      have hfwd := (hcube_arc b k).2 hbk
      constructor <;> linarith [hfwd.2.1, hfwd.2.2]
  have hα_flip : ∀ b k, α (flip b k) k = α b k := by
    intro b k
    dsimp only [α]
    cases hbk : b k
    · have hfb : flip b k k = true := by simp [flip, hbk]
      rw [hfb, if_neg (by decide), if_pos rfl, hflip_self]
    · have hfb : flip b k k = false := by simp [flip, hbk]
      rw [hfb, if_pos rfl, if_neg (by decide), hflip_self]
  -- Exact polar angle of ray `e b → e (flip b k)`:
  -- `θ + k π/n + α b k` if `b k = false`, and `θ + π + k π/n + α b k` if `b k = true`.
  have hray : ∀ b k, ∃ r : ℝ, 0 < r ∧
      (e (flip b k) : ℂ) - (e b : ℂ) =
        (r : ℂ) * Complex.exp
          (((θ + (k.val : ℝ) * (π / (n : ℝ)) + α b k + if b k = false then 0 else π : ℝ) : ℂ) * Complex.I) := by
    intro b k
    have hne : e b ≠ e (flip b k) := fun h => hflip_ne b k (e.injective h).symm
    obtain ⟨r, hr, hp⟩ := hdir_polar hne
    refine ⟨r, hr, ?_⟩
    rw [hp]
    congr 2
    have hreal : dir (e b) (e (flip b k)) =
        θ + (k.val : ℝ) * (π / (n : ℝ)) + α b k + if b k = false then 0 else π := by
      cases hbk : b k
      · simp only [α, hbk, ↓reduceIte, add_zero]; ring
      · simp only [α, hbk, Bool.true_eq_false, ↓reduceIte]
        have hfwd := (hcube_arc b k).2 hbk
        have hlt_pi : dir (e (flip b k)) (e b) < θ + π := by
          have hk : ((k.val : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast k.isLt
          have : ((k.val : ℝ) + 1) * (π / (n : ℝ)) ≤ π := by
            calc ((k.val : ℝ) + 1) * (π / (n : ℝ)) ≤ (n : ℝ) * (π / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hk hstep.le
              _ = π := by field_simp [show (n : ℝ) ≠ 0 by linarith]
          linarith [hfwd.2.2]
        rw [hdir_rev hne.symm, if_pos hlt_pi]; ring
    rw [hreal]
  -- Local monotonicity: for `k.val + 1 < n` and `b k ≠ b (k+1)`, `α b k ≤ α b (k+1)`.
  have hmono_adj : ∀ (b : Fin n → Bool) (k : Fin n) (hk : k.val + 1 < n),
      b k ≠ b ⟨k.val + 1, hk⟩ → α b k ≤ α b ⟨k.val + 1, hk⟩ := by
    intro b k hk hdiff
    let k' : Fin n := ⟨k.val + 1, hk⟩
    obtain ⟨r1, hr1, hp1⟩ := hray b k
    obtain ⟨r2, hr2, hp2⟩ := hray b k'
    have h1 := hα_bounds b k
    have h2 := hα_bounds b k'
    have hne1 : (e (flip b k) : ℂ) ≠ (e b : ℂ) := by
      exact_mod_cast (fun heq => hflip_ne b k (e.injective heq))
    have hne2 : (e (flip b k') : ℂ) ≠ (e b : ℂ) := by
      exact_mod_cast (fun heq => hflip_ne b k' (e.injective heq))
    have hle := h (e (flip b k) : ℂ) (e (flip b k)).2 (e b : ℂ) (e b).2
      (e (flip b k') : ℂ) (e (flip b k')).2 hne1 hne2
    have hpi_sub : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
    have hk'_val : ((k'.val : ℝ)) * (π / (n : ℝ)) = (k.val : ℝ) * (π / (n : ℝ)) + π / (n : ℝ) := by
      dsimp only [k']; push_cast; ring
    have h3pi : π / (n : ℝ) < π / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
    cases hbk : b k <;> cases hbk' : b k'
    · exact absurd (hbk.trans hbk'.symm) hdiff
    · simp only [hbk, hbk', ↓reduceIte, Bool.true_eq_false, add_zero, hk'_val] at hp1 hp2
      by_cases hcmp : α b k ≤ α b k'
      · exact hcmp
      · exfalso
        have hang := ErdosSzekeresStrict.angle_of_polar_ge_pi hr1 hr2 hp1 hp2
          (by linarith) (by linarith)
        linarith
    · simp only [hbk, hbk', ↓reduceIte, Bool.true_eq_false, add_zero, hk'_val] at hp1 hp2
      by_cases hcmp : α b k ≤ α b k'
      · exact hcmp
      · exfalso
        rw [EuclideanGeometry.angle_comm] at hle
        have hang := ErdosSzekeresStrict.angle_of_polar_le_pi hr2 hr1 hp2 hp1
          (by linarith) (by linarith)
        linarith
    · exact absurd (hbk.trans hbk'.symm) hdiff
  -- Wrap-around monotonicity: for `b (n-1) = b 0`, `α b (n-1) ≤ α b 0`.
  have hmono_wrap : ∀ (b : Fin n → Bool),
      b ⟨n - 1, by omega⟩ = b ⟨0, hn_pos⟩ → α b ⟨n - 1, by omega⟩ ≤ α b ⟨0, hn_pos⟩ := by
    intro b hsame
    let kLast : Fin n := ⟨n - 1, by omega⟩
    let k0 : Fin n := ⟨0, hn_pos⟩
    obtain ⟨r1, hr1, hp1⟩ := hray b k0
    obtain ⟨r2, hr2, hp2⟩ := hray b kLast
    have h1 := hα_bounds b k0
    have h2 := hα_bounds b kLast
    have hne1 : (e (flip b k0) : ℂ) ≠ (e b : ℂ) := by
      exact_mod_cast (fun heq => hflip_ne b k0 (e.injective heq))
    have hne2 : (e (flip b kLast) : ℂ) ≠ (e b : ℂ) := by
      exact_mod_cast (fun heq => hflip_ne b kLast (e.injective heq))
    have hle := h (e (flip b k0) : ℂ) (e (flip b k0)).2 (e b : ℂ) (e b).2
      (e (flip b kLast) : ℂ) (e (flip b kLast)).2 hne1 hne2
    have hpi_sub : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
    have hkLast_val : ((kLast.val : ℝ)) * (π / (n : ℝ)) = π - π / (n : ℝ) := by
      dsimp only [kLast]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0]
    have h3pi : π / (n : ℝ) < π / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
    cases hb0 : b k0
    · have hbl : b kLast = false := hsame.trans hb0
      simp only [hb0, hbl, ↓reduceIte, add_zero, k0, Nat.cast_zero, zero_mul, hkLast_val] at hp1 hp2
      by_cases hcmp : α b kLast ≤ α b k0
      · exact hcmp
      · exfalso
        have hang := ErdosSzekeresStrict.angle_of_polar_le_pi hr1 hr2 hp1 hp2
          (by linarith) (by linarith)
        linarith
    · have hbl : b kLast = true := hsame.trans hb0
      simp only [hb0, hbl, Bool.true_eq_false, ↓reduceIte, k0, Nat.cast_zero, zero_mul, hkLast_val] at hp1 hp2
      by_cases hcmp : α b kLast ≤ α b k0
      · exact hcmp
      · exfalso
        have hang := ErdosSzekeresStrict.angle_of_polar_le_pi hr1 hr2 hp1 hp2
          (by linarith) (by linarith)
        linarith
  -- Sum equality around the cycle `0 → 1 → ... → n - 1 → 0`.
  let sumA : Fin n → ℝ := fun k => ∑ b : Fin n → Bool, α b k
  -- Helper: summing `α b k` over a condition that picks exactly one endpoint of each `k`-edge equals `sumA k / 2`.
  have hhalf_sum : ∀ (k : Fin n) (P : (Fin n → Bool) → Prop) [DecidablePred P],
      (∀ b, P (flip b k) ↔ ¬ P b) →
      2 * (∑ b ∈ Finset.univ.filter P, α b k) = sumA k := by
    intro k P _ hP
    have hcomp : ∑ b ∈ Finset.univ.filter (fun b => ¬ P b), α b k =
        ∑ b ∈ Finset.univ.filter P, α b k := by
      refine Finset.sum_nbij (fun b => flip b k) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact (hP b).mpr hb
      · intro a _ b _ hab
        have hfl := congrArg (fun x => flip x k) hab
        rw [hflip_self, hflip_self] at hfl
        exact hfl
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨flip b k, ?_, hflip_self b k⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun hc => ((hP b).mp hc) hb
      · intro b _; exact (hα_flip b k).symm
    have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ P (fun b => α b k)
    dsimp only [sumA]
    linarith
  have hsum_adj : ∀ (k : Fin n) (hk : k.val + 1 < n), sumA k ≤ sumA ⟨k.val + 1, hk⟩ := by
    intro k hk
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let P : (Fin n → Bool) → Prop := fun b => b k ≠ b k'
    have hPk : ∀ b, P (flip b k) ↔ ¬ P b := by
      intro b; dsimp only [P, flip]
      have hne_kk' : k' ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega
      simp only [↓reduceIte, hne_kk']
      cases b k <;> cases b k' <;> simp
    have hPk' : ∀ b, P (flip b k') ↔ ¬ P b := by
      intro b; dsimp only [P, flip]
      have hne_kk' : k ≠ k' := by intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega
      simp only [↓reduceIte, hne_kk']
      cases b k <;> cases b k' <;> simp
    have h1 := hhalf_sum k P hPk
    have h2 := hhalf_sum k' P hPk'
    have hle_sum : ∑ b ∈ Finset.univ.filter P, α b k ≤ ∑ b ∈ Finset.univ.filter P, α b k' :=
      Finset.sum_le_sum (fun b hb => hmono_adj b k hk (Finset.mem_filter.mp hb).2)
    linarith
  have hsum_wrap : sumA ⟨n - 1, by omega⟩ ≤ sumA ⟨0, hn_pos⟩ := by
    let kLast : Fin n := ⟨n - 1, by omega⟩
    let k0 : Fin n := ⟨0, hn_pos⟩
    let P : (Fin n → Bool) → Prop := fun b => b kLast = b k0
    have hne : kLast ≠ k0 := by intro h; have := congrArg Fin.val h; dsimp [kLast, k0] at this; omega
    have hP1 : ∀ b, P (flip b kLast) ↔ ¬ P b := by
      intro b; dsimp only [P, flip]
      simp only [↓reduceIte, hne.symm]
      cases b kLast <;> cases b k0 <;> simp
    have hP2 : ∀ b, P (flip b k0) ↔ ¬ P b := by
      intro b; dsimp only [P, flip]
      simp only [↓reduceIte, hne]
      cases b kLast <;> cases b k0 <;> simp
    have h1 := hhalf_sum kLast P hP1
    have h2 := hhalf_sum k0 P hP2
    have hle_sum : ∑ b ∈ Finset.univ.filter P, α b kLast ≤ ∑ b ∈ Finset.univ.filter P, α b k0 :=
      Finset.sum_le_sum (fun b hb => hmono_wrap b (Finset.mem_filter.mp hb).2)
    linarith
  have hsum_mono : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), i ≤ j →
      sumA ⟨i, hi⟩ ≤ sumA ⟨j, hj⟩ := by
    intro i j hi hj hij
    induction hij with
    | refl => exact le_refl _
    | @step m hm ih =>
      exact le_trans (ih (by omega)) (hsum_adj ⟨m, by omega⟩ hj)
  have hsum_eq : ∀ k : Fin n, sumA k = sumA ⟨0, hn_pos⟩ := by
    intro k
    have h1 := hsum_mono 0 k.val hn_pos k.isLt (Nat.zero_le _)
    have h2 := hsum_mono k.val (n - 1) k.isLt (by omega) (by omega)
    linarith [hsum_wrap]
  -- Hence EVERY local monotonicity inequality is an EXACT equality!
  have heq_adj : ∀ (b : Fin n → Bool) (k : Fin n) (hk : k.val + 1 < n),
      b k ≠ b ⟨k.val + 1, hk⟩ → α b k = α b ⟨k.val + 1, hk⟩ := by
    intro b k hk hdiff
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let P : (Fin n → Bool) → Prop := fun b => b k ≠ b k'
    have hne_kk' : k ≠ k' := by intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega
    have hPk : ∀ b, P (flip b k) ↔ ¬ P b := by
      intro b; dsimp only [P, flip]; simp only [↓reduceIte, hne_kk'.symm]
      cases b k <;> cases b k' <;> simp
    have hPk' : ∀ b, P (flip b k') ↔ ¬ P b := by
      intro b; dsimp only [P, flip]; simp only [↓reduceIte, hne_kk']
      cases b k <;> cases b k' <;> simp
    have h1 := hhalf_sum k P hPk
    have h2 := hhalf_sum k' P hPk'
    have hsEq : ∑ b ∈ Finset.univ.filter P, α b k = ∑ b ∈ Finset.univ.filter P, α b k' := by
      linarith [hsum_eq k, hsum_eq k']
    have hsub : ∑ b ∈ Finset.univ.filter P, (α b k' - α b k) = 0 := by
      rw [Finset.sum_sub_distrib, hsEq, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx =>
      sub_nonneg.mpr (hmono_adj x k hk (Finset.mem_filter.mp hx).2))).mp hsub
      b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdiff⟩)
    linarith
  -- Now evaluate at `b* = (0, 1, 0, ..., 0)` and the 3-subcube on coordinates `0, 1, 2`!
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  let k2 : Fin n := ⟨2, by omega⟩
  let bStar : Fin n → Bool := fun j => decide (j = k1)
  have hb0 : bStar k0 = false := by simp [bStar, k0, k1]
  have hb1 : bStar k1 = true := by simp [bStar]
  have hb2 : bStar k2 = false := by simp [bStar, k2, k1]
  have hα01 : α bStar k0 = α bStar k1 := heq_adj bStar k0 (by dsimp [k0]; omega) (by rw [hb0, hb1]; decide)
  have hα12 : α bStar k1 = α bStar k2 := heq_adj bStar k1 (by dsimp [k1]; omega) (by rw [hb1, hb2]; decide)
  set α0 := α bStar k0
  have hα0_lo : 0 < α0 := (hα_bounds bStar k0).1
  have hα0_hi : α0 < π / (n : ℝ) := (hα_bounds bStar k0).2
  -- Vertices `x, x0, x1, x2, w`:
  let b0 := flip bStar k0
  let b1 := flip bStar k1
  let b2 := flip bStar k2
  let bw := flip b0 k2
  have hbw_eq : bw = flip b2 k0 := by
    funext j; dsimp only [bw, b0, b2, flip]
    have hne02 : k0 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k0, k2] at this; omega
    by_cases hj2 : j = k2 <;> by_cases hj0 : j = k0
    · exact absurd (hj0.symm.trans hj2) hne02
    · subst hj2; simp [hne02.symm]
    · subst hj0; simp [hne02]
    · simp [hj2, hj0]
  -- Polar forms of `x0 - x`, `x1 - x`, `x2 - x`, `w - x0`, `w - x2`.
  obtain ⟨r0, hr0, hp_x0⟩ := hray bStar k0
  obtain ⟨r1, hr1, hp_x1⟩ := hray bStar k1
  obtain ⟨r2, hr2, hp_x2⟩ := hray bStar k2
  obtain ⟨rw0, hrw0, hp_w0⟩ := hray b0 k2
  obtain ⟨rw2, hrw2, hp_w2⟩ := hray b2 k0
  have hb0_k2 : b0 k2 = false := by simp [b0, flip, k2, k0, hb2]
  have hb2_k0 : b2 k0 = false := by simp [b2, flip, k0, k2, hb0]
  simp only [hb0, ↓reduceIte, add_zero, k0, Nat.cast_zero, zero_mul] at hp_x0
  simp only [hb1, Bool.true_eq_false, ↓reduceIte, k1, Nat.cast_one, one_mul, ← hα01] at hp_x1
  simp only [hb2, ↓reduceIte, add_zero, k2, Nat.cast_ofNat, ← hα12, ← hα01] at hp_x2
  simp only [hb0_k2, ↓reduceIte, add_zero, k2, Nat.cast_ofNat] at hp_w0
  simp only [hb2_k0, ↓reduceIte, add_zero, k0, Nat.cast_zero, zero_mul] at hp_w2
  rw [← hbw_eq] at hp_w2
  -- Show `w ≠ x` and `dir x w` lies in arc `k0` or arc `k2`!
  have hne_wx : e bStar ≠ e bw := by
    intro heq
    have h1 := congrFun (e.injective heq) k0
    have hbw0 : bw k0 = true := by
      have : k0 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k0, k2] at this; omega
      simp [bw, b0, flip, this, hb0]
    rw [hb0, hbw0] at h1; simp at h1
  obtain ⟨j, hfwd | hfwd⟩ := hpair_arc hne_wx
  · -- `InFwd j (e bStar) (e bw)`: so `bStar j = false` and `bw j = true`, forcing `j = k0` or `j = k2`!
    have hbw_j : bw j = true := by
      have : c (e bw) j = true := by simp only [c, decide_eq_true_eq]; exact ⟨e bStar, hfwd⟩
      rwa [hce] at this
    have hb_j : bStar j = false := by
      have : c (e bStar) j = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [c, decide_eq_true_eq] at ht
        obtain ⟨u, hu⟩ := ht
        exact hno_path j u (e bStar) (e bw) hu hfwd
      rwa [hce] at this
    have hj_cases : j = k0 ∨ j = k2 := by
      by_contra hneither
      push Not at hneither
      have : bw j = bStar j := by simp [bw, b0, flip, hneither.1, hneither.2]
      rw [hb_j] at this; rw [hbw_j] at this; simp at this
    obtain ⟨rw_x, hrw_x, hp_wx⟩ := hdir_polar hne_wx
    set φ := dir (e bStar) (e bw)
    have hle_ang := h (e b1 : ℂ) (e b1).2 (e bStar : ℂ) (e bStar).2 (e bw : ℂ) (e bw).2
      (by exact_mod_cast (fun heq => hflip_ne bStar k1 (e.injective heq)))
      (by exact_mod_cast hne_wx.symm)
    have hpi_sub : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
    have h3pi : 3 * (π / (n : ℝ)) ≤ π := by
      have hdiv : (3 : ℝ) * (π / (n : ℝ)) = 3 * π / (n : ℝ) := by ring
      rw [hdiv, div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    rcases hj_cases with rfl | rfl
    · -- Case 1: `φ ∈ (θ, θ + π/n)`.
      have hφ_lo : θ < φ := by simpa [k0] using hfwd.2.1
      have hφ_hi : φ < θ + π / (n : ℝ) := by simpa [k0] using hfwd.2.2
      -- Angle `∠ x1 x w ≤ π - π/n` forces `φ ≤ θ + α0`.
      have hφ_le : φ ≤ θ + α0 := by
        by_contra hgt; push Not at hgt
        have hang := ErdosSzekeresStrict.angle_of_polar_ge_pi hrw_x hr1 hp_wx hp_x1
          (by linarith) (by linarith)
        rw [EuclideanGeometry.angle_comm] at hle_ang
        linarith
      -- Check `Im((w - x) * e^{-i(θ + α0)})`: LHS ≤ 0, RHS > 0!
      have hsplit : (e bw : ℂ) - (e bStar : ℂ) =
          ((e b0 : ℂ) - (e bStar : ℂ)) + ((e bw : ℂ) - (e b0 : ℂ)) := by ring
      have him_eq : (((e bw : ℂ) - (e bStar : ℂ)) * Complex.exp (-((θ + α0 : ℝ) : ℂ) * Complex.I)).im =
          (((e b0 : ℂ) - (e bStar : ℂ)) * Complex.exp (-((θ + α0 : ℝ) : ℂ) * Complex.I)).im +
          (((e bw : ℂ) - (e b0 : ℂ)) * Complex.exp (-((θ + α0 : ℝ) : ℂ) * Complex.I)).im := by
        rw [hsplit, add_mul, Complex.add_im]
      rw [hp_wx, hp_x0, hp_w0, ErdosSzekeresStrict.im_mul_exp_neg,
          ErdosSzekeresStrict.im_mul_exp_neg, ErdosSzekeresStrict.im_mul_exp_neg] at him_eq
      have hsin0 : Real.sin (θ + α0 - (θ + α0)) = 0 := by rw [sub_self, Real.sin_zero]
      have hsin_lhs : Real.sin (φ - (θ + α0)) ≤ 0 := by
        have h1 : -π ≤ φ - (θ + α0) := by linarith
        have h2 : φ - (θ + α0) ≤ 0 := by linarith
        have hneg : 0 ≤ -(φ - (θ + α0)) ∧ -(φ - (θ + α0)) ≤ π := ⟨by linarith, by linarith⟩
        have := Real.sin_nonneg_of_nonneg_of_le_pi hneg.1 hneg.2
        rw [Real.sin_neg] at this; linarith
      have hβ := hα_bounds b0 k2
      have hsin_rhs : 0 < Real.sin (θ + 2 * (π / (n : ℝ)) + α b0 k2 - (θ + α0)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hlhs_le : rw_x * Real.sin (φ - (θ + α0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrw_x.le hsin_lhs
      have hrhs_pos : 0 < rw0 * Real.sin (θ + 2 * (π / (n : ℝ)) + α b0 k2 - (θ + α0)) :=
        mul_pos hrw0 hsin_rhs
      rw [hsin0, mul_zero, zero_add] at him_eq
      linarith
    · -- Case 2: `φ ∈ (θ + 2π/n, θ + 3π/n)`.
      have hφ_lo : θ + 2 * (π / (n : ℝ)) < φ := by simpa [k2] using hfwd.2.1
      have hφ_hi : φ < θ + 3 * (π / (n : ℝ)) := by
        have := hfwd.2.2; dsimp [k2] at this; norm_num at this; linarith
      -- Angle `∠ x1 x w ≤ π - π/n` forces `θ + 2π/n + α0 ≤ φ`.
      have hφ_ge : θ + 2 * (π / (n : ℝ)) + α0 ≤ φ := by
        by_contra hlt; push Not at hlt
        have hang := ErdosSzekeresStrict.angle_of_polar_le_pi hrw_x hr1 hp_wx hp_x1
          (by linarith) (by linarith)
        rw [EuclideanGeometry.angle_comm] at hle_ang
        linarith
      -- Check `Im((w - x) * e^{-i(θ + 2π/n + α0)})`: LHS ≥ 0, RHS < 0!
      have hsplit : (e bw : ℂ) - (e bStar : ℂ) =
          ((e b2 : ℂ) - (e bStar : ℂ)) + ((e bw : ℂ) - (e b2 : ℂ)) := by ring
      have him_eq :
          (((e bw : ℂ) - (e bStar : ℂ)) *
            Complex.exp (-((θ + 2 * (π / (n : ℝ)) + α0 : ℝ) : ℂ) * Complex.I)).im =
          (((e b2 : ℂ) - (e bStar : ℂ)) *
            Complex.exp (-((θ + 2 * (π / (n : ℝ)) + α0 : ℝ) : ℂ) * Complex.I)).im +
          (((e bw : ℂ) - (e b2 : ℂ)) *
            Complex.exp (-((θ + 2 * (π / (n : ℝ)) + α0 : ℝ) : ℂ) * Complex.I)).im := by
        rw [hsplit, add_mul, Complex.add_im]
      rw [hp_wx, hp_x2, hp_w2, ErdosSzekeresStrict.im_mul_exp_neg,
          ErdosSzekeresStrict.im_mul_exp_neg, ErdosSzekeresStrict.im_mul_exp_neg] at him_eq
      have hsin0 : Real.sin (θ + 2 * (π / (n : ℝ)) + α0 - (θ + 2 * (π / (n : ℝ)) + α0)) = 0 := by
        rw [sub_self, Real.sin_zero]
      have hsin_lhs : 0 ≤ Real.sin (φ - (θ + 2 * (π / (n : ℝ)) + α0)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hγ := hα_bounds b2 k0
      have hsin_rhs : Real.sin (θ + α b2 k0 - (θ + 2 * (π / (n : ℝ)) + α0)) < 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi
          (show 0 < -(θ + α b2 k0 - (θ + 2 * (π / (n : ℝ)) + α0)) by linarith)
          (show -(θ + α b2 k0 - (θ + 2 * (π / (n : ℝ)) + α0)) < π by linarith)
        rw [Real.sin_neg] at hpos; linarith
      have hlhs_ge : 0 ≤ rw_x * Real.sin (φ - (θ + 2 * (π / (n : ℝ)) + α0)) :=
        mul_nonneg hrw_x.le hsin_lhs
      have hrhs_neg : rw2 * Real.sin (θ + α b2 k0 - (θ + 2 * (π / (n : ℝ)) + α0)) < 0 :=
        mul_neg_of_pos_of_neg hrw2 hsin_rhs
      rw [hsin0, mul_zero, zero_add] at him_eq
      linarith
  · -- `InFwd j (e bw) (e bStar)` is impossible because `bStar j = true` and `bw j = false` never occurs!
    have hb_j : bStar j = true := by
      have : c (e bStar) j = true := by simp only [c, decide_eq_true_eq]; exact ⟨e bw, hfwd⟩
      rwa [hce] at this
    have hbw_j : bw j = false := by
      have : c (e bw) j = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [c, decide_eq_true_eq] at ht
        obtain ⟨u, hu⟩ := ht
        exact hno_path j u (e bw) (e bStar) hu hfwd
      rwa [hce] at this
    have hj1 : j = k1 := by simpa [bStar] using hb_j
    subst hj1
    have hne12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
    have hne10 : k1 ≠ k0 := by intro h; have := congrArg Fin.val h; dsimp [k1, k0] at this; omega
    have : bw k1 = true := by simp [bw, b0, flip, hne12, hne10, hb1]
    rw [this] at hbw_j; simp at hbw_j

end Erdos504
