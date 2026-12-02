import Erdos504.Defs

/-!
# Upper-Bound Constructions for Erdős #504 (Szekeres 1941 & Sendov 1995)

Self-contained perturbation proofs of:
1. `szekeres_upper`: For `t ≥ 1` and `ε > 0`, there exists `S : Finset ℂ` of card `2 ^ t`
   with all angles strictly less than `(1 - 1 / t) * π + ε`.
2. `sendov_lower_band_upper`: For `n ≥ 3` and `ε > 0`, there exists `S : Finset ℂ` of card
   `2 ^ (n - 1) + 2 ^ (n - 3)` with all angles strictly less than
   `(1 - 2 / (2 * n - 1)) * π + ε`.
-/

open Real EuclideanGeometry

namespace Erdos504

/-- Unit vector at angle `θ`. -/
noncomputable def uvec (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_uvec (θ : ℝ) : ‖uvec θ‖ = 1 := by
  simp [uvec, Complex.norm_exp_ofReal_mul_I]

lemma uvec_re (θ : ℝ) : (uvec θ).re = Real.cos θ :=
  Complex.exp_ofReal_mul_I_re θ

lemma uvec_im (θ : ℝ) : (uvec θ).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ

lemma uvec_ne_zero (θ : ℝ) : uvec θ ≠ 0 := by
  intro h; have := norm_uvec θ; rw [h, norm_zero] at this; norm_num at this

lemma uvec_add_pi (θ : ℝ) : uvec (θ + π) = -uvec θ := by
  simp only [uvec, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma uvec_sub_pi (θ : ℝ) : uvec (θ - π) = -uvec θ := by
  have h := uvec_add_pi (θ - π)
  rw [sub_add_cancel] at h
  exact neg_eq_iff_eq_neg.mp h.symm

lemma uvec_add_two_pi (θ : ℝ) : uvec (θ + 2 * π) = uvec θ := by
  rw [show θ + 2 * π = (θ + π) + π by ring, uvec_add_pi, uvec_add_pi, neg_neg]

lemma inner_uvec (θ₁ θ₂ : ℝ) : @inner ℝ ℂ _ (uvec θ₁) (uvec θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, uvec_re, uvec_im, mul_neg, sub_neg_eq_add]
  rw [Real.cos_sub]
  ring

lemma angle_uvec_le {θ₁ θ₂ φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π)
    (hcos : Real.cos φ ≤ Real.cos (θ₁ - θ₂)) :
    InnerProductGeometry.angle (uvec θ₁) (uvec θ₂) ≤ φ := by
  unfold InnerProductGeometry.angle
  rw [inner_uvec, norm_uvec, norm_uvec, mul_one, div_one]
  rw [← Real.arccos_cos hφ0 hφπ]
  exact Real.arccos_le_arccos hcos

lemma angle_uvec_le_of_dist {θ₁ θ₂ φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π)
    (hdist : |θ₁ - θ₂| ≤ φ ∨ |θ₁ - θ₂ - 2 * π| ≤ φ ∨ |θ₁ - θ₂ + 2 * π| ≤ φ) :
    InnerProductGeometry.angle (uvec θ₁) (uvec θ₂) ≤ φ := by
  apply angle_uvec_le hφ0 hφπ
  have hle_cos : ∀ x : ℝ, |x| ≤ φ → Real.cos φ ≤ Real.cos x := by
    intro x hx
    rw [← Real.cos_abs x]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, hx.trans hφπ⟩ ⟨hφ0, hφπ⟩ hx
  rcases hdist with h | h | h
  · exact hle_cos _ h
  · simpa [Real.cos_sub_two_pi] using hle_cos _ h
  · simpa [Real.cos_add_two_pi] using hle_cos _ h

/-- Perturbation lemma: for any `η > 0`, there is `δ ∈ (0, 1)` such that adding `w` with `‖w‖ ≤ δ`
to a unit vector `u` changes its direction by strictly less than `η`. -/
lemma exists_perturb_delta {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ u w : ℂ, ‖u‖ = 1 → ‖w‖ ≤ δ →
        InnerProductGeometry.angle (u + w) u < η := by
  let φ := min (η / 2) (π / 2)
  have hφ_pos : 0 < φ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hφ_lt_η : φ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hφ_le_pi : φ ≤ π := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos φ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hφ_pos.le, hφ_le_pi⟩ hφ_pos
  let δ := min ((1 - Real.cos φ) / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨δ, hδ_pos, hδ_lt1, fun u w hu hw => ?_⟩
  have hδ_le1 : δ ≤ (1 - Real.cos φ) / 2 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hnorm_ge : 1 - δ ≤ ‖u + w‖ := by
    have h1 : ‖u‖ ≤ ‖u + w‖ + ‖w‖ := by
      calc ‖u‖ = ‖(u + w) - w‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖u + w‖ + ‖w‖ := norm_sub_le (u + w) w
    linarith
  have hnorm_pos : 0 < ‖u + w‖ := by linarith
  have hnorm_le : ‖u + w‖ ≤ 1 + δ := by
    calc ‖u + w‖ ≤ ‖u‖ + ‖w‖ := norm_add_le u w
      _ ≤ 1 + δ := by linarith
  have hinn_ge : 1 - δ ≤ @inner ℝ ℂ _ (u + w) u := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hu, one_pow]
    have hcs : |@inner ℝ ℂ _ w u| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
    rw [hu, mul_one] at hcs
    have hneg := (abs_le.mp hcs).1
    linarith
  have hratio : Real.cos φ ≤ @inner ℝ ℂ _ (u + w) u / (‖u + w‖ * ‖u‖) := by
    rw [hu, mul_one, le_div_iff₀ hnorm_pos]
    have hcos_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, min_le_right _ _⟩
    have h1 : Real.cos φ * ‖u + w‖ ≤ Real.cos φ * (1 + δ) :=
      mul_le_mul_of_nonneg_left hnorm_le hcos_nn
    nlinarith
  have hang_le : InnerProductGeometry.angle (u + w) u ≤ φ := by
    unfold InnerProductGeometry.angle
    rw [← Real.arccos_cos hφ_pos.le hφ_le_pi]
    exact Real.arccos_le_arccos hratio
  exact lt_of_le_of_lt hang_le hφ_lt_η

/-- Scaling by a positive real preserves `InnerProductGeometry.angle`. -/
lemma angle_smul_left {r : ℝ} (hr : 0 < r) (x y : ℂ) :
    InnerProductGeometry.angle ((r : ℂ) * x) y = InnerProductGeometry.angle x y := by
  have h : (r : ℂ) * x = r • x := (Complex.real_smul).symm
  rw [h, InnerProductGeometry.angle_smul_left_of_pos x y hr]

lemma angle_smul_right {r : ℝ} (hr : 0 < r) (x y : ℂ) :
    InnerProductGeometry.angle x ((r : ℂ) * y) = InnerProductGeometry.angle x y := by
  have h : (r : ℂ) * y = r • y := (Complex.real_smul).symm
  rw [h, InnerProductGeometry.angle_smul_right_of_pos x y hr]

/-- Triangle inequality for Euclidean angle at `q` using nominal directions `u₁, u₂`. -/
lemma angle_le_of_approx {p q r u₁ u₂ : ℂ} {φ η : ℝ}
    (h1 : InnerProductGeometry.angle (p - q) u₁ < η)
    (h2 : InnerProductGeometry.angle (r - q) u₂ < η)
    (hnom : InnerProductGeometry.angle u₁ u₂ ≤ φ) :
    EuclideanGeometry.angle p q r < φ + 2 * η := by
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  have htr1 := InnerProductGeometry.angle_le_angle_add_angle (p - q) u₁ (r - q)
  have htr2 := InnerProductGeometry.angle_le_angle_add_angle u₁ u₂ (r - q)
  rw [InnerProductGeometry.angle_comm u₂ (r - q)] at htr2
  linarith

/-- Geometric sum upper bound: `∑_{m < k} ρ^m ≤ 1 / (1 - ρ)` for `0 < ρ < 1`. -/
lemma geom_sum_le_inv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, ρ ^ m ≤ 1 / (1 - ρ) := by
  rw [geom_sum_eq hρ1.ne]
  have hden : 0 < 1 - ρ := by linarith
  have hne1 : ρ - 1 ≠ 0 := by linarith
  have hne2 : 1 - ρ ≠ 0 := by linarith
  have heq : (ρ ^ k - 1) / (ρ - 1) = (1 - ρ ^ k) / (1 - ρ) := by
    field_simp [hne1, hne2]; ring
  rw [heq, div_le_div_iff_of_pos_right hden]
  have : 0 ≤ ρ ^ k := by positivity
  linarith

/-- Geometric-series tail bound for a multi-scale cluster `∑_{j < k} bit(j) * ρ^j * uvec(θ j)`. -/
lemma cluster_diff_approx {k : ℕ} (θ : Fin k → ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f g : Fin k → Bool} (hfg : f ≠ g) :
    ∃ (j₀ : Fin k) (s : ℝ) (w : ℂ),
      (s = if g j₀ then -1 else 1) ∧
      ‖w‖ ≤ ρ / (1 - ρ) ∧
      (∑ j : Fin k, (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)) -
      (∑ j : Fin k, (if g j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)) =
      (ρ ^ j₀.val : ℂ) * ((s : ℂ) * uvec (θ j₀) + w) := by
  classical
  have hex : ∃ j : Fin k, f j ≠ g j := by
    by_contra h; push Not at h; exact hfg (funext h)
  let Sdiff : Finset (Fin k) := Finset.univ.filter (fun j => f j ≠ g j)
  have hSne : Sdiff.Nonempty := by
    obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [Sdiff, hj]⟩
  let j₀ := Sdiff.min' hSne
  have hj₀_mem : j₀ ∈ Sdiff := Finset.min'_mem Sdiff hSne
  have hj₀_ne : f j₀ ≠ g j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_min : ∀ j : Fin k, j < j₀ → f j = g j := by
    intro j hj
    by_contra hne
    have hmem : j ∈ Sdiff := by simp [Sdiff, hne]
    exact not_le_of_gt hj (Finset.min'_le Sdiff j hmem)
  let s : ℝ := if g j₀ then -1 else 1
  let d : Fin k → ℂ := fun j =>
    ((if f j then (1 : ℂ) else 0) - (if g j then (1 : ℂ) else 0)) * (ρ : ℂ) ^ j.val * uvec (θ j)
  have hsub :
      (∑ j : Fin k, (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)) -
      (∑ j : Fin k, (if g j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)) =
      ∑ j : Fin k, d j := by
    rw [← Finset.sum_sub_distrib]
    congr 1; ext j; dsimp only [d]; ring
  have hd_lt : ∀ j : Fin k, j < j₀ → d j = 0 := by
    intro j hj; simp [d, hj₀_min j hj]
  have hd_eq : d j₀ = (ρ ^ j₀.val : ℂ) * ((s : ℂ) * uvec (θ j₀)) := by
    dsimp only [d, s]
    cases hgj : g j₀ <;> cases hfj : f j₀
    · exact absurd (hfj.trans hgj.symm) hj₀_ne
    · simp
    · simp
    · exact absurd (hfj.trans hgj.symm) hj₀_ne
  let Ttail : Finset (Fin k) := Finset.univ.filter (fun j => j₀ < j)
  let w : ℂ := ∑ j ∈ Ttail,
    ((if f j then (1 : ℂ) else 0) - (if g j then (1 : ℂ) else 0)) *
      (ρ : ℂ) ^ (j.val - j₀.val) * uvec (θ j)
  have hsum_split : ∑ j : Fin k, d j = d j₀ + ∑ j ∈ Ttail, d j := by
    have hunion : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        j ∉ insert j₀ Ttail → d j = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Ttail, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hj
      exact hd_lt j (lt_of_le_of_ne hj.2 hj.1)
    rw [← Finset.sum_subset (Finset.subset_univ (insert j₀ Ttail)) hunion,
        Finset.sum_insert (by simp [Ttail])]
  have htail_eq : ∑ j ∈ Ttail, d j = (ρ ^ j₀.val : ℂ) * w := by
    dsimp only [w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjgt : j₀.val < j.val := (Finset.mem_filter.mp hj).2
    have hpow : (ρ : ℂ) ^ j.val = (ρ : ℂ) ^ j₀.val * (ρ : ℂ) ^ (j.val - j₀.val) := by
      rw [← pow_add, Nat.add_sub_of_le hjgt.le]
    dsimp only [d]
    rw [hpow]
    ring
  have hw_norm : ‖w‖ ≤ ρ / (1 - ρ) := by
    calc ‖w‖ ≤ ∑ j ∈ Ttail,
            ‖((if f j then (1 : ℂ) else 0) - (if g j then (1 : ℂ) else 0)) *
              (ρ : ℂ) ^ (j.val - j₀.val) * uvec (θ j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Ttail, ρ ^ (j.val - j₀.val) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, norm_uvec, mul_one, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hρ0.le]
            have hcoef : ‖(if f j then (1 : ℂ) else 0) - (if g j then (1 : ℂ) else 0)‖ ≤ 1 := by
              cases f j <;> cases g j <;> simp
            calc _ ≤ 1 * ρ ^ (j.val - j₀.val) :=
                  mul_le_mul_of_nonneg_right hcoef (by positivity)
              _ = ρ ^ (j.val - j₀.val) := one_mul _
      _ ≤ ∑ m ∈ Finset.Ico 1 (k + 1), ρ ^ m := by
            have hinj : Set.InjOn (fun j : Fin k => j.val - j₀.val) Ttail := by
              intro a ha b hb hab
              dsimp only at hab
              have ha' : j₀.val < a.val := (Finset.mem_filter.mp ha).2
              have hb' : j₀.val < b.val := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega)
            have himg : Finset.image (fun j : Fin k => j.val - j₀.val) Ttail ⊆ Finset.Ico 1 (k + 1) := by
              intro m hm
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
              have hjgt : j₀.val < j.val := (Finset.mem_filter.mp hj).2
              have hjlt := j.isLt
              rw [Finset.mem_Ico]
              exact ⟨by omega, by omega⟩
            rw [← Finset.sum_image (f := fun m => ρ ^ m) hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      _ = ρ * ∑ m ∈ Finset.range k, ρ ^ m := by
            rw [Finset.mul_sum]
            symm
            refine Finset.sum_bij (fun m _ => m + 1)
              (fun m hm => by rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega)
              (fun _ _ _ _ h => by omega)
              (fun m hm => by
                rw [Finset.mem_Ico] at hm
                exact ⟨m - 1, by rw [Finset.mem_range]; omega, by omega⟩)
              (fun m _ => by rw [pow_succ'])
      _ ≤ ρ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left (geom_sum_le_inv hρ0 hρ1 k) hρ0.le
      _ = ρ / (1 - ρ) := by ring
  refine ⟨j₀, s, w, rfl, hw_norm, ?_⟩
  rw [hsub, hsum_split, hd_eq, htail_eq, ← mul_add]

/-- **Szekeres (1941), upper-bound construction.**
For every `t ≥ 1` and `ε > 0`, there is a `2 ^ t`-point planar set with all angles
strictly below `(1 - 1 / t) * π + ε`. -/
theorem szekeres_upper {t : ℕ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ, S.card = 2 ^ t ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → r ≠ q →
        EuclideanGeometry.angle p q r < (1 - 1 / (t : ℝ)) * π + ε := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_perturb_delta (η := ε / 2) (by linarith)
  let ρ : ℝ := δ / (1 + δ)
  have hρ0 : 0 < ρ := div_pos hδ0 (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hρ_bound : ρ / (1 - ρ) ≤ δ := by
    have h1 : 1 - ρ = 1 / (1 + δ) := by dsimp only [ρ]; field_simp; ring
    rw [h1]; dsimp only [ρ]; field_simp; rfl
  let θ : Fin t → ℝ := fun j => (j.val : ℝ) * (π / (t : ℝ))
  let P : (Fin t → Bool) → ℂ := fun f =>
    ∑ j : Fin t, (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)
  have hPinj : Function.Injective P := by
    intro f g hfg
    by_contra hne
    obtain ⟨j₀, s, w, hs, hw, hdiff⟩ := cluster_diff_approx θ hρ0 hρ1 hne
    have hdiff' : P f - P g = (ρ ^ j₀.val : ℂ) * ((s : ℂ) * uvec (θ j₀) + w) := hdiff
    rw [hfg, sub_self] at hdiff'
    have hpow_ne : (ρ ^ j₀.val : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hρ0 j₀.val).ne'
    have hzero : (s : ℂ) * uvec (θ j₀) + w = 0 :=
      (mul_eq_zero.mp hdiff'.symm).resolve_left hpow_ne
    have hu_norm : ‖(s : ℂ) * uvec (θ j₀)‖ = 1 := by
      rw [norm_mul, norm_uvec, mul_one, Complex.norm_real]
      subst hs; cases g j₀ <;> simp
    have hwn : ‖w‖ < 1 := lt_of_le_of_lt (hw.trans hρ_bound) hδ1
    have hnorm_w : ‖w‖ = 1 := by
      have : w = -((s : ℂ) * uvec (θ j₀)) := eq_neg_of_add_eq_zero_right hzero
      rw [this, norm_neg, hu_norm]
    linarith
  refine ⟨Finset.univ.image P, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  · intro p hp q hq r hr hpq hrq
    obtain ⟨fp, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨fq, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨fr, -, rfl⟩ := Finset.mem_image.mp hr
    have hfpq : fp ≠ fq := fun h => hpq (congrArg P h)
    have hfrq : fr ≠ fq := fun h => hrq (congrArg P h)
    obtain ⟨j₁, s₁, w₁, hs₁, hw₁, hd₁⟩ := cluster_diff_approx θ hρ0 hρ1 hfpq
    obtain ⟨j₂, s₂, w₂, hs₂, hw₂, hd₂⟩ := cluster_diff_approx θ hρ0 hρ1 hfrq
    let u₁ : ℂ := (s₁ : ℂ) * uvec (θ j₁)
    let u₂ : ℂ := (s₂ : ℂ) * uvec (θ j₂)
    have hu₁_norm : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_mul, norm_uvec, mul_one, Complex.norm_real]
      subst hs₁; cases fq j₁ <;> simp
    have hu₂_norm : ‖u₂‖ = 1 := by
      dsimp only [u₂]; rw [norm_mul, norm_uvec, mul_one, Complex.norm_real]
      subst hs₂; cases fq j₂ <;> simp
    have ha1 : InnerProductGeometry.angle (P fp - P fq) u₁ < ε / 2 := by
      have hd₁' : P fp - P fq = (ρ ^ j₁.val : ℂ) * (u₁ + w₁) := hd₁
      rw [hd₁']
      have hcast : (ρ ^ j₁.val : ℂ) = ((ρ ^ j₁.val : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, angle_smul_left (pow_pos hρ0 j₁.val)]
      exact hδ u₁ w₁ hu₁_norm (hw₁.trans hρ_bound)
    have ha2 : InnerProductGeometry.angle (P fr - P fq) u₂ < ε / 2 := by
      have hd₂' : P fr - P fq = (ρ ^ j₂.val : ℂ) * (u₂ + w₂) := hd₂
      rw [hd₂']
      have hcast : (ρ ^ j₂.val : ℂ) = ((ρ ^ j₂.val : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, angle_smul_left (pow_pos hρ0 j₂.val)]
      exact hδ u₂ w₂ hu₂_norm (hw₂.trans hρ_bound)
    have hnom : InnerProductGeometry.angle u₁ u₂ ≤ (1 - 1 / (t : ℝ)) * π := by
      have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have hφ0 : 0 ≤ (1 - 1 / (t : ℝ)) * π := by
        have h1 : (1 : ℝ) / (t : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ht) htR.le
        nlinarith [Real.pi_pos]
      have hφπ : (1 - 1 / (t : ℝ)) * π ≤ π := by
        have h1 : 0 < (1 : ℝ) / (t : ℝ) := by positivity
        nlinarith [Real.pi_pos]
      let φ₁ : ℝ := θ j₁ + if fq j₁ then π else 0
      let φ₂ : ℝ := θ j₂ + if fq j₂ then π else 0
      have hu1_eq : u₁ = uvec φ₁ := by
        dsimp only [u₁, φ₁]; subst hs₁
        cases fq j₁ <;> simp [uvec_add_pi]
      have hu2_eq : u₂ = uvec φ₂ := by
        dsimp only [u₂, φ₂]; subst hs₂
        cases fq j₂ <;> simp [uvec_add_pi]
      rw [hu1_eq, hu2_eq]
      let k₁ : ℤ := (j₁.val : ℤ) + if fq j₁ then (t : ℤ) else 0
      let k₂ : ℤ := (j₂.val : ℤ) + if fq j₂ then (t : ℤ) else 0
      have hφ_sub : φ₁ - φ₂ = ((k₁ - k₂ : ℤ) : ℝ) * (π / (t : ℝ)) := by
        dsimp only [φ₁, φ₂, θ, k₁, k₂]
        have hne : (t : ℝ) ≠ 0 := htR.ne'
        cases fq j₁ <;> cases fq j₂ <;> simp <;> field_simp [hne]
      have hne_t : k₁ - k₂ ≠ (t : ℤ) := by
        intro h
        have hj : j₁.val = j₂.val := by
          dsimp only [k₁, k₂] at h
          cases fq j₁ <;> cases fq j₂ <;> omega
        have heq : j₁ = j₂ := Fin.ext hj
        subst heq
        dsimp only [k₁, k₂] at h
        omega
      have hne_nt : k₁ - k₂ ≠ -(t : ℤ) := by
        intro h
        have hj : j₁.val = j₂.val := by
          dsimp only [k₁, k₂] at h
          cases fq j₁ <;> cases fq j₂ <;> omega
        have heq : j₁ = j₂ := Fin.ext hj
        subst heq
        dsimp only [k₁, k₂] at h
        omega
      have hkb : -(2 * (t : ℤ) - 1) ≤ k₁ - k₂ ∧ k₁ - k₂ ≤ 2 * (t : ℤ) - 1 := by
        dsimp only [k₁, k₂]
        have h1 := j₁.isLt; have h2 := j₂.isLt
        cases fq j₁ <;> cases fq j₂ <;> omega
      apply angle_uvec_le_of_dist hφ0 hφπ
      have hscale : (1 - 1 / (t : ℝ)) * π = (((t : ℤ) - 1 : ℤ) : ℝ) * (π / (t : ℝ)) := by
        push_cast; field_simp
      have hpi_t_pos : 0 < π / (t : ℝ) := div_pos Real.pi_pos htR
      by_cases hmid : |(k₁ - k₂ : ℤ)| ≤ (t : ℤ) - 1
      · left
        rw [hφ_sub, abs_mul, abs_of_pos hpi_t_pos, hscale]
        have hmidR : |((k₁ - k₂ : ℤ) : ℝ)| ≤ (((t : ℤ) - 1 : ℤ) : ℝ) := by
          exact_mod_cast hmid
        exact mul_le_mul_of_nonneg_right hmidR hpi_t_pos.le
      · by_cases hpos : (t : ℤ) + 1 ≤ k₁ - k₂
        · right; left
          have hd : φ₁ - φ₂ - 2 * π = (((k₁ - k₂) - 2 * (t : ℤ) : ℤ) : ℝ) * (π / (t : ℝ)) := by
            rw [hφ_sub]; push_cast; field_simp
          rw [hd, abs_mul, abs_of_pos hpi_t_pos, hscale]
          have hbound : |(k₁ - k₂) - 2 * (t : ℤ)| ≤ (t : ℤ) - 1 := by rw [abs_le]; omega
          have hboundR : |(((k₁ - k₂) - 2 * (t : ℤ) : ℤ) : ℝ)| ≤ (((t : ℤ) - 1 : ℤ) : ℝ) := by
            exact_mod_cast hbound
          exact mul_le_mul_of_nonneg_right hboundR hpi_t_pos.le
        · right; right
          have hneg : k₁ - k₂ ≤ -((t : ℤ) + 1) := by
            rw [abs_le] at hmid; omega
          have hd : φ₁ - φ₂ + 2 * π = (((k₁ - k₂) + 2 * (t : ℤ) : ℤ) : ℝ) * (π / (t : ℝ)) := by
            rw [hφ_sub]; push_cast; field_simp
          rw [hd, abs_mul, abs_of_pos hpi_t_pos, hscale]
          have hbound : |(k₁ - k₂) + 2 * (t : ℤ)| ≤ (t : ℤ) - 1 := by rw [abs_le]; omega
          have hboundR : |(((k₁ - k₂) + 2 * (t : ℤ) : ℤ) : ℝ)| ≤ (((t : ℤ) - 1 : ℤ) : ℝ) := by
            exact_mod_cast hbound
          exact mul_le_mul_of_nonneg_right hboundR hpi_t_pos.le
    have := angle_le_of_approx ha1 ha2 hnom
    linarith

/-- **Sendov (1995), three-cluster upper-bound construction.**
For every `n ≥ 3` and `ε > 0`, there is a `(2 ^ (n - 1) + 2 ^ (n - 3))`-point planar set
with all angles strictly below `(1 - 2 / (2 * n - 1)) * π + ε`. -/
theorem sendov_lower_band_upper {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ, S.card = 2 ^ (n - 1) + 2 ^ (n - 3) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → r ≠ q →
        EuclideanGeometry.angle p q r < (1 - 2 / (2 * (n : ℝ) - 1)) * π + ε := by
  let M : ℕ := 2 * n - 1
  have hM5 : 5 ≤ M := by omega
  have hMR : (M : ℝ) = 2 * (n : ℝ) - 1 := by
    dsimp only [M]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let η : ℝ := π / (M : ℝ)
  have hη_pos : 0 < η := div_pos Real.pi_pos hM_pos
  have hη_lt : η < π / 4 := by
    dsimp only [η]
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]
    have hM5R : (5 : ℝ) ≤ M := by exact_mod_cast hM5
    nlinarith [Real.pi_pos]
  have hcosη_pos : 0 < Real.cos η :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let cLen : ℝ := 1 / (2 * Real.cos η)
  have hcLen_pos : 0 < cLen := div_pos zero_lt_one (by linarith)
  let baseA : ℂ := 0
  let baseB : ℂ := 1
  let baseC : ℂ := (cLen : ℂ) * uvec η
  have hBA : baseB - baseA = (1 : ℂ) * uvec 0 := by simp [baseA, baseB, uvec]
  have hCA : baseC - baseA = (cLen : ℂ) * uvec η := by simp [baseA, baseC]
  have hCB : baseC - baseB = (cLen : ℂ) * uvec (π - η) := by
    dsimp only [baseC, baseB, cLen]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, uvec_re, uvec_im, zero_mul, sub_zero, Real.cos_pi_sub]
      have hne : Real.cos η ≠ 0 := hcosη_pos.ne'
      field_simp [hne]; ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_im, uvec_re, uvec_im, zero_mul, add_zero, sub_zero, Real.sin_pi_sub]
  have hminDist : 0 < min (1 : ℝ) cLen := lt_min zero_lt_one hcLen_pos
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_perturb_delta (η := ε / 2) (by linarith)
  let δ' := min δ (δ * min (1 : ℝ) cLen / 4)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by positivity)
  have hδ'1 : δ' < 1 := lt_of_le_of_lt (min_le_left _ _) hδ1
  let ρ : ℝ := δ' / (1 + δ')
  have hρ0 : 0 < ρ := div_pos hδ'0 (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hρ_bound : ρ / (1 - ρ) ≤ δ' := by
    have h1 : 1 - ρ = 1 / (1 + δ') := by dsimp only [ρ]; field_simp; ring
    rw [h1]; dsimp only [ρ]; field_simp; rfl
  let θA : Fin (n - 2) → ℝ := fun j => ((3 + 2 * j.val : ℕ) : ℝ) * η
  let θB : Fin (n - 2) → ℝ := fun j => ((2 + 2 * j.val : ℕ) : ℝ) * η
  let θC : Fin (n - 3) → ℝ := fun j => ((3 + 2 * j.val : ℕ) : ℝ) * η
  let offA : (Fin (n - 2) → Bool) → ℂ := fun f =>
    (ρ : ℂ) * ∑ j : Fin (n - 2), (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θA j)
  let offB : (Fin (n - 2) → Bool) → ℂ := fun f =>
    (ρ : ℂ) * ∑ j : Fin (n - 2), (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θB j)
  let offC : (Fin (n - 3) → Bool) → ℂ := fun f =>
    (ρ : ℂ) * ∑ j : Fin (n - 3), (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θC j)
  have hoff_norm : ∀ {k : ℕ} (θ : Fin k → ℝ) (f : Fin k → Bool),
      ‖(ρ : ℂ) * ∑ j : Fin k, (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)‖ ≤ δ' := by
    intro k θ f
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hsum : ‖∑ j : Fin k, (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)‖ ≤
        1 / (1 - ρ) := by
      calc _ ≤ ∑ j : Fin k, ‖(if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin k, ρ ^ j.val := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, norm_uvec, mul_one, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hρ0.le]
            have hc : ‖if f j then (1 : ℂ) else 0‖ ≤ 1 := by cases f j <;> simp
            calc _ ≤ 1 * ρ ^ j.val := mul_le_mul_of_nonneg_right hc (by positivity)
              _ = ρ ^ j.val := one_mul _
        _ = ∑ m ∈ Finset.range k, ρ ^ m := by
            rw [Fin.sum_univ_eq_sum_range (fun m => ρ ^ m)]
        _ ≤ 1 / (1 - ρ) := geom_sum_le_inv hρ0 hρ1 k
    calc ρ * ‖_‖ ≤ ρ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hsum hρ0.le
      _ = ρ / (1 - ρ) := by ring
      _ ≤ δ' := hρ_bound
  let Idx := (Fin (n - 2) → Bool) ⊕ (Fin (n - 2) → Bool) ⊕ (Fin (n - 3) → Bool)
  let P : Idx → ℂ
    | Sum.inl f => baseA + offA f
    | Sum.inr (Sum.inl f) => baseB + offB f
    | Sum.inr (Sum.inr f) => baseC + offC f
  let Adm (y : Idx) (k : ℤ) : Prop :=
    0 ≤ k ∧ k < 2 * (M : ℤ) ∧
    match y with
    | Sum.inl f =>
        k = 0 ∨ k = 1 ∨
        ∃ j : Fin (n - 2), k = (3 + 2 * (j.val : ℤ)) + if f j then (M : ℤ) else 0
    | Sum.inr (Sum.inl f) =>
        k = (M : ℤ) ∨ k = (M : ℤ) - 1 ∨
        ∃ j : Fin (n - 2), k = (2 + 2 * (j.val : ℤ)) + if f j then (M : ℤ) else 0
    | Sum.inr (Sum.inr f) =>
        k = (M : ℤ) + 1 ∨ k = 2 * (M : ℤ) - 1 ∨
        ∃ j : Fin (n - 3), k = (3 + 2 * (j.val : ℤ)) + if f j then (M : ℤ) else 0
  have hcross_approx : ∀ {b₁ b₂ o₁ o₂ : ℂ} {L : ℝ} {φ : ℝ},
      min (1 : ℝ) cLen ≤ L →
      b₁ - b₂ = (L : ℂ) * uvec φ →
      ‖o₁‖ ≤ δ' → ‖o₂‖ ≤ δ' →
      (b₁ + o₁) ≠ (b₂ + o₂) ∧ InnerProductGeometry.angle ((b₁ + o₁) - (b₂ + o₂)) (uvec φ) < ε / 2 := by
    intro b₁ b₂ o₁ o₂ L φ hL hb ho1 ho2
    have hLpos : 0 < L := lt_of_lt_of_le hminDist hL
    have heq : (b₁ + o₁) - (b₂ + o₂) = (L : ℂ) * (uvec φ + (L : ℂ)⁻¹ * (o₁ - o₂)) := by
      have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
      calc (b₁ + o₁) - (b₂ + o₂) = (b₁ - b₂) + (o₁ - o₂) := by ring
        _ = (L : ℂ) * uvec φ + (L : ℂ) * ((L : ℂ)⁻¹ * (o₁ - o₂)) := by
            rw [hb, mul_inv_cancel_left₀ hLne]
        _ = _ := by ring
    have hw_norm : ‖(L : ℂ)⁻¹ * (o₁ - o₂)‖ ≤ δ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
      have ho12 : ‖o₁ - o₂‖ ≤ 2 * δ' := by
        calc ‖o₁ - o₂‖ ≤ ‖o₁‖ + ‖o₂‖ := norm_sub_le o₁ o₂
          _ ≤ δ' + δ' := add_le_add ho1 ho2
          _ = 2 * δ' := by ring
      have hδ'_le : δ' ≤ δ * min (1 : ℝ) cLen / 4 := min_le_right _ _
      have hnum : ‖o₁ - o₂‖ ≤ δ * L := by
        have : 2 * δ' ≤ δ * min (1 : ℝ) cLen / 2 := by linarith
        nlinarith [hδ0, hL]
      rw [inv_mul_eq_div, div_le_iff₀ hLpos]
      exact hnum
    constructor
    · intro hEq
      have h0 : (L : ℂ) * (uvec φ + (L : ℂ)⁻¹ * (o₁ - o₂)) = 0 := by
        rw [← heq, hEq, sub_self]
      have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
      have huw : uvec φ + (L : ℂ)⁻¹ * (o₁ - o₂) = 0 := (mul_eq_zero.mp h0).resolve_left hLne
      have h1 : ‖(L : ℂ)⁻¹ * (o₁ - o₂)‖ = 1 := by
        have : (L : ℂ)⁻¹ * (o₁ - o₂) = -uvec φ := eq_neg_of_add_eq_zero_right huw
        rw [this, norm_neg, norm_uvec]
      linarith
    · rw [heq, angle_smul_left hLpos]
      exact hδ (uvec φ) _ (norm_uvec φ) hw_norm
  have hsame_approx : ∀ {k : ℕ} (θ : Fin k → ℝ) (base : ℂ) {f g : Fin k → Bool} (hfg : f ≠ g),
      let off := fun h : Fin k → Bool =>
        (ρ : ℂ) * ∑ j : Fin k, (if h j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)
      (base + off f) ≠ (base + off g) ∧
      ∃ j₀ : Fin k,
        InnerProductGeometry.angle ((base + off f) - (base + off g))
          (uvec (θ j₀ + if g j₀ then π else 0)) < ε / 2 := by
    intro k θ base f g hfg off
    obtain ⟨j₀, s, w, hs, hw, hd⟩ := cluster_diff_approx θ hρ0 hρ1 hfg
    let Sf := ∑ j : Fin k, (if f j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)
    let Sg := ∑ j : Fin k, (if g j then (1 : ℂ) else 0) * (ρ : ℂ) ^ j.val * uvec (θ j)
    have hd' : Sf - Sg = (ρ ^ j₀.val : ℂ) * ((s : ℂ) * uvec (θ j₀) + w) := hd
    have hdiff : (base + off f) - (base + off g) =
        ((ρ * ρ ^ j₀.val : ℝ) : ℂ) * ((s : ℂ) * uvec (θ j₀) + w) := by
      change (base + (ρ : ℂ) * Sf) - (base + (ρ : ℂ) * Sg) = _
      calc (base + (ρ : ℂ) * Sf) - (base + (ρ : ℂ) * Sg) = (ρ : ℂ) * (Sf - Sg) := by ring
        _ = (ρ : ℂ) * ((ρ ^ j₀.val : ℂ) * ((s : ℂ) * uvec (θ j₀) + w)) := by rw [hd']
        _ = ((ρ * ρ ^ j₀.val : ℝ) : ℂ) * ((s : ℂ) * uvec (θ j₀) + w) := by push_cast; ring
    have hu_eq : (s : ℂ) * uvec (θ j₀) = uvec (θ j₀ + if g j₀ then π else 0) := by
      subst hs; cases g j₀ <;> simp [uvec_add_pi]
    have hw_le : ‖w‖ ≤ δ := hw.trans (hρ_bound.trans (min_le_left _ _))
    have hpos : 0 < ρ * ρ ^ j₀.val := mul_pos hρ0 (pow_pos hρ0 j₀.val)
    constructor
    · intro hEq
      have h0 : ((ρ * ρ ^ j₀.val : ℝ) : ℂ) * ((s : ℂ) * uvec (θ j₀) + w) = 0 := by
        rw [← hdiff, hEq, sub_self]
      have hne : ((ρ * ρ ^ j₀.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have huw : uvec (θ j₀ + if g j₀ then π else 0) + w = 0 := by
        rw [← hu_eq]; exact (mul_eq_zero.mp h0).resolve_left hne
      have h1 : ‖w‖ = 1 := by
        have : w = -uvec (θ j₀ + if g j₀ then π else 0) := eq_neg_of_add_eq_zero_right huw
        rw [this, norm_neg, norm_uvec]
      linarith
    · refine ⟨j₀, ?_⟩
      rw [hdiff, hu_eq, angle_smul_left hpos]
      exact hδ _ w (norm_uvec _) hw_le
  have hray : ∀ x y : Idx, x ≠ y →
      P x ≠ P y ∧ ∃ k : ℤ, Adm y k ∧ InnerProductGeometry.angle (P x - P y) (uvec ((k : ℝ) * η)) < ε / 2 := by
    have hMη : (M : ℝ) * η = π := by dsimp only [η]; field_simp
    have hAB : baseA - baseB = (1 : ℂ) * uvec (((M : ℤ) : ℝ) * η) := by
      have : (((M : ℤ) : ℝ) * η) = π := by push_cast; exact hMη
      rw [this, show baseA - baseB = -(baseB - baseA) by ring, hBA]
      have : uvec π = -uvec 0 := by simpa using uvec_add_pi 0
      rw [this]; ring
    have hAC : baseA - baseC = (cLen : ℂ) * uvec ((((M : ℤ) + 1 : ℤ) : ℝ) * η) := by
      have : (((M : ℤ) + 1 : ℤ) : ℝ) * η = η + π := by push_cast; linarith
      rw [this, uvec_add_pi, show baseA - baseC = -(baseC - baseA) by ring, hCA]; ring
    have hBC : baseB - baseC = (cLen : ℂ) * uvec (((2 * (M : ℤ) - 1 : ℤ) : ℝ) * η) := by
      have : ((2 * (M : ℤ) - 1 : ℤ) : ℝ) * η = (π - η) + π := by push_cast; linarith
      rw [this, uvec_add_pi, show baseB - baseC = -(baseC - baseB) by ring, hCB]; ring
    have hCB' : baseC - baseB = (cLen : ℂ) * uvec ((((M : ℤ) - 1 : ℤ) : ℝ) * η) := by
      have : (((M : ℤ) - 1 : ℤ) : ℝ) * η = π - η := by push_cast; linarith
      rw [this]; exact hCB
    have hBA' : baseB - baseA = (1 : ℂ) * uvec (((0 : ℤ) : ℝ) * η) := by simpa using hBA
    have hCA' : baseC - baseA = (cLen : ℂ) * uvec (((1 : ℤ) : ℝ) * η) := by simpa using hCA
    intro x y hxy
    match x, y with
    | Sum.inl f, Sum.inl g =>
      have hfg : f ≠ g := fun h => hxy (congrArg Sum.inl h)
      obtain ⟨hne, j₀, hang⟩ := hsame_approx θA baseA hfg
      refine ⟨hne, (3 + 2 * (j₀.val : ℤ)) + if g j₀ then (M : ℤ) else 0,
        ⟨by cases g j₀ <;> omega, by have := j₀.isLt; cases g j₀ <;> omega, Or.inr (Or.inr ⟨j₀, rfl⟩)⟩, ?_⟩
      have heq : ((((3 + 2 * (j₀.val : ℤ)) + if g j₀ then (M : ℤ) else 0 : ℤ) : ℝ) * η) =
          θA j₀ + if g j₀ then π else 0 := by
        dsimp only [θA]; cases g j₀ <;> simp; linarith
      rwa [heq]
    | Sum.inr (Sum.inl f), Sum.inl g =>
      obtain ⟨hne, hang⟩ := hcross_approx (min_le_left _ _) hBA' (hoff_norm θB f) (hoff_norm θA g)
      exact ⟨hne, 0, ⟨by omega, by omega, Or.inl rfl⟩, hang⟩
    | Sum.inr (Sum.inr f), Sum.inl g =>
      obtain ⟨hne, hang⟩ := hcross_approx (min_le_right _ _) hCA' (hoff_norm θC f) (hoff_norm θA g)
      exact ⟨hne, 1, ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩, hang⟩
    | Sum.inl f, Sum.inr (Sum.inl g) =>
      obtain ⟨hne, hang⟩ := hcross_approx (min_le_left _ _) hAB (hoff_norm θA f) (hoff_norm θB g)
      exact ⟨hne, (M : ℤ), ⟨by omega, by omega, Or.inl rfl⟩, hang⟩
    | Sum.inr (Sum.inl f), Sum.inr (Sum.inl g) =>
      have hfg : f ≠ g := fun h => hxy (congrArg (Sum.inr ∘ Sum.inl) h)
      obtain ⟨hne, j₀, hang⟩ := hsame_approx θB baseB hfg
      refine ⟨hne, (2 + 2 * (j₀.val : ℤ)) + if g j₀ then (M : ℤ) else 0,
        ⟨by cases g j₀ <;> omega, by have := j₀.isLt; cases g j₀ <;> omega, Or.inr (Or.inr ⟨j₀, rfl⟩)⟩, ?_⟩
      have heq : ((((2 + 2 * (j₀.val : ℤ)) + if g j₀ then (M : ℤ) else 0 : ℤ) : ℝ) * η) =
          θB j₀ + if g j₀ then π else 0 := by
        dsimp only [θB]; cases g j₀ <;> simp; linarith
      rwa [heq]
    | Sum.inr (Sum.inr f), Sum.inr (Sum.inl g) =>
      obtain ⟨hne, hang⟩ := hcross_approx (min_le_right _ _) hCB' (hoff_norm θC f) (hoff_norm θB g)
      exact ⟨hne, (M : ℤ) - 1, ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩, hang⟩
    | Sum.inl f, Sum.inr (Sum.inr g) =>
      obtain ⟨hne, hang⟩ := hcross_approx (min_le_right _ _) hAC (hoff_norm θA f) (hoff_norm θC g)
      exact ⟨hne, (M : ℤ) + 1, ⟨by omega, by omega, Or.inl rfl⟩, hang⟩
    | Sum.inr (Sum.inl f), Sum.inr (Sum.inr g) =>
      obtain ⟨hne, hang⟩ := hcross_approx (min_le_right _ _) hBC (hoff_norm θB f) (hoff_norm θC g)
      exact ⟨hne, 2 * (M : ℤ) - 1, ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩, hang⟩
    | Sum.inr (Sum.inr f), Sum.inr (Sum.inr g) =>
      have hfg : f ≠ g := fun h => hxy (congrArg (Sum.inr ∘ Sum.inr) h)
      obtain ⟨hne, j₀, hang⟩ := hsame_approx θC baseC hfg
      refine ⟨hne, (3 + 2 * (j₀.val : ℤ)) + if g j₀ then (M : ℤ) else 0,
        ⟨by cases g j₀ <;> omega, by have := j₀.isLt; cases g j₀ <;> omega, Or.inr (Or.inr ⟨j₀, rfl⟩)⟩, ?_⟩
      have heq : ((((3 + 2 * (j₀.val : ℤ)) + if g j₀ then (M : ℤ) else 0 : ℤ) : ℝ) * η) =
          θC j₀ + if g j₀ then π else 0 := by
        dsimp only [θC]; cases g j₀ <;> simp; linarith
      rwa [heq]
  have hadm_gap : ∀ y : Idx, ∀ k₁ k₂ : ℤ, Adm y k₁ → Adm y k₂ →
      |k₁ - k₂| ≤ (M : ℤ) - 2 ∨ |k₁ - k₂ - 2 * (M : ℤ)| ≤ (M : ℤ) - 2 ∨
      |k₁ - k₂ + 2 * (M : ℤ)| ≤ (M : ℤ) - 2 := by
    intro y k₁ k₂ ⟨h10, h1m, ha1⟩ ⟨h20, h2m, ha2⟩
    suffices hforb :
        k₁ - k₂ ≠ (M : ℤ) - 1 ∧ k₁ - k₂ ≠ (M : ℤ) ∧ k₁ - k₂ ≠ (M : ℤ) + 1 ∧
        k₁ - k₂ ≠ -((M : ℤ) - 1) ∧ k₁ - k₂ ≠ -(M : ℤ) ∧ k₁ - k₂ ≠ -((M : ℤ) + 1) by
      by_cases hmid : |k₁ - k₂| ≤ (M : ℤ) - 2
      · exact Or.inl hmid
      · by_cases hpos : (M : ℤ) + 2 ≤ k₁ - k₂
        · right; left; rw [abs_le]; omega
        · right; right; rw [abs_le] at hmid ⊢; omega
    match y with
    | Sum.inl f =>
      rcases ha1 with rfl | rfl | ⟨j₁, rfl⟩ <;>
      rcases ha2 with rfl | rfl | ⟨j₂, rfl⟩
      · omega
      · omega
      · have := j₂.isLt; cases f j₂ <;> omega
      · omega
      · omega
      · have := j₂.isLt; cases f j₂ <;> omega
      · have := j₁.isLt; cases f j₁ <;> omega
      · have := j₁.isLt; cases f j₁ <;> omega
      · have h1 := j₁.isLt; have h2 := j₂.isLt
        by_cases hj : j₁ = j₂
        · subst hj; cases f j₁ <;> omega
        · have hjne : j₁.val ≠ j₂.val := fun h => hj (Fin.ext h)
          cases f j₁ <;> cases f j₂ <;> omega
    | Sum.inr (Sum.inl f) =>
      rcases ha1 with rfl | rfl | ⟨j₁, rfl⟩ <;>
      rcases ha2 with rfl | rfl | ⟨j₂, rfl⟩
      · omega
      · omega
      · have := j₂.isLt; cases f j₂ <;> omega
      · omega
      · omega
      · have := j₂.isLt; cases f j₂ <;> omega
      · have := j₁.isLt; cases f j₁ <;> omega
      · have := j₁.isLt; cases f j₁ <;> omega
      · have h1 := j₁.isLt; have h2 := j₂.isLt
        by_cases hj : j₁ = j₂
        · subst hj; cases f j₁ <;> omega
        · have hjne : j₁.val ≠ j₂.val := fun h => hj (Fin.ext h)
          cases f j₁ <;> cases f j₂ <;> omega
    | Sum.inr (Sum.inr f) =>
      rcases ha1 with rfl | rfl | ⟨j₁, rfl⟩ <;>
      rcases ha2 with rfl | rfl | ⟨j₂, rfl⟩
      · omega
      · omega
      · have := j₂.isLt; cases f j₂ <;> omega
      · omega
      · omega
      · have := j₂.isLt; cases f j₂ <;> omega
      · have := j₁.isLt; cases f j₁ <;> omega
      · have := j₁.isLt; cases f j₁ <;> omega
      · have h1 := j₁.isLt; have h2 := j₂.isLt
        by_cases hj : j₁ = j₂
        · subst hj; cases f j₁ <;> omega
        · have hjne : j₁.val ≠ j₂.val := fun h => hj (Fin.ext h)
          cases f j₁ <;> cases f j₂ <;> omega
  have hPinj : Function.Injective P := by
    intro x y hxy
    by_contra hne
    exact (hray x y hne).1 hxy
  refine ⟨Finset.univ.image P, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ]
    simp only [Idx, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; ring
    omega
  · intro p hp q hq r hr hpq hrq
    obtain ⟨xp, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨xq, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨xr, -, rfl⟩ := Finset.mem_image.mp hr
    have hxpq : xp ≠ xq := fun h => hpq (congrArg P h)
    have hxrq : xr ≠ xq := fun h => hrq (congrArg P h)
    obtain ⟨-, k₁, hadm1, ha1⟩ := hray xp xq hxpq
    obtain ⟨-, k₂, hadm2, ha2⟩ := hray xr xq hxrq
    have hgap := hadm_gap xq k₁ k₂ hadm1 hadm2
    have hφ_eq : (1 - 2 / (2 * (n : ℝ) - 1)) * π = (((M : ℤ) - 2 : ℤ) : ℝ) * η := by
      dsimp only [η]; rw [← hMR]; push_cast; field_simp
    have hφ0 : 0 ≤ (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
      rw [hφ_eq]
      have : (0 : ℝ) ≤ (((M : ℤ) - 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ (M : ℤ) - 2)
      exact mul_nonneg this hη_pos.le
    have hφπ : (1 - 2 / (2 * (n : ℝ) - 1)) * π ≤ π := by
      rw [hφ_eq, show π = (M : ℝ) * η by dsimp only [η]; field_simp]
      have : (((M : ℤ) - 2 : ℤ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right this hη_pos.le
    have hnom : InnerProductGeometry.angle (uvec ((k₁ : ℝ) * η)) (uvec ((k₂ : ℝ) * η)) ≤
        (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
      apply angle_uvec_le_of_dist hφ0 hφπ
      have h2pi : 2 * π = (2 * (M : ℝ)) * η := by dsimp only [η]; field_simp
      rw [hφ_eq]
      rcases hgap with h | h | h
      · left
        have hd : (k₁ : ℝ) * η - (k₂ : ℝ) * η = ((k₁ - k₂ : ℤ) : ℝ) * η := by push_cast; ring
        rw [hd, abs_mul, abs_of_pos hη_pos]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hη_pos.le
      · right; left
        have hd : (k₁ : ℝ) * η - (k₂ : ℝ) * η - 2 * π =
            ((k₁ - k₂ - 2 * (M : ℤ) : ℤ) : ℝ) * η := by rw [h2pi]; push_cast; ring
        rw [hd, abs_mul, abs_of_pos hη_pos]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hη_pos.le
      · right; right
        have hd : (k₁ : ℝ) * η - (k₂ : ℝ) * η + 2 * π =
            ((k₁ - k₂ + 2 * (M : ℤ) : ℤ) : ℝ) * η := by rw [h2pi]; push_cast; ring
        rw [hd, abs_mul, abs_of_pos hη_pos]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hη_pos.le
    have := angle_le_of_approx ha1 ha2 hnom
    linarith

end Erdos504
