import Erdos504.Defs

/-!
# Small Cases of Blumenthal's Minimax Angle Problem: `N = 3` and `N = 4`

Proves:
- `alpha_three : Erdos504.minimaxAngle 3 = π / 3`
- `alpha_four : Erdos504.minimaxAngle 4 = π / 2`
-/

open Real EuclideanGeometry

namespace Erdos504

/-- Every 3-point set in `ℂ` determines an angle at least `π / 3`. -/
theorem lower_three (S : Finset ℂ) (hcard : S.card = 3) :
    ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
      π / 3 ≤ EuclideanGeometry.angle x z y := by
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
  have hsum : EuclideanGeometry.angle a b c + EuclideanGeometry.angle b c a +
      EuclideanGeometry.angle c a b = π := by
    have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi b hac
    linarith [EuclideanGeometry.angle_comm c b a, EuclideanGeometry.angle_comm a c b,
      EuclideanGeometry.angle_comm b a c]
  by_cases h1 : π / 3 ≤ EuclideanGeometry.angle a b c
  · exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc.symm, hac, h1⟩
  · by_cases h2 : π / 3 ≤ EuclideanGeometry.angle b c a
    · exact ⟨b, by simp, c, by simp, a, by simp, hbc, hac, hab.symm, h2⟩
    · have h3 : π / 3 ≤ EuclideanGeometry.angle c a b := by linarith
      exact ⟨c, by simp, a, by simp, b, by simp, hac.symm, hab.symm, hbc.symm, h3⟩

/-- An equilateral triangle attains maximum angle `π / 3`. -/
theorem alpha_three : minimaxAngle 3 = π / 3 := by
  have hπ := Real.pi_pos
  apply minimaxAngle_eq_of_exact (by linarith) (by linarith) lower_three
  let a : ℂ := 0
  let b : ℂ := 1
  let c : ℂ := Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I)
  have hcos : Real.cos (π / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin : Real.sin (π / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hc_re : c.re = 1 / 2 := by
    dsimp only [c]; rw [Complex.exp_ofReal_mul_I_re, hcos]
  have hc_im : c.im = Real.sqrt 3 / 2 := by
    dsimp only [c]; rw [Complex.exp_ofReal_mul_I_im, hsin]
  have hab : a ≠ b := by norm_num [a, b]
  have hac : a ≠ c := by
    intro h
    have := congrArg Complex.re h
    simp [a, hc_re] at this
  have hbc : b ≠ c := by
    intro h
    have := congrArg Complex.re h
    simp [b, hc_re] at this
  have hnorm_ab : ‖b - a‖ = 1 := by simp [a, b]
  have hnorm_ac : ‖c - a‖ = 1 := by
    dsimp only [a, c]; rw [sub_zero, Complex.norm_exp_ofReal_mul_I]
  have hnorm_bc : ‖c - b‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, b, Complex.one_re,
      Complex.one_im, hc_re, hc_im, sub_zero]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hangle_eq : ∀ u v w : ℂ, ‖u - v‖ = 1 → ‖w - v‖ = 1 → ‖u - w‖ = 1 →
      EuclideanGeometry.angle u v w = π / 3 := by
    intro u v w h1 h2 h3
    unfold EuclideanGeometry.angle InnerProductGeometry.angle
    simp only [vsub_eq_sub, h1, h2, mul_one, div_one]
    have hsq : ‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 - 2 * @inner ℝ ℂ _ (u - v) (w - v) + ‖w - v‖ ^ 2 := by
      have : u - w = (u - v) - (w - v) := by ring
      rw [this, norm_sub_sq_real]
    rw [h1, h2, h3] at hsq
    have hinn : @inner ℝ ℂ _ (u - v) (w - v) = 1 / 2 := by linarith
    rw [hinn, ← hcos, Real.arccos_cos (by linarith) (by linarith)]
  refine ⟨{a, b, c}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  · intro x hx z hz y hy hxz hyz hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz hy
    rcases hx with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | exact absurd rfl hxy
    | (apply le_of_eq; apply hangle_eq <;>
        first | exact hnorm_ab | exact hnorm_ac | exact hnorm_bc |
          (rw [norm_sub_rev]; first | exact hnorm_ab | exact hnorm_ac | exact hnorm_bc))

/-- Pure linear-algebra Radon proof that any 4 points in `ℂ` determine an angle `≥ π / 2`. -/
theorem lower_four (S : Finset ℂ) (hcard : S.card = 4) :
    ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
      π / 2 ≤ EuclideanGeometry.angle x z y := by
  have h4 : ∃ p : Fin 4 → ℂ, Function.Injective p ∧ ∀ i, p i ∈ S := by
    have e := S.equivFinOfCardEq hcard
    exact ⟨fun i => (e.symm i).val, fun i j h => e.symm.injective (Subtype.ext h),
      fun i => (e.symm i).property⟩
  obtain ⟨p, hinj, hmem⟩ := h4
  by_contra hno
  push Not at hno
  have hinn : ∀ i j k : Fin 4, i ≠ j → k ≠ j → i ≠ k →
      0 < @inner ℝ ℂ _ (p i - p j) (p k - p j) := by
    intro i j k hij hkj hik
    exact inner_pos_of_angle_lt_pi_div_two
      (hno (p i) (hmem i) (p j) (hmem j) (p k) (hmem k)
        (hinj.ne hij) (hinj.ne hkj) (hinj.ne hik))
  -- Three vectors in `ℂ` (`dim_ℝ ℂ = 2`) are `ℝ`-linearly dependent.
  have hdep : ∃ c : Fin 4 → ℝ, (∃ i, c i ≠ 0) ∧ (∑ i, c i = 0) ∧ (∑ i, c i • p i = 0) := by
    let v : Fin 3 → ℂ := fun k => p k.succ - p 0
    have hnot_ind : ¬ LinearIndependent ℝ v := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      simp [Complex.finrank_real_complex] at hle
    rw [Fintype.not_linearIndependent_iff] at hnot_ind
    obtain ⟨g, hsum, k0, hk0⟩ := hnot_ind
    let c : Fin 4 → ℝ := Fin.cons (-(∑ k : Fin 3, g k)) g
    refine ⟨c, ⟨k0.succ, by simpa [c] using hk0⟩, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]; simp [c]
    · rw [Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, Fin.cons_succ]
      have h1 : ∑ k : Fin 3, g k • p k.succ - (∑ k : Fin 3, g k) • p 0 =
          ∑ k : Fin 3, g k • (p k.succ - p 0) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        congr 1; ext k; rw [smul_sub]
      have h2 : (-(∑ k : Fin 3, g k)) • p 0 + ∑ k : Fin 3, g k • p k.succ =
          ∑ k : Fin 3, g k • p k.succ - (∑ k : Fin 3, g k) • p 0 := by
        rw [neg_smul, sub_eq_add_neg, add_comm]
      rw [h2, h1]
      exact hsum
  obtain ⟨c, ⟨i0, hi0⟩, hcsum, hcvec⟩ := hdep
  let P : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < c i)
  let Q : Finset (Fin 4) := Finset.univ.filter (fun i => c i < 0)
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hiP hiQ
    linarith
  have hsumP_eq : ∑ i ∈ P, c i = ∑ j ∈ Q, (-c j) := by
    have hsplit : ∑ i : Fin 4, c i = (∑ i ∈ P, c i) + (∑ j ∈ Q, c j) := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 4)), i ∉ P ∪ Q → c i = 0 := by
        intro i _ hi
        simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hi
        linarith
      rw [← Finset.sum_subset (Finset.subset_univ (P ∪ Q)) hsub, Finset.sum_union hPQ_disj]
    rw [Finset.sum_neg_distrib]
    linarith
  have hS_pos : 0 < ∑ i ∈ P, c i := by
    by_cases hpos : 0 < c i0
    · exact Finset.sum_pos' (fun i hi => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.le)
        ⟨i0, by simp [P, hpos], hpos⟩
    · have hneg : c i0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi0
      rw [hsumP_eq]
      exact Finset.sum_pos' (fun j hj => by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hj; linarith)
        ⟨i0, by simp [Q, hneg], by linarith⟩
  have hvec_eq : ∑ i ∈ P, c i • p i = ∑ j ∈ Q, (-c j) • p j := by
    have hsplit : ∑ i : Fin 4, c i • p i = (∑ i ∈ P, c i • p i) + (∑ j ∈ Q, c j • p j) := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 4)), i ∉ P ∪ Q → c i • p i = 0 := by
        intro i _ hi
        simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hi
        have : c i = 0 := by linarith
        simp [this]
      rw [← Finset.sum_subset (Finset.subset_univ (P ∪ Q)) hsub, Finset.sum_union hPQ_disj]
    rw [hsplit] at hcvec
    have hneg : ∑ j ∈ Q, (-c j) • p j = -(∑ j ∈ Q, c j • p j) := by
      rw [← Finset.sum_neg_distrib]
      congr 1; ext j; rw [neg_smul]
    rw [hneg]
    exact eq_neg_of_add_eq_zero_left hcvec
  let Ssum := ∑ i ∈ P, c i
  let m : ℂ := Ssum⁻¹ • (∑ i ∈ P, c i • p i)
  have ha_sum : ∑ i ∈ P, (c i / Ssum) = 1 := by
    rw [← Finset.sum_div, div_self hS_pos.ne']
  have hb_sum : ∑ j ∈ Q, ((-c j) / Ssum) = 1 := by
    rw [← Finset.sum_div, ← hsumP_eq, div_self hS_pos.ne']
  have ha_vec : ∑ i ∈ P, (c i / Ssum) • (p i - m) = 0 := by
    have h1 : ∑ i ∈ P, (c i / Ssum) • (p i - m) =
        (∑ i ∈ P, (c i / Ssum) • p i) - (∑ i ∈ P, (c i / Ssum)) • m := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      congr 1; ext i; rw [smul_sub]
    rw [h1, ha_sum, one_smul]
    have h2 : ∑ i ∈ P, (c i / Ssum) • p i = m := by
      dsimp only [m]
      rw [Finset.smul_sum]
      congr 1; ext i; rw [div_eq_inv_mul, mul_smul]
    rw [h2, sub_self]
  have hb_vec : ∑ j ∈ Q, ((-c j) / Ssum) • (p j - m) = 0 := by
    have h1 : ∑ j ∈ Q, ((-c j) / Ssum) • (p j - m) =
        (∑ j ∈ Q, ((-c j) / Ssum) • p j) - (∑ j ∈ Q, ((-c j) / Ssum)) • m := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      congr 1; ext j; rw [smul_sub]
    rw [h1, hb_sum, one_smul]
    have h2 : ∑ j ∈ Q, ((-c j) / Ssum) • p j = m := by
      dsimp only [m]
      rw [hvec_eq, Finset.smul_sum]
      congr 1; ext j; rw [div_eq_inv_mul, mul_smul]
    rw [h2, sub_self]
  have hP_ne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hS_pos
  have hQ_ne : Q.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hsumP_eq, h] at hS_pos
    simp at hS_pos
  have hcard_sum : P.card + Q.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hPQ_disj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hsingle : ∀ (z : Fin 4) (R : Finset (Fin 4)) (w : Fin 4 → ℝ),
      z ∉ R → (∀ r ∈ R, 0 < w r) → (∑ r ∈ R, w r = 1) →
      (∑ r ∈ R, w r • (p r - p z) = 0) → False := by
    intro z R w hz hw_pos hw_sum hw_vec
    have hnorm0 : @inner ℝ ℂ _ (∑ r ∈ R, w r • (p r - p z)) (∑ s ∈ R, w s • (p s - p z)) = 0 := by
      rw [hw_vec, inner_zero_left]
    rw [sum_inner] at hnorm0
    have hpos_sum : 0 < ∑ r ∈ R, @inner ℝ ℂ _ (w r • (p r - p z)) (∑ s ∈ R, w s • (p s - p z)) := by
      have hR_ne : R.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [h] at hw_sum
      refine Finset.sum_pos (fun r hr => ?_) hR_ne
      rw [inner_sum]
      refine Finset.sum_pos (fun s hs => ?_) hR_ne
      rw [inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      have hwr : 0 < w r := hw_pos r hr
      have hws : 0 < w s := hw_pos s hs
      have hrz : r ≠ z := fun h => hz (h ▸ hr)
      have hsz : s ≠ z := fun h => hz (h ▸ hs)
      by_cases hrs : r = s
      · subst hrs
        have hne : p r - p z ≠ 0 := sub_ne_zero.mpr (hinj.ne hrz)
        have hinner_pos : 0 < @inner ℝ ℂ _ (p r - p z) (p r - p z) := by
          rw [real_inner_self_eq_norm_sq]; positivity
        positivity
      · have hinner_pos := hinn r z s hrz hsz hrs
        positivity
    linarith
  have hP_ge1 : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
  have hQ_ge1 : 1 ≤ Q.card := Finset.card_pos.mpr hQ_ne
  by_cases hP1 : P.card = 1
  · rw [Finset.card_eq_one] at hP1
    obtain ⟨z, hzP⟩ := hP1
    have hmz : m = p z := by
      rw [hzP, Finset.sum_singleton] at ha_vec ha_sum
      have hcz : c z / Ssum ≠ 0 := by linarith
      exact (sub_eq_zero.mp ((smul_eq_zero.mp ha_vec).resolve_left hcz)).symm
    rw [hmz] at hb_vec
    exact hsingle z Q (fun j => (-c j) / Ssum)
      (Finset.disjoint_left.mp hPQ_disj (by rw [hzP]; exact Finset.mem_singleton_self z))
      (fun j hj => by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact div_pos (by linarith) hS_pos)
      hb_sum hb_vec
  · by_cases hQ1 : Q.card = 1
    · rw [Finset.card_eq_one] at hQ1
      obtain ⟨z, hzQ⟩ := hQ1
      have hmz : m = p z := by
        rw [hzQ, Finset.sum_singleton] at hb_vec hb_sum
        have hcz : (-c z) / Ssum ≠ 0 := by linarith
        exact (sub_eq_zero.mp ((smul_eq_zero.mp hb_vec).resolve_left hcz)).symm
      rw [hmz] at ha_vec
      exact hsingle z P (fun i => c i / Ssum)
        (Finset.disjoint_right.mp hPQ_disj (by rw [hzQ]; exact Finset.mem_singleton_self z))
        (fun i hi => by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact div_pos hi hS_pos)
        ha_sum ha_vec
    · have hP2 : P.card = 2 := by omega
      have hQ2 : Q.card = 2 := by omega
      rw [Finset.card_eq_two] at hP2 hQ2
      obtain ⟨i1, i2, hi12, hPeq⟩ := hP2
      obtain ⟨j1, j2, hj12, hQeq⟩ := hQ2
      have hmemP1 : i1 ∈ P := by rw [hPeq]; simp
      have hmemP2 : i2 ∈ P := by rw [hPeq]; simp
      have hmemQ1 : j1 ∈ Q := by rw [hQeq]; simp
      have hmemQ2 : j2 ∈ Q := by rw [hQeq]; simp
      have hi1j1 : i1 ≠ j1 := fun h => Finset.disjoint_left.mp hPQ_disj hmemP1 (h ▸ hmemQ1)
      have hi1j2 : i1 ≠ j2 := fun h => Finset.disjoint_left.mp hPQ_disj hmemP1 (h ▸ hmemQ2)
      have hi2j1 : i2 ≠ j1 := fun h => Finset.disjoint_left.mp hPQ_disj hmemP2 (h ▸ hmemQ1)
      have hi2j2 : i2 ≠ j2 := fun h => Finset.disjoint_left.mp hPQ_disj hmemP2 (h ▸ hmemQ2)
      let t := c i1 / Ssum
      let t' := c i2 / Ssum
      let u := (-c j1) / Ssum
      let u' := (-c j2) / Ssum
      have ht_pos : 0 < t := div_pos (by simp [P] at hmemP1; exact hmemP1) hS_pos
      have ht'_pos : 0 < t' := div_pos (by simp [P] at hmemP2; exact hmemP2) hS_pos
      have hu_pos : 0 < u := div_pos (by simp [Q] at hmemQ1; linarith) hS_pos
      have hu'_pos : 0 < u' := div_pos (by simp [Q] at hmemQ2; linarith) hS_pos
      have htt' : t + t' = 1 := by
        rw [hPeq, Finset.sum_pair hi12] at ha_sum; exact ha_sum
      have huu' : u + u' = 1 := by
        rw [hQeq, Finset.sum_pair hj12] at hb_sum; exact hb_sum
      let x1 := p i1 - m
      let x2 := p i2 - m
      let y1 := p j1 - m
      let y2 := p j2 - m
      have hx_bal : t • x1 + t' • x2 = 0 := by
        rw [hPeq, Finset.sum_pair hi12] at ha_vec; exact ha_vec
      have hy_bal : u • y1 + u' • y2 = 0 := by
        rw [hQeq, Finset.sum_pair hj12] at hb_vec; exact hb_vec
      have hI1 : 0 < @inner ℝ ℂ _ (x1 - y1) (x2 - y1) := by
        have h1 : x1 - y1 = p i1 - p j1 := by simp [x1, y1]
        have h2 : x2 - y1 = p i2 - p j1 := by simp [x2, y1]
        rw [h1, h2]; exact hinn i1 j1 i2 hi1j1 hi2j1 hi12
      have hI2 : 0 < @inner ℝ ℂ _ (x1 - y2) (x2 - y2) := by
        have h1 : x1 - y2 = p i1 - p j2 := by simp [x1, y2]
        have h2 : x2 - y2 = p i2 - p j2 := by simp [x2, y2]
        rw [h1, h2]; exact hinn i1 j2 i2 hi1j2 hi2j2 hi12
      have hI3 : 0 < @inner ℝ ℂ _ (y1 - x1) (y2 - x1) := by
        have h1 : y1 - x1 = p j1 - p i1 := by simp [x1, y1]
        have h2 : y2 - x1 = p j2 - p i1 := by simp [x1, y2]
        rw [h1, h2]; exact hinn j1 i1 j2 hi1j1.symm hi1j2.symm hj12
      have hI4 : 0 < @inner ℝ ℂ _ (y1 - x2) (y2 - x2) := by
        have h1 : y1 - x2 = p j1 - p i2 := by simp [x2, y1]
        have h2 : y2 - x2 = p j2 - p i2 := by simp [x2, y2]
        rw [h1, h2]; exact hinn j1 i2 j2 hi2j1.symm hi2j2.symm hj12
      -- Key algebraic identity: `u * I1 + u' * I2 + t * I3 + t' * I4 = 0`!
      have hpx : t * @inner ℝ ℂ _ x1 x1 + t' * @inner ℝ ℂ _ x2 x2 + @inner ℝ ℂ _ x1 x2 = 0 := by
        have h1 : @inner ℝ ℂ _ (t • x1 + t' • x2) (x1 + x2) = 0 := by rw [hx_bal, inner_zero_left]
        simp only [inner_add_left, inner_add_right, inner_smul_left, RCLike.conj_to_real] at h1
        have hsym : @inner ℝ ℂ _ x2 x1 = @inner ℝ ℂ _ x1 x2 := real_inner_comm x1 x2
        rw [hsym] at h1
        have hfactor : t * @inner ℝ ℂ _ x1 x1 + t' * @inner ℝ ℂ _ x2 x2 +
            (t + t') * @inner ℝ ℂ _ x1 x2 = 0 := by linarith
        rw [htt', one_mul] at hfactor
        exact hfactor
      have hpy : u * @inner ℝ ℂ _ y1 y1 + u' * @inner ℝ ℂ _ y2 y2 + @inner ℝ ℂ _ y1 y2 = 0 := by
        have h1 : @inner ℝ ℂ _ (u • y1 + u' • y2) (y1 + y2) = 0 := by rw [hy_bal, inner_zero_left]
        simp only [inner_add_left, inner_add_right, inner_smul_left, RCLike.conj_to_real] at h1
        have hsym : @inner ℝ ℂ _ y2 y1 = @inner ℝ ℂ _ y1 y2 := real_inner_comm y1 y2
        rw [hsym] at h1
        have hfactor : u * @inner ℝ ℂ _ y1 y1 + u' * @inner ℝ ℂ _ y2 y2 +
            (u + u') * @inner ℝ ℂ _ y1 y2 = 0 := by linarith
        rw [huu', one_mul] at hfactor
        exact hfactor
      have hcross1 : u * @inner ℝ ℂ _ (x1 + x2) y1 + u' * @inner ℝ ℂ _ (x1 + x2) y2 = 0 := by
        have h1 : @inner ℝ ℂ _ (x1 + x2) (u • y1 + u' • y2) = 0 := by rw [hy_bal, inner_zero_right]
        rw [inner_add_right, inner_smul_right, inner_smul_right] at h1
        exact h1
      have hcross2 : t * @inner ℝ ℂ _ (y1 + y2) x1 + t' * @inner ℝ ℂ _ (y1 + y2) x2 = 0 := by
        have h1 : @inner ℝ ℂ _ (y1 + y2) (t • x1 + t' • x2) = 0 := by rw [hx_bal, inner_zero_right]
        rw [inner_add_right, inner_smul_right, inner_smul_right] at h1
        exact h1
      have hexp : ∀ a b c : ℂ, @inner ℝ ℂ _ (a - c) (b - c) =
          @inner ℝ ℂ _ a b - @inner ℝ ℂ _ (a + b) c + @inner ℝ ℂ _ c c := by
        intro a b c
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_add_left, real_inner_comm c b]
        ring
      have hsum0 : u * @inner ℝ ℂ _ (x1 - y1) (x2 - y1) +
          u' * @inner ℝ ℂ _ (x1 - y2) (x2 - y2) +
          t * @inner ℝ ℂ _ (y1 - x1) (y2 - x1) +
          t' * @inner ℝ ℂ _ (y1 - x2) (y2 - x2) = 0 := by
        rw [hexp x1 x2 y1, hexp x1 x2 y2, hexp y1 y2 x1, hexp y1 y2 x2]
        have h1 : (u + u') * @inner ℝ ℂ _ x1 x2 + (t + t') * @inner ℝ ℂ _ y1 y2 -
            (u * @inner ℝ ℂ _ (x1 + x2) y1 + u' * @inner ℝ ℂ _ (x1 + x2) y2) -
            (t * @inner ℝ ℂ _ (y1 + y2) x1 + t' * @inner ℝ ℂ _ (y1 + y2) x2) +
            (u * @inner ℝ ℂ _ y1 y1 + u' * @inner ℝ ℂ _ y2 y2) +
            (t * @inner ℝ ℂ _ x1 x1 + t' * @inner ℝ ℂ _ x2 x2) = 0 := by
          rw [huu', htt', one_mul, one_mul, hcross1, hcross2]
          linarith [hpx, hpy]
        linarith
      linarith [mul_pos hu_pos hI1, mul_pos hu'_pos hI2, mul_pos ht_pos hI3, mul_pos ht'_pos hI4]

/-- The unit square attains maximum angle `π / 2`. -/
theorem alpha_four : minimaxAngle 4 = π / 2 := by
  have hπ := Real.pi_pos
  apply minimaxAngle_eq_of_exact (by linarith) (by linarith) lower_four
  let a : ℂ := 0
  let b : ℂ := 1
  let c : ℂ := Complex.I
  let d : ℂ := 1 + Complex.I
  have hab : a ≠ b := by norm_num [a, b]
  have hac : a ≠ c := Complex.I_ne_zero.symm
  have had : a ≠ d := by
    intro h; have := congrArg Complex.re h; simp [a, d] at this
  have hbc : b ≠ c := by
    intro h; have := congrArg Complex.re h; simp [b, c] at this
  have hbd : b ≠ d := by
    intro h; have := congrArg Complex.im h; simp [b, d] at this
  have hcd : c ≠ d := by
    intro h; have := congrArg Complex.re h; simp [c, d] at this
  have hle_of_nonneg : ∀ x z y : ℂ, 0 ≤ @inner ℝ ℂ _ (x - z) (y - z) →
      EuclideanGeometry.angle x z y ≤ π / 2 := by
    intro x z y h
    unfold EuclideanGeometry.angle InnerProductGeometry.angle
    simp only [vsub_eq_sub]
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (div_nonneg h (by positivity))
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  · intro x hx z hz y hy hxz hyz hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz hy
    rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | exact absurd rfl hxy
    | (apply hle_of_nonneg; simp [a, b, c, d, Complex.inner])

end Erdos504
