import Erdos504.SiteWeightEndpoint

/-!
# Site weight: the five-high exclusion for `n ≥ 6`

`sixFiveHighExclusion_ge6` proves `SixFiveHighExclusion n` for `n ≥ 6`: a valid six-site set
with no sharp site after any deletion has at most four high sites. The corollaries
`siteWeight_card_six_ge6` and `card_high_le_four_ge6` follow.

Proof route. A high site sees all other sites in a fan narrower than `π` (`high_fan_exists`).
Sorting by angle around one high site gives a convex hexagon (`hexagon_case_false`) or a convex
pentagon of high sites around the sixth site (`pentagon_case_false`). In both cases the
per-vertex fan bound (`sorted_vertex`) and the polygon angle sums leave no room for `n ≥ 6`.
-/

open scoped Real

namespace Erdos504.SiteWeight

/-- Reals in `(A, B)` with pairwise gaps above `u` number fewer than `(B - A) / u + 1`. -/
theorem card_mul_lt_of_sep {u A : ℝ} (S : Finset ℝ) :
    ∀ B : ℝ, (∀ x ∈ S, A < x ∧ x < B) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → u < |x - y|) →
      S = ∅ ∨ (S.card : ℝ) * u < B - A + u := by
  induction S using Finset.induction_on_max with
  | empty => intro _ _ _; exact Or.inl rfl
  | insert a s hlt ih =>
    intro B hmem hsep
    right
    have ha := hmem a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs' : ∀ x ∈ s, A < x ∧ x < a - u := by
      intro x hx
      have h1 := hmem x (Finset.mem_insert_of_mem hx)
      have h2 := hsep x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s)
        (ne_of_lt (hlt x hx))
      have h3 := hlt x hx
      rw [abs_sub_comm, abs_of_pos (by linarith)] at h2
      exact ⟨h1.1, by linarith⟩
    rw [Finset.card_insert_of_notMem has]
    push_cast
    rcases ih (a - u) hs' (fun x hx y hy => hsep x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy)) with h | h
    · subst h; simp; linarith
    · linarith

/-- **Real core of the fan lemma.** `n - 3` slot phases in `(u, (n - 1) u)` pairwise more than
`u` apart, line phases in `[0, φ]` containing `0` and `φ`, each more than `u` from every slot:
the lines are narrow (`φ < 2u`) or split at a consecutive pair `a < b` with
`a + (φ - b) < u`. -/
theorem fan_core {n : ℕ} (hn : 4 ≤ n) {u φ : ℝ} (hu : 0 < u) (S P : Finset ℝ)
    (hS : n - 3 ≤ S.card) (hSmem : ∀ s ∈ S, u < s ∧ s < (n - 1) * u)
    (hSsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → u < |s - t|)
    (h0 : (0 : ℝ) ∈ P) (hφ : φ ∈ P) (hφlt : φ < (n - 1) * u) (hP : ∀ p ∈ P, 0 ≤ p ∧ p ≤ φ)
    (hfar : ∀ p ∈ P, ∀ s ∈ S, u < |p - s|) :
    φ < 2 * u ∨ ∃ a ∈ P, ∃ b ∈ P, a < b ∧ (∀ p ∈ P, p ≤ a ∨ b ≤ p) ∧ a + (φ - b) < u := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcS : ((n : ℝ) - 3) ≤ S.card := by
    have : ((n - 3 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hS
    rwa [Nat.cast_sub (by omega)] at this
  set s₁ := S.min' hSne with hs₁
  have hs₁S : s₁ ∈ S := Finset.min'_mem S hSne
  have hs₁le : ∀ s ∈ S, s₁ ≤ s := fun s hs => Finset.min'_le S s hs
  have hbelow : ∀ p ∈ P, p < s₁ → p < s₁ - u := by
    intro p hp hlt
    have := hfar p hp s₁ hs₁S
    rw [abs_sub_comm, abs_of_pos (by linarith)] at this
    linarith
  have habove : ∀ p ∈ P, ¬ p < s₁ → s₁ + u < p := by
    intro p hp hlt
    have := hfar p hp s₁ hs₁S
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  by_cases hall : ∀ p ∈ P, p < s₁
  · left
    have hφs := hbelow φ hφ (hall φ hφ)
    have hcE : ((S.erase s₁).card : ℝ) = S.card - 1 := by
      rw [Finset.card_erase_of_mem hs₁S, Nat.cast_sub (Finset.card_pos.mpr hSne)]; simp
    rcases card_mul_lt_of_sep (u := u) (A := s₁ + u) (S.erase s₁) ((n - 1) * u)
      (fun x hx => by
        obtain ⟨hxs, hxS⟩ := Finset.mem_erase.mp hx
        have h1 := hSsep x hxS s₁ hs₁S hxs
        have h2 := hs₁le x hxS
        rw [abs_of_nonneg (by linarith)] at h1
        exact ⟨by linarith, (hSmem x hxS).2⟩)
      (fun x hx y hy => hSsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      with h | h
    · have h1 : ((S.erase s₁).card : ℝ) = 0 := by rw [h]; simp
      have h2 := (hSmem s₁ hs₁S).2
      have h3 : (n : ℝ) ≤ 4 := by linarith
      nlinarith
    · rw [hcE] at h
      nlinarith [mul_le_mul_of_nonneg_right hcS hu.le]
  · right
    push Not at hall
    set Pf := P.filter (fun p => p < s₁) with hPf
    set Pb := P.filter (fun p => ¬ p < s₁) with hPb
    have h0f : (0 : ℝ) ∈ Pf := Finset.mem_filter.mpr ⟨h0, by linarith [(hSmem s₁ hs₁S).1]⟩
    obtain ⟨q, hqP, hq⟩ := hall
    have hqb : q ∈ Pb := Finset.mem_filter.mpr ⟨hqP, not_lt.mpr hq⟩
    set a := Pf.max' ⟨0, h0f⟩ with ha
    set b := Pb.min' ⟨q, hqb⟩ with hb
    have haf : a ∈ Pf := Finset.max'_mem _ _
    have hbb : b ∈ Pb := Finset.min'_mem _ _
    have haP := (Finset.mem_filter.mp haf).1
    have hbP := (Finset.mem_filter.mp hbb).1
    have ha1 := hbelow a haP (Finset.mem_filter.mp haf).2
    have hb1 := habove b hbP (Finset.mem_filter.mp hbb).2
    have hbφ : b ≤ φ := (hP b hbP).2
    have ha0 : 0 ≤ a := Finset.le_max' Pf 0 h0f
    refine ⟨a, haP, b, hbP, by linarith, ?_, ?_⟩
    · intro p hp
      by_cases h : p < s₁
      · left; exact Finset.le_max' Pf p (Finset.mem_filter.mpr ⟨hp, h⟩)
      · right; exact Finset.min'_le Pb p (Finset.mem_filter.mpr ⟨hp, h⟩)
    · set Sl := S.filter (fun s => s < b) with hSl
      set Sm := S.filter (fun s => b < s ∧ s < φ) with hSm
      set Sh := S.filter (fun s => φ < s) with hSh
      have hbS : ∀ s ∈ S, s ≠ b := fun s hs e => by
        have := hfar b hbP s hs; rw [e, sub_self, abs_zero] at this; linarith
      have hφS : ∀ s ∈ S, s ≠ φ := fun s hs e => by
        have := hfar φ hφ s hs; rw [e, sub_self, abs_zero] at this; linarith
      have hcard : S.card ≤ Sl.card + Sm.card + Sh.card := by
        have hsub : S ⊆ Sl ∪ Sm ∪ Sh := by
          intro s hs
          simp only [hSl, hSm, hSh, Finset.mem_union, Finset.mem_filter]
          rcases lt_trichotomy s b with h | h | h
          · left; left; exact ⟨hs, h⟩
          · exact absurd h (hbS s hs)
          · rcases lt_trichotomy s φ with h' | h' | h'
            · left; right; exact ⟨hs, h, h'⟩
            · exact absurd h' (hφS s hs)
            · right; exact ⟨hs, h'⟩
        have e1 := Finset.card_union_le (Sl ∪ Sm) Sh
        have e2 := Finset.card_union_le Sl Sm
        have e3 := Finset.card_le_card hsub
        omega
      have hsepf : ∀ T ⊆ S, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → u < |x - y| :=
        fun T hT x hx y hy hxy => hSsep x (hT hx) y (hT hy) hxy
      have hl := card_mul_lt_of_sep (u := u) (A := a + u) Sl (b - u)
        (fun x hx => by
          obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx
          have h1 := hfar b hbP x hxS
          rw [abs_of_pos (by linarith)] at h1
          have h2 := hs₁le x hxS
          exact ⟨by linarith, by linarith⟩)
        (hsepf Sl (Finset.filter_subset _ _))
      have hs₁l : s₁ ∈ Sl := Finset.mem_filter.mpr ⟨hs₁S, by linarith⟩
      have hl' : (Sl.card : ℝ) * u < b - a - u := by
        rcases hl with h | h
        · rw [h] at hs₁l; simp at hs₁l
        · linarith
      have hh := card_mul_lt_of_sep (u := u) (A := φ + u) Sh ((n - 1) * u)
        (fun x hx => by
          obtain ⟨hxS, hxφ⟩ := Finset.mem_filter.mp hx
          have h1 := hfar φ hφ x hxS
          rw [abs_sub_comm, abs_of_pos (by linarith)] at h1
          exact ⟨by linarith, (hSmem x hxS).2⟩)
        (hsepf Sh (Finset.filter_subset _ _))
      have hh' : (Sh.card : ℝ) * u ≤ (n - 1) * u - φ := by
        rcases hh with h | h
        · rw [h]; simp; linarith
        · linarith
      have hm := card_mul_lt_of_sep (u := u) (A := b + u) Sm (φ - u)
        (fun x hx => by
          obtain ⟨hxS, hxb, hxφ⟩ := Finset.mem_filter.mp hx
          have h1 := hfar b hbP x hxS
          rw [abs_sub_comm, abs_of_pos (by linarith)] at h1
          have h2 := hfar φ hφ x hxS
          rw [abs_of_pos (by linarith)] at h2
          exact ⟨by linarith, by linarith⟩)
        (hsepf Sm (Finset.filter_subset _ _))
      have hcR : (S.card : ℝ) ≤ Sl.card + Sm.card + Sh.card := by exact_mod_cast hcard
      have e1 := mul_le_mul_of_nonneg_right hcS hu.le
      have e2 := mul_le_mul_of_nonneg_right hcR hu.le
      rw [add_mul, add_mul] at e2
      rcases hm with h | h
      · rw [h, Finset.card_empty] at e2
        push_cast at e2
        linarith
      · linarith


/-- Phase gap from projective farness: if `arg z = a + e₁ π`, `arg w = b + e₂ π` and
`|a - b| < π`, farness of `z` and `w` gives `u < |a - b|`. -/
theorem gap_of_far {u a b : ℝ} {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {e₁ e₂ : ℤ}
    (ha : Complex.arg z = a + e₁ * π) (hb : Complex.arg w = b + e₂ * π) (hab : |a - b| < π)
    (h1 : u < |Complex.arg (z / w)|) (h2 : |Complex.arg (z / w)| < π - u) : u < |a - b| := by
  have hpi := Real.pi_pos
  have hc := Complex.arg_div_coe_angle hz hw
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hc
  obtain ⟨k, hk⟩ := hc
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = e₁ - e₂ + 2 * k := ⟨_, rfl⟩
  have hA : Complex.arg (z / w) = (a - b) + M * π := by
    rw [hM]; push_cast; rw [ha, hb] at hk; linarith
  have l1 := Complex.neg_pi_lt_arg (z / w)
  have l2 := Complex.arg_le_pi (z / w)
  have hab' := abs_lt.mp hab
  have hM1 : (M : ℝ) < 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hM2 : (-2 : ℝ) < M := by
    by_contra hc; push Not at hc; nlinarith
  have hM1' : M < 2 := by exact_mod_cast hM1
  have hM2' : -2 < M := by exact_mod_cast hM2
  rcases abs_cases (Complex.arg (z / w)) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;>
  rcases abs_cases (a - b) with ⟨e4, s4⟩ | ⟨e4, s4⟩ <;>
  rw [e3] at h1 h2 <;> rw [e4] <;>
  interval_cases M <;> push_cast at hA <;> linarith

/-- **Fan lemma.** Rays from a site `v` with slot count at least `n - 3` lie in the closed fan
from `x` to `z` counterclockwise. Measured from `x - v`, the fan is narrow (width below `2u`)
or splits at a pair of rays `y₁`, `y₂` with no ray strictly between them and
`φ - (θ y₂ - θ y₁) < u`. -/
theorem high_fan_split {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {v x z : ℂ} (hv : v ∈ Q) (hx : x ∈ Q)
    (hz : z ∈ Q) (hxv : x ≠ v) (hzv : z ≠ v)
    (hfan : ∀ y ∈ Q, y ≠ v → 0 ≤ Complex.arg ((y - v) / (x - v)) ∧
      Complex.arg ((y - v) / (x - v)) ≤ Complex.arg ((z - v) / (x - v)))
    (hhigh : n - 3 ≤ siteSlotCount n Q v) :
    Complex.arg ((z - v) / (x - v)) < 2 * (π / n) ∨
    ∃ y₁ ∈ Q, ∃ y₂ ∈ Q, y₁ ≠ v ∧ y₂ ≠ v ∧
      Complex.arg ((y₁ - v) / (x - v)) < Complex.arg ((y₂ - v) / (x - v)) ∧
      (∀ y ∈ Q, y ≠ v → Complex.arg ((y - v) / (x - v)) ≤ Complex.arg ((y₁ - v) / (x - v)) ∨
        Complex.arg ((y₂ - v) / (x - v)) ≤ Complex.arg ((y - v) / (x - v))) ∧
      Complex.arg ((y₁ - v) / (x - v)) +
        (Complex.arg ((z - v) / (x - v)) - Complex.arg ((y₂ - v) / (x - v))) < π / n := by
  have hn3 : 3 ≤ n := by omega
  have hpi := Real.pi_pos
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : (0 : ℝ) < π / n := div_pos hpi (by linarith)
  have hun : ((n : ℝ) - 1) * (π / n) = π - π / n := by field_simp
  have hd0 : x - v ≠ 0 := sub_ne_zero.mpr hxv
  have hcard : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨v, hv, x, hx, hxv.symm⟩
  obtain ⟨F, hF, hFc⟩ := exists_pencilSlots_card_eq hn3 (pencil Q v)
  have hFn : n - 3 ≤ F.card := by
    rw [hFc]; unfold siteSlotCount at hhigh; rwa [if_pos hcard] at hhigh
  have hdP : x - v ∈ pencil Q v := mem_pencil.mpr ⟨x, hx, hxv, rfl⟩
  have hsl : ∀ t ∈ F, projectiveFar (π / n) t (x - v) := fun t ht => hF.2.2 t ht _ hdP
  have ht0 : ∀ t ∈ F, t ≠ 0 := hF.1
  have hφlt : Complex.arg ((z - v) / (x - v)) < π - π / n := by
    by_cases hzx : z = x
    · rw [hzx, div_self hd0, Complex.arg_one]
      have := mul_pos (show (0 : ℝ) < n - 1 by linarith) hu
      linarith
    · have h := hB z hz v hv x hx hzv hxv hzx
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        Complex.angle_eq_abs_arg (sub_ne_zero.mpr hzv) hd0] at h
      rwa [abs_of_nonneg (hfan z hz hzv).1] at h
  have hfar : ∀ y ∈ Q, y ≠ v → ∀ t ∈ F,
      π / n < |Complex.arg ((y - v) / (x - v)) - phase (x - v) t| := by
    intro y hy hyv t ht
    obtain ⟨s1, s2, e, he⟩ := phase_spec (hsl t ht)
    have hyd : (y - v) / (x - v) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hyv) hd0
    have htd : t / (x - v) ≠ 0 := div_ne_zero (ht0 t ht) hd0
    have hfy := hF.2.2 t ht (y - v) (mem_pencil.mpr ⟨y, hy, hyv, rfl⟩)
    have hq : t / (x - v) / ((y - v) / (x - v)) = t / (y - v) := by
      field_simp
    have hθy := hfan y hy hyv
    rw [abs_sub_comm]
    refine gap_of_far htd hyd (e₂ := 0) he (by simp) ?_ (by rw [hq]; exact hfy.1)
      (by rw [hq]; exact hfy.2)
    rw [abs_lt]; constructor <;> linarith
  have hgapF : ∀ t ∈ F, ∀ t' ∈ F, t ≠ t' →
      π / n < |phase (x - v) t - phase (x - v) t'| := by
    intro t ht t' ht' htt
    obtain ⟨s1, s2, e, he⟩ := phase_spec (hsl t ht)
    obtain ⟨s1', s2', e', he'⟩ := phase_spec (hsl t' ht')
    have hq : t / (x - v) / (t' / (x - v)) = t / t' := by
      field_simp
    have hf := hF.2.1 t ht t' ht' htt
    exact gap_of_far (div_ne_zero (ht0 t ht) hd0) (div_ne_zero (ht0 t' ht') hd0) he he'
      (by rw [abs_lt]; constructor <;> linarith) (by rw [hq]; exact hf.1)
      (by rw [hq]; exact hf.2)
  have hinj : Set.InjOn (phase (x - v)) F := by
    intro t ht t' ht' e
    by_contra h
    have := hgapF t ht t' ht' h
    rw [e, sub_self, abs_zero] at this
    linarith
  have hScard : (F.image (phase (x - v))).card = F.card := Finset.card_image_of_injOn hinj
  rcases fan_core hn hu (F.image (phase (x - v)))
      ((Q.erase v).image (fun y => Complex.arg ((y - v) / (x - v))))
      (by rw [hScard]; exact hFn)
      (by
        intro s hs
        simp only [Finset.mem_image] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        obtain ⟨s1, s2, -⟩ := phase_spec (hsl t ht)
        rw [hun]; exact ⟨s1, s2⟩)
      (by
        intro s hs s' hs' hss
        simp only [Finset.mem_image] at hs hs'
        obtain ⟨t, ht, rfl⟩ := hs
        obtain ⟨t', ht', rfl⟩ := hs'
        exact hgapF t ht t' ht' (fun e => hss (by rw [e])))
      (by
        simp only [Finset.mem_image, Finset.mem_erase]
        exact ⟨x, ⟨hxv, hx⟩, by rw [div_self hd0, Complex.arg_one]⟩)
      (by
        simp only [Finset.mem_image, Finset.mem_erase]
        exact ⟨z, ⟨hzv, hz⟩, rfl⟩)
      (by rw [hun]; exact hφlt)
      (by
        intro p hp
        simp only [Finset.mem_image, Finset.mem_erase] at hp
        obtain ⟨y, ⟨hyv, hy⟩, rfl⟩ := hp
        exact hfan y hy hyv)
      (by
        intro p hp s hs
        simp only [Finset.mem_image, Finset.mem_erase] at hp hs
        obtain ⟨y, ⟨hyv, hy⟩, rfl⟩ := hp
        obtain ⟨t, ht, rfl⟩ := hs
        exact hfar y hy hyv t ht) with h | ⟨a, haP, b, hbP, hab, hsplit, hlt⟩
  · exact Or.inl h
  · right
    simp only [Finset.mem_image, Finset.mem_erase] at haP hbP
    obtain ⟨y₁, ⟨hy₁v, hy₁⟩, rfl⟩ := haP
    obtain ⟨y₂, ⟨hy₂v, hy₂⟩, rfl⟩ := hbP
    refine ⟨y₁, hy₁, y₂, hy₂, hy₁v, hy₂v, hab, ?_, hlt⟩
    intro y hy hyv
    exact hsplit _ (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyv, hy⟩, rfl⟩)


/-- Converse of `gap_of_far`: a phase gap in `(u, π - u)` gives projective farness. -/
theorem far_of_gap {u a b : ℝ} (hu : 0 ≤ u) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {e₁ e₂ : ℤ}
    (ha : Complex.arg z = a + e₁ * π) (hb : Complex.arg w = b + e₂ * π)
    (h1 : u < |a - b|) (h2 : |a - b| < π - u) : projectiveFar u z w := by
  have hpi := Real.pi_pos
  have hc := Complex.arg_div_coe_angle hz hw
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hc
  obtain ⟨k, hk⟩ := hc
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = e₁ - e₂ + 2 * k := ⟨_, rfl⟩
  have hA : Complex.arg (z / w) = (a - b) + M * π := by
    rw [hM]; push_cast; rw [ha, hb] at hk; linarith
  have l1 := Complex.neg_pi_lt_arg (z / w)
  have l2 := Complex.arg_le_pi (z / w)
  have hab' : |a - b| < π := by linarith [abs_nonneg (a - b)]
  have hab'' := abs_lt.mp hab'
  have hM1 : (M : ℝ) < 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hM2 : (-2 : ℝ) < M := by
    by_contra hc; push Not at hc; nlinarith
  have hM1' : M < 2 := by exact_mod_cast hM1
  have hM2' : -2 < M := by exact_mod_cast hM2
  unfold projectiveFar
  rcases abs_cases (Complex.arg (z / w)) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;>
  rcases abs_cases (a - b) with ⟨e4, s4⟩ | ⟨e4, s4⟩ <;>
  rw [e3] <;> rw [e4] at h1 h2 <;>
  interval_cases M <;> push_cast at hA <;> constructor <;> linarith

/-- `arg (exp (θ I))` differs from `θ` by an integer multiple of `π`. -/
theorem arg_exp_eq (θ : ℝ) : ∃ e : ℤ, Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ + e * π := by
  refine ⟨-2 * toIocDiv Real.two_pi_pos (-π) θ, ?_⟩
  rw [Complex.arg_exp_mul_I]
  have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) θ
  rw [zsmul_eq_mul] at h
  push_cast
  linarith

/-- **Narrow fan is sharp.** If every ray from `v` has argument (measured from `d`) in
`[α, α + w]` with `w < π / n`, then `v` is sharp. -/
theorem isSharp_of_narrow {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ} {v : ℂ} (hv : v ∈ Q)
    (hQ : 2 ≤ Q.card) {d : ℂ} (hd : d ≠ 0) {α w : ℝ} (hw0 : 0 ≤ w) (hw : w < π / n)
    (hfan : ∀ y ∈ Q, y ≠ v → α ≤ Complex.arg ((y - v) / d) ∧
      Complex.arg ((y - v) / d) ≤ α + w) :
    isSharp n Q v := by
  have hn3 : 3 ≤ n := by omega
  have hpi := Real.pi_pos
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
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
  set t : ℕ → ℂ := fun j => d * Complex.exp (((α + w + j * g : ℝ) : ℂ) * Complex.I) with ht
  have ht0 : ∀ j, t j ≠ 0 := fun j => mul_ne_zero hd (Complex.exp_ne_zero _)
  have htd : ∀ j, t j / d = Complex.exp (((α + w + j * g : ℝ) : ℂ) * Complex.I) := by
    intro j; simp only [ht]; field_simp
  have hpair : ∀ i j : ℕ, i ≤ n - 2 → j ≤ n - 2 → 1 ≤ i → 1 ≤ j → i ≠ j →
      projectiveFar u (t i) (t j) := by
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
    have e : α + w + i * g - (α + w + j * g) = ((i : ℝ) - j) * g := by ring
    have habs : |α + w + i * g - (α + w + j * g)| = |(i : ℝ) - j| * g := by
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < g)]
    have h1 : g ≤ |(i : ℝ) - j| * g := by nlinarith
    have h2 : |(i : ℝ) - j| * g ≤ ((n : ℝ) - 3) * g := by nlinarith
    obtain ⟨e₁, he₁⟩ := arg_exp_eq (α + w + i * g)
    obtain ⟨e₂, he₂⟩ := arg_exp_eq (α + w + j * g)
    have hq : t i / d / (t j / d) = t i / t j := by
      field_simp [hd, ht0 j]
    have hf := far_of_gap (u := u) hu.le (div_ne_zero (ht0 i) hd) (div_ne_zero (ht0 j) hd)
      (by rw [htd]; exact he₁) (by rw [htd]; exact he₂) (by rw [habs]; linarith)
      (by rw [habs]; linarith)
    unfold projectiveFar at hf ⊢
    rwa [hq] at hf
  have hcross : ∀ j : ℕ, j ≤ n - 2 → 1 ≤ j → ∀ y ∈ Q, y ≠ v →
      projectiveFar u (t j) (y - v) := by
    intro j hj hj1 y hy hyv
    have hj' : (j : ℝ) ≤ (n : ℝ) - 2 := by rw [← hc]; exact_mod_cast hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h1 : g ≤ j * g := by nlinarith
    have h2 : (j : ℝ) * g ≤ ((n : ℝ) - 2) * g := by nlinarith
    have h3 : ((n : ℝ) - 2) * g = π - w - g := by linarith
    obtain ⟨θ1, θ2⟩ := hfan y hy hyv
    obtain ⟨e₁, he₁⟩ := arg_exp_eq (α + w + j * g)
    have hyd : (y - v) / d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hyv) hd
    have hq : t j / d / ((y - v) / d) = t j / (y - v) := by
      field_simp [hd]
    have hpos : 0 < α + w + j * g - Complex.arg ((y - v) / d) := by linarith
    have hf := far_of_gap (u := u) (b := Complex.arg ((y - v) / d)) (e₂ := 0) hu.le
      (div_ne_zero (ht0 j) hd) hyd (by rw [htd]; exact he₁) (by push_cast; ring) (by rw [abs_of_pos hpos]; linarith)
      (by rw [abs_of_pos hpos]; linarith)
    unfold projectiveFar at hf ⊢
    rwa [hq] at hf
  have hinj : Set.InjOn t (Finset.Ico 1 (n - 1) : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    have hi' := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
    have h := (hpair i j (by omega) (by omega) hi'.1 hj'.1 hne).1
    rw [hij, div_self (ht0 j), Complex.arg_one, abs_zero] at h
    linarith
  have hslots : pencilSlots u (pencil Q v) ((Finset.Ico 1 (n - 1)).image t) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
      exact ht0 j
    · intro s hs s' hs' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs'
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      exact hpair i j (by omega) (by omega) hi'.1 hj'.1 (fun h => hne (by rw [h]))
    · intro s hs e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hj' := Finset.mem_Ico.mp hj
      obtain ⟨y, hy, hyv, rfl⟩ := mem_pencil.mp he
      exact hcross j (by omega) hj'.1 y hy hyv
  have hcard : ((Finset.Ico 1 (n - 1)).image t).card = n - 2 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]; omega
  have hle := card_le_pencilSlotCount hn3 hslots
  have hup := siteSlotCount_le_sub_two hn3 Q v
  refine ⟨hv, ?_⟩
  unfold siteSlotCount at hup ⊢
  rw [if_pos hQ] at hup ⊢
  omega


/-- No three sites of a valid set are collinear. -/
private lemma im_div_ne_zero' {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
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

/-- Distinct sites other than `v` have distinct arguments measured from `x - v`. -/
theorem arg_ne_of_ne {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {v x y z : ℂ} (hv : v ∈ Q) (hy : y ∈ Q)
    (hz : z ∈ Q) (hxv : x ≠ v) (hyv : y ≠ v) (hzv : z ≠ v) (hyz : y ≠ z) :
    Complex.arg ((y - v) / (x - v)) ≠ Complex.arg ((z - v) / (x - v)) := by
  intro e
  have hpi := Real.pi_pos
  have hd0 : x - v ≠ 0 := sub_ne_zero.mpr hxv
  have hA : (y - v) / (x - v) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hyv) hd0
  have hBz : (z - v) / (x - v) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzv) hd0
  have hc := Complex.arg_div_coe_angle hA hBz
  rw [e, sub_self] at hc
  have hq : (y - v) / (x - v) / ((z - v) / (x - v)) = (y - v) / (z - v) := by
    field_simp [hd0, sub_ne_zero.mpr hzv]
  rw [hq, ← Real.Angle.coe_zero, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hc
  obtain ⟨k, hk⟩ := hc
  have l1 := Complex.neg_pi_lt_arg ((y - v) / (z - v))
  have l2 := Complex.arg_le_pi ((y - v) / (z - v))
  have hk1 : (k : ℝ) < 1 := by
    by_contra h; push Not at h; nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra h; push Not at h; nlinarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  push_cast at hk
  have h0 : Complex.arg ((y - v) / (z - v)) = 0 := by linarith
  exact im_div_ne_zero' hn hB hv hz hy hzv hyv (Ne.symm hyz) (Complex.arg_eq_zero_iff.mp h0).2

/-- **Trimmed fan lemma.** Under the deletion hypothesis of `SixFiveHighExclusion`, the split
pair of `high_fan_split` avoids both hull neighbours: `y₁ ≠ x` and `y₂ ≠ z`. Otherwise deleting
that neighbour leaves a fan narrower than `u`, and `v` is sharp. -/
theorem high_fan_trimmed {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hQ3 : 3 ≤ Q.card)
    (hdel : ∀ y ∈ Q, ∀ w, ¬ isSharp n (Q.erase y) w) {v x z : ℂ} (hv : v ∈ Q) (hx : x ∈ Q)
    (hz : z ∈ Q) (hxv : x ≠ v) (hzv : z ≠ v)
    (hfan : ∀ y ∈ Q, y ≠ v → 0 ≤ Complex.arg ((y - v) / (x - v)) ∧
      Complex.arg ((y - v) / (x - v)) ≤ Complex.arg ((z - v) / (x - v)))
    (hhigh : n - 3 ≤ siteSlotCount n Q v) :
    Complex.arg ((z - v) / (x - v)) < 2 * (π / n) ∨
    ∃ y₁ ∈ Q, ∃ y₂ ∈ Q, y₁ ≠ v ∧ y₂ ≠ v ∧ y₁ ≠ x ∧ y₂ ≠ z ∧
      Complex.arg ((y₁ - v) / (x - v)) < Complex.arg ((y₂ - v) / (x - v)) ∧
      (∀ y ∈ Q, y ≠ v → Complex.arg ((y - v) / (x - v)) ≤ Complex.arg ((y₁ - v) / (x - v)) ∨
        Complex.arg ((y₂ - v) / (x - v)) ≤ Complex.arg ((y - v) / (x - v))) ∧
      Complex.arg ((y₁ - v) / (x - v)) +
        (Complex.arg ((z - v) / (x - v)) - Complex.arg ((y₂ - v) / (x - v))) < π / n := by
  have hn3 : 3 ≤ n := by omega
  have hd0 : x - v ≠ 0 := sub_ne_zero.mpr hxv
  rcases high_fan_split hn hB hv hx hz hxv hzv hfan hhigh with h | ⟨y₁, hy₁, y₂, hy₂, hy₁v,
    hy₂v, hlt, hsplit, hbud⟩
  · exact Or.inl h
  right
  have hθx : Complex.arg ((x - v) / (x - v)) = 0 := by rw [div_self hd0, Complex.arg_one]
  refine ⟨y₁, hy₁, y₂, hy₂, hy₁v, hy₂v, ?_, ?_, hlt, hsplit, hbud⟩
  · intro e
    have h0 : Complex.arg ((y₁ - v) / (x - v)) = 0 := by rw [e, hθx]
    apply hdel x hx v
    have hcard : 2 ≤ (Q.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    refine isSharp_of_narrow hn (Finset.mem_erase.mpr ⟨hxv.symm, hv⟩) hcard hd0
      (α := Complex.arg ((y₂ - v) / (x - v)))
      (w := Complex.arg ((z - v) / (x - v)) - Complex.arg ((y₂ - v) / (x - v)))
      (by linarith [(hfan y₂ hy₂ hy₂v).2]) (by linarith) ?_
    intro y hy hyv
    obtain ⟨hyx, hyQ⟩ := Finset.mem_erase.mp hy
    have hf := hfan y hyQ hyv
    rcases hsplit y hyQ hyv with h | h
    · exfalso
      exact arg_ne_of_ne hn3 hB hv hyQ hx hxv hyv hxv hyx (by rw [hθx]; linarith)
    · exact ⟨h, by linarith⟩
  · intro e
    have hz2 : Complex.arg ((y₂ - v) / (x - v)) = Complex.arg ((z - v) / (x - v)) := by rw [e]
    apply hdel z hz v
    have hcard : 2 ≤ (Q.erase z).card := by rw [Finset.card_erase_of_mem hz]; omega
    refine isSharp_of_narrow hn (Finset.mem_erase.mpr ⟨hzv.symm, hv⟩) hcard hd0
      (α := 0) (w := Complex.arg ((y₁ - v) / (x - v)))
      (hfan y₁ hy₁ hy₁v).1 (by linarith) ?_
    intro y hy hyv
    obtain ⟨hyz, hyQ⟩ := Finset.mem_erase.mp hy
    have hf := hfan y hyQ hyv
    rcases hsplit y hyQ hyv with h | h
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      exact arg_ne_of_ne hn3 hB hv hyQ hz hxv hyv hzv hyz (by linarith)

/-- Cross product as an imaginary part of a quotient. -/
theorem cross_eq_im_div (p q : ℂ) :
    p.re * q.im - p.im * q.re = (q / p).im * Complex.normSq p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have h : Complex.normSq p ≠ 0 := Complex.normSq_pos.mpr hp |>.ne'
    rw [Complex.div_im]; field_simp

/-- **Hull extremes at a high site.** A site with slot count at least `n - 3` sees every other
site in a closed fan from some `x` to some `z` (arguments measured from `x - v`). Otherwise
three rays from `v` span the plane positively and `v` lies strictly inside a triangle. -/
theorem high_fan_exists {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {v x₀ : ℂ} (hv : v ∈ Q) (hx₀ : x₀ ∈ Q)
    (hx₀v : x₀ ≠ v) (hhigh : n - 3 ≤ siteSlotCount n Q v) :
    ∃ x ∈ Q, ∃ z ∈ Q, x ≠ v ∧ z ≠ v ∧ ∀ y ∈ Q, y ≠ v →
      0 ≤ Complex.arg ((y - v) / (x - v)) ∧
      Complex.arg ((y - v) / (x - v)) ≤ Complex.arg ((z - v) / (x - v)) := by
  have hn3 : 3 ≤ n := by omega
  have hpi := Real.pi_pos
  have hW : (Q.erase v).Nonempty := ⟨x₀, Finset.mem_erase.mpr ⟨hx₀v, hx₀⟩⟩
  have hS0 : x₀ - v ≠ 0 := sub_ne_zero.mpr hx₀v
  -- step A: a ray with every other ray at nonnegative argument
  have hA : ∃ x ∈ Q, x ≠ v ∧ ∀ y ∈ Q, y ≠ v → 0 ≤ Complex.arg ((y - v) / (x - v)) := by
    obtain ⟨x, hxW, hxmin⟩ := Finset.exists_min_image (Q.erase v)
      (fun y => Complex.arg ((y - v) / (x₀ - v))) hW
    obtain ⟨hxv, hx⟩ := Finset.mem_erase.mp hxW
    refine ⟨x, hx, hxv, fun y hy hyv => ?_⟩
    by_contra hneg
    push Not at hneg
    have hP0 : x - v ≠ 0 := sub_ne_zero.mpr hxv
    have hR0 : y - v ≠ 0 := sub_ne_zero.mpr hyv
    set X := (x - v) / (x₀ - v) with hXdef
    set Y := (y - v) / (x₀ - v) with hYdef
    have hX0 : X ≠ 0 := div_ne_zero hP0 hS0
    have hY0 : Y ≠ 0 := div_ne_zero hR0 hS0
    have hYX : Y / X = (y - v) / (x - v) := by rw [hXdef, hYdef]; field_simp
    have hα0 : Complex.arg X ≤ 0 := by
      have := hxmin x₀ (Finset.mem_erase.mpr ⟨hx₀v, hx₀⟩)
      rwa [div_self hS0, Complex.arg_one] at this
    have hβα : Complex.arg X ≤ Complex.arg Y := hxmin y (Finset.mem_erase.mpr ⟨hyv, hy⟩)
    have hc := Complex.arg_div_coe_angle hY0 hX0
    rw [hYX, ← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hc
    obtain ⟨k, hk⟩ := hc
    have l1 := Complex.neg_pi_lt_arg ((y - v) / (x - v))
    have l3 := Complex.neg_pi_lt_arg X
    have l4 := Complex.arg_le_pi Y
    have hk1 : (k : ℝ) < 0 := by
      by_contra h; push Not at h; nlinarith
    have hk2 : (-2 : ℝ) < k := by
      by_contra h; push Not at h; nlinarith
    have hk0 : k = -1 := by
      have a1 : k < 0 := by exact_mod_cast hk1
      have a2 : -2 < k := by exact_mod_cast hk2
      omega
    rw [hk0] at hk
    push_cast at hk
    have hαneg : Complex.arg X < 0 := by linarith
    have hβpos : 0 < Complex.arg Y := by linarith
    have hxx₀ : x ≠ x₀ := by
      rintro rfl; rw [hXdef, div_self hS0, Complex.arg_one] at hαneg; exact lt_irrefl _ hαneg
    have hyx₀ : y ≠ x₀ := by
      rintro rfl; rw [hYdef, div_self hS0, Complex.arg_one] at hβpos; exact lt_irrefl _ hβpos
    have hxy : x ≠ y := by
      rintro rfl; rw [div_self hP0, Complex.arg_one] at hneg; exact lt_irrefl _ hneg
    have imX : X.im < 0 := Complex.arg_neg_iff.mp hαneg
    have imY : 0 < Y.im := lt_of_le_of_ne (Complex.arg_nonneg_iff.mp hβpos.le)
      (Ne.symm (im_div_ne_zero' hn3 hB hv hx₀ hy hx₀v hyv (Ne.symm hyx₀)))
    have imYX : ((y - v) / (x - v)).im < 0 := Complex.arg_neg_iff.mp hneg
    set P := x - v
    set R := y - v
    set S := x₀ - v
    have c1 : P.re * R.im - P.im * R.re < 0 := by
      rw [cross_eq_im_div]; exact mul_neg_of_neg_of_pos imYX (Complex.normSq_pos.mpr hP0)
    have c2 : S.re * P.im - S.im * P.re < 0 := by
      rw [cross_eq_im_div]; exact mul_neg_of_neg_of_pos imX (Complex.normSq_pos.mpr hS0)
    have c3 : R.re * S.im - R.im * S.re < 0 := by
      rw [cross_eq_im_div]
      have e : S / R = Y⁻¹ := by rw [hYdef, inv_div]
      rw [e, Complex.inv_im]
      have : 0 < Complex.normSq Y := Complex.normSq_pos.mpr hY0
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos imY) this)
        (Complex.normSq_pos.mpr hR0)
    have hrel : ((-(R.re * S.im - R.im * S.re) : ℝ) : ℂ) * P +
        ((-(S.re * P.im - S.im * P.re) : ℝ) : ℂ) * R +
        ((-(P.re * R.im - P.im * R.re) : ℝ) : ℂ) * S = 0 := by
      apply Complex.ext <;> simp <;> ring
    have := siteSlotCount_le_sub_four_of_mem_triangle hn3 hB hv hx hy hx₀ hxv hyv hx₀v hxy hxx₀
      hyx₀ (neg_pos.mpr c3) (neg_pos.mpr c2) (neg_pos.mpr c1) hrel
    omega
  -- step B: the farthest ray
  obtain ⟨x, hx, hxv, hxnn⟩ := hA
  obtain ⟨z, hzW, hzmax⟩ := Finset.exists_max_image (Q.erase v)
    (fun y => Complex.arg ((y - v) / (x - v))) hW
  obtain ⟨hzv, hz⟩ := Finset.mem_erase.mp hzW
  exact ⟨x, hx, z, hz, hxv, hzv, fun y hy hyv =>
    ⟨hxnn y hy hyv, hzmax y (Finset.mem_erase.mpr ⟨hyv, hy⟩)⟩⟩

/-- Counterclockwise orientation of `a, b, c`. -/
def ccw (a b c : ℂ) : Prop := 0 < ((c - a) / (b - a)).im

theorem ccw_ne {a b c : ℂ} (h : ccw a b c) : b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  unfold ccw at h
  have hba : b ≠ a := by rintro rfl; simp at h
  refine ⟨hba, ?_, ?_⟩
  · rintro rfl; simp at h
  · rintro rfl; rw [div_self (sub_ne_zero.mpr hba)] at h; simp at h

theorem ccw_rotate {a b c : ℂ} (h : ccw a b c) : ccw b c a := by
  obtain ⟨hba, hca, hbc⟩ := ccw_ne h
  unfold ccw at *
  have h1 := cross_eq_im_div (b - a) (c - a)
  have h2 := cross_eq_im_div (c - b) (a - b)
  have p1 : 0 < Complex.normSq (b - a) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hba)
  have p2 : 0 < Complex.normSq (c - b) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hbc.symm)
  have e : (c - b).re * (a - b).im - (c - b).im * (a - b).re =
      (b - a).re * (c - a).im - (b - a).im * (c - a).re := by simp; ring
  by_contra hn; push Not at hn
  nlinarith [mul_pos h p1, mul_nonneg (neg_nonneg.mpr hn) p2.le]

/-- **Triangle angle sum.** The three counterclockwise angles of a counterclockwise triangle sum
to `π`. -/
theorem ccw_angle_sum {a b c : ℂ} (h : ccw a b c) :
    Complex.arg ((c - a) / (b - a)) + Complex.arg ((a - b) / (c - b)) +
      Complex.arg ((b - c) / (a - c)) = π := by
  have h2 := ccw_rotate h
  have h3 := ccw_rotate h2
  obtain ⟨hba, hca, hbc⟩ := ccw_ne h
  unfold ccw at h h2 h3
  have hpi := Real.pi_pos
  set p := (c - a) / (b - a)
  set q := (a - b) / (c - b)
  set r := (b - c) / (a - c)
  have hp0 : p ≠ 0 := fun e => by rw [e] at h; simp at h
  have hq0 : q ≠ 0 := fun e => by rw [e] at h2; simp at h2
  have hr0 : r ≠ 0 := fun e => by rw [e] at h3; simp at h3
  have hprod : p * q * r = -1 := by
    simp only [p, q, r]
    field_simp [sub_ne_zero.mpr hba, sub_ne_zero.mpr hca, sub_ne_zero.mpr hbc.symm,
      sub_ne_zero.mpr hca.symm, sub_ne_zero.mpr hba.symm, sub_ne_zero.mpr hbc]
    ring
  have a1 : 0 < Complex.arg p := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le)
    (fun e => by rw [eq_comm, Complex.arg_eq_zero_iff] at e; linarith [e.2])
  have a2 : 0 < Complex.arg q := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h2.le)
    (fun e => by rw [eq_comm, Complex.arg_eq_zero_iff] at e; linarith [e.2])
  have a3 : 0 < Complex.arg r := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h3.le)
    (fun e => by rw [eq_comm, Complex.arg_eq_zero_iff] at e; linarith [e.2])
  have b1 := Complex.arg_le_pi p
  have b2 := Complex.arg_le_pi q
  have b3 := Complex.arg_le_pi r
  have c1 : Complex.arg p < π := lt_of_le_of_ne b1 (fun e => by
    rw [Complex.arg_eq_pi_iff] at e; linarith [e.2])
  have c2 : Complex.arg q < π := lt_of_le_of_ne b2 (fun e => by
    rw [Complex.arg_eq_pi_iff] at e; linarith [e.2])
  have c3 : Complex.arg r < π := lt_of_le_of_ne b3 (fun e => by
    rw [Complex.arg_eq_pi_iff] at e; linarith [e.2])
  have hc := Complex.arg_mul_coe_angle (mul_ne_zero hp0 hq0) hr0
  rw [Complex.arg_mul_coe_angle hp0 hq0, hprod, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,
    Complex.arg_ofReal_of_neg (by norm_num), ← Real.Angle.coe_add, ← Real.Angle.coe_add,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hc
  obtain ⟨k, hk⟩ := hc
  have hk1 : (k : ℝ) < 1 := by by_contra h; push Not at h; nlinarith
  have hk2 : (-1 : ℝ) < k := by by_contra h; push Not at h; nlinarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk; push_cast at hk; linarith

theorem arg_mem_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < Complex.arg z ∧ Complex.arg z < π :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le)
    (fun e => by rw [eq_comm, Complex.arg_eq_zero_iff] at e; linarith [e.2]),
   lt_of_le_of_ne (Complex.arg_le_pi z)
    (fun e => by rw [Complex.arg_eq_pi_iff] at e; linarith [e.2])⟩

/-- **Fan additivity.** Rays `b, c, d` from `a` in counterclockwise order within a half-plane:
the angle from `b` to `d` is the angle from `b` to `c` plus the angle from `c` to `d`. -/
theorem ccw_fan_add {a b c d : ℂ} (h1 : ccw a b c) (h2 : ccw a c d) (h3 : ccw a b d) :
    Complex.arg ((d - a) / (b - a)) =
      Complex.arg ((c - a) / (b - a)) + Complex.arg ((d - a) / (c - a)) := by
  obtain ⟨hba, hca, -⟩ := ccw_ne h1
  obtain ⟨-, hda, -⟩ := ccw_ne h2
  have hpi := Real.pi_pos
  have x0 : b - a ≠ 0 := sub_ne_zero.mpr hba
  have y0 : c - a ≠ 0 := sub_ne_zero.mpr hca
  have z0 : d - a ≠ 0 := sub_ne_zero.mpr hda
  obtain ⟨p1, q1⟩ := arg_mem_of_im_pos h1
  obtain ⟨p2, q2⟩ := arg_mem_of_im_pos h2
  obtain ⟨p3, q3⟩ := arg_mem_of_im_pos h3
  have hc := Complex.arg_mul_coe_angle (div_ne_zero z0 y0) (div_ne_zero y0 x0)
  rw [show (d - a) / (c - a) * ((c - a) / (b - a)) = (d - a) / (b - a) by field_simp,
    ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hc
  obtain ⟨k, hk⟩ := hc
  have hk1 : (k : ℝ) < 1 := by by_contra h; push Not at h; nlinarith
  have hk2 : (-1 : ℝ) < k := by by_contra h; push Not at h; nlinarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk; push_cast at hk; linarith

/-- Interior angle at `a` of the counterclockwise angle from ray `b` to ray `c`. -/
noncomputable def ang (a b c : ℂ) : ℝ := Complex.arg ((c - a) / (b - a))

/-- **Hexagon angle sums.** For a strictly convex counterclockwise hexagon, the interior angles
sum to `4π` and the six trimmed sectors (two alternating triangles) sum to `2π`. -/
theorem hexagon_angle_sums (v : Fin 6 → ℂ)
    (h : ∀ i j k : Fin 6, i < j → j < k → ccw (v i) (v j) (v k)) :
    ang (v 0) (v 1) (v 5) + ang (v 1) (v 2) (v 0) + ang (v 2) (v 3) (v 1) +
      ang (v 3) (v 4) (v 2) + ang (v 4) (v 5) (v 3) + ang (v 5) (v 0) (v 4) = 4 * π ∧
    ang (v 0) (v 2) (v 4) + ang (v 1) (v 3) (v 5) + ang (v 2) (v 4) (v 0) +
      ang (v 3) (v 5) (v 1) + ang (v 4) (v 0) (v 2) + ang (v 5) (v 1) (v 3) = 2 * π := by
  have c := fun (i j k : Fin 6) (hij : i < j) (hjk : j < k) => h i j k hij hjk
  have t012 := ccw_angle_sum (c 0 1 2 (by decide) (by decide))
  have t023 := ccw_angle_sum (c 0 2 3 (by decide) (by decide))
  have t034 := ccw_angle_sum (c 0 3 4 (by decide) (by decide))
  have t045 := ccw_angle_sum (c 0 4 5 (by decide) (by decide))
  have t024 := ccw_angle_sum (c 0 2 4 (by decide) (by decide))
  have t135 := ccw_angle_sum (c 1 3 5 (by decide) (by decide))
  have f3 := ccw_fan_add (c 0 1 2 (by decide) (by decide)) (c 0 2 3 (by decide) (by decide))
    (c 0 1 3 (by decide) (by decide))
  have f4 := ccw_fan_add (c 0 1 3 (by decide) (by decide)) (c 0 3 4 (by decide) (by decide))
    (c 0 1 4 (by decide) (by decide))
  have f5 := ccw_fan_add (c 0 1 4 (by decide) (by decide)) (c 0 4 5 (by decide) (by decide))
    (c 0 1 5 (by decide) (by decide))
  have g2 := ccw_fan_add (ccw_rotate (c 0 2 3 (by decide) (by decide)))
    (ccw_rotate (ccw_rotate (c 0 1 2 (by decide) (by decide))))
    (ccw_rotate (c 1 2 3 (by decide) (by decide)))
  have g3 := ccw_fan_add (ccw_rotate (c 0 3 4 (by decide) (by decide)))
    (ccw_rotate (ccw_rotate (c 0 2 3 (by decide) (by decide))))
    (ccw_rotate (c 2 3 4 (by decide) (by decide)))
  have g4 := ccw_fan_add (ccw_rotate (c 0 4 5 (by decide) (by decide)))
    (ccw_rotate (ccw_rotate (c 0 3 4 (by decide) (by decide))))
    (ccw_rotate (c 3 4 5 (by decide) (by decide)))
  unfold ang
  constructor <;> linarith

theorem ccw_or_swap {a b c : ℂ} (h : ((c - a) / (b - a)).im ≠ 0) : ccw a b c ∨ ccw a c b := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · right
    unfold ccw
    have hw : (c - a) / (b - a) ≠ 0 := fun e => by rw [e] at hlt; simp at hlt
    rw [show (b - a) / (c - a) = ((c - a) / (b - a))⁻¹ by rw [inv_div], Complex.inv_im]
    exact div_pos (neg_pos.mpr hlt) (Complex.normSq_pos.mpr hw)
  · exact Or.inl hgt

/-- A site strictly inside a counterclockwise triangle of three other sites is not high. -/
theorem slot_le_of_inside {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {a b c o : ℂ} (ha : a ∈ Q) (hb : b ∈ Q)
    (hc : c ∈ Q) (ho : o ∈ Q) (h1 : ccw a b o) (h2 : ccw b c o) (h3 : ccw c a o) :
    siteSlotCount n Q o ≤ n - 4 := by
  have k1 := ccw_rotate (ccw_rotate h1)
  have k2 := ccw_rotate (ccw_rotate h2)
  have k3 := ccw_rotate (ccw_rotate h3)
  obtain ⟨hao, hbo', hab⟩ := ccw_ne k1
  obtain ⟨hbo, hco, hbc⟩ := ccw_ne k2
  obtain ⟨-, -, hca⟩ := ccw_ne k3
  unfold ccw at k1 k2 k3
  set A := a - o
  set B := b - o
  set C := c - o
  have e1 := cross_eq_im_div A B
  have e2 := cross_eq_im_div B C
  have e3 := cross_eq_im_div C A
  have p1 := mul_pos k1 (Complex.normSq_pos.mpr (sub_ne_zero.mpr hao))
  have p2 := mul_pos k2 (Complex.normSq_pos.mpr (sub_ne_zero.mpr hbo))
  have p3 := mul_pos k3 (Complex.normSq_pos.mpr (sub_ne_zero.mpr hco))
  have hrel : ((B.re * C.im - B.im * C.re : ℝ) : ℂ) * A + ((C.re * A.im - C.im * A.re : ℝ) : ℂ) * B +
      ((A.re * B.im - A.im * B.re : ℝ) : ℂ) * C = 0 := by
    apply Complex.ext <;> simp <;> ring
  exact siteSlotCount_le_sub_four_of_mem_triangle hn hB ho ha hb hc hao hbo hco hab hca.symm hbc
    (by rw [e2]; exact p2) (by rw [e3]; exact p3) (by rw [e1]; exact p1) hrel

/-- Counterclockwise triples of a polygon labelling, in any cyclic rotation. -/
theorem ccw_cyc {m : ℕ} (v : Fin m → ℂ)
    (h : ∀ i j k : Fin m, i < j → j < k → ccw (v i) (v j) (v k)) (i j k : Fin m)
    (hc : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)) : ccw (v i) (v j) (v k) := by
  rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact h i j k a b
  · exact ccw_rotate (ccw_rotate (h j k i a b))
  · exact ccw_rotate (h k i j a b)

/-- **Pentagon angle sums.** For a strictly convex counterclockwise pentagon, the interior
angles sum to `3π` and the five central sectors (pentagram points) sum to `π`. -/
theorem pentagon_angle_sums (v : Fin 5 → ℂ)
    (h : ∀ i j k : Fin 5, i < j → j < k → ccw (v i) (v j) (v k)) :
    ang (v 0) (v 1) (v 4) + ang (v 1) (v 2) (v 0) + ang (v 2) (v 3) (v 1) +
      ang (v 3) (v 4) (v 2) + ang (v 4) (v 0) (v 3) = 3 * π ∧
    ang (v 0) (v 2) (v 3) + ang (v 1) (v 3) (v 4) + ang (v 2) (v 4) (v 0) +
      ang (v 3) (v 0) (v 1) + ang (v 4) (v 1) (v 2) = π := by
  have c := fun (i j k : Fin 5) (hc : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)) =>
    ccw_cyc v h i j k hc
  have t012 := ccw_angle_sum (c 0 1 2 (by decide))
  have t023 := ccw_angle_sum (c 0 2 3 (by decide))
  have t034 := ccw_angle_sum (c 0 3 4 (by decide))
  have e0 := ccw_angle_sum (c 4 0 1 (by decide))
  have e1 := ccw_angle_sum (c 0 1 2 (by decide))
  have e2 := ccw_angle_sum (c 1 2 3 (by decide))
  have e3 := ccw_angle_sum (c 2 3 4 (by decide))
  have e4 := ccw_angle_sum (c 3 4 0 (by decide))
  -- split each interior angle as first + central + last
  have a0 := ccw_fan_add (c 0 1 2 (by decide)) (c 0 2 4 (by decide)) (c 0 1 4 (by decide))
  have b0 := ccw_fan_add (c 0 2 3 (by decide)) (c 0 3 4 (by decide)) (c 0 2 4 (by decide))
  have a1 := ccw_fan_add (c 1 2 3 (by decide)) (c 1 3 0 (by decide)) (c 1 2 0 (by decide))
  have b1 := ccw_fan_add (c 1 3 4 (by decide)) (c 1 4 0 (by decide)) (c 1 3 0 (by decide))
  have a2 := ccw_fan_add (c 2 3 4 (by decide)) (c 2 4 1 (by decide)) (c 2 3 1 (by decide))
  have b2 := ccw_fan_add (c 2 4 0 (by decide)) (c 2 0 1 (by decide)) (c 2 4 1 (by decide))
  have a3 := ccw_fan_add (c 3 4 0 (by decide)) (c 3 0 2 (by decide)) (c 3 4 2 (by decide))
  have b3 := ccw_fan_add (c 3 0 1 (by decide)) (c 3 1 2 (by decide)) (c 3 0 2 (by decide))
  have a4 := ccw_fan_add (c 4 0 1 (by decide)) (c 4 1 3 (by decide)) (c 4 0 3 (by decide))
  have b4 := ccw_fan_add (c 4 1 2 (by decide)) (c 4 2 3 (by decide)) (c 4 1 3 (by decide))
  have f3 := ccw_fan_add (c 0 1 2 (by decide)) (c 0 2 3 (by decide)) (c 0 1 3 (by decide))
  have f4 := ccw_fan_add (c 0 1 3 (by decide)) (c 0 3 4 (by decide)) (c 0 1 4 (by decide))
  have g2 := ccw_fan_add (c 2 3 0 (by decide)) (c 2 0 1 (by decide)) (c 2 3 1 (by decide))
  have g3 := ccw_fan_add (c 3 4 0 (by decide)) (c 3 0 2 (by decide)) (c 3 4 2 (by decide))
  unfold ang
  constructor <;> linarith

/-- **Per-vertex bound.** At a high site with hull fan `x … z`, let `s` be the second ray and
`t` the second-to-last ray. Then the fan is narrow, or the first gap plus the last gap is below
`u`. -/
theorem vertex_bound {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hQ3 : 3 ≤ Q.card)
    (hdel : ∀ y ∈ Q, ∀ w, ¬ isSharp n (Q.erase y) w) {v x z s t : ℂ} (hv : v ∈ Q) (hx : x ∈ Q)
    (hz : z ∈ Q) (hxv : x ≠ v) (hzv : z ≠ v)
    (hfan : ∀ y ∈ Q, y ≠ v → 0 ≤ Complex.arg ((y - v) / (x - v)) ∧
      Complex.arg ((y - v) / (x - v)) ≤ Complex.arg ((z - v) / (x - v)))
    (hs : ∀ y ∈ Q, y ≠ v → y ≠ x →
      Complex.arg ((s - v) / (x - v)) ≤ Complex.arg ((y - v) / (x - v)))
    (ht : ∀ y ∈ Q, y ≠ v → y ≠ z →
      Complex.arg ((y - v) / (x - v)) ≤ Complex.arg ((t - v) / (x - v)))
    (hhigh : n - 3 ≤ siteSlotCount n Q v) :
    Complex.arg ((z - v) / (x - v)) < 2 * (π / n) ∨
    Complex.arg ((s - v) / (x - v)) +
      (Complex.arg ((z - v) / (x - v)) - Complex.arg ((t - v) / (x - v))) < π / n := by
  rcases high_fan_trimmed hn hB hQ3 hdel hv hx hz hxv hzv hfan hhigh with h | ⟨y₁, hy₁, y₂, hy₂,
    hy₁v, hy₂v, hy₁x, hy₂z, -, -, hbud⟩
  · exact Or.inl h
  · right
    have := hs y₁ hy₁ hy₁v hy₁x
    have := ht y₂ hy₂ hy₂v hy₂z
    linarith

/-- Sorting five points by an injective real key. -/
theorem exists_sorted {m : ℕ} {T : Finset ℂ} (hT : T.card = m) (f : ℂ → ℝ)
    (hf : Set.InjOn f T) :
    ∃ w : Fin m → ℂ, (∀ i, w i ∈ T) ∧ StrictMono (fun i => f (w i)) ∧
      ∀ y ∈ T, ∃ i, y = w i := by
  have hS : (T.image f).card = m := by rw [Finset.card_image_of_injOn hf, hT]
  set e := (T.image f).orderEmbOfFin hS
  have hmem : ∀ i, ∃ w ∈ T, f w = e i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem (T.image f) hS i)
  choose w hwT hwe using hmem
  refine ⟨w, hwT, fun i j hij => by simp only [hwe]; exact e.strictMono hij, fun y hy => ?_⟩
  have : f y ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f hy
  obtain ⟨i, hi⟩ := this
  exact ⟨i, hf hy (hwT i) (by rw [hwe, hi])⟩

theorem im_pos_of_arg_mem {z : ℂ} (h0 : 0 < Complex.arg z) (h1 : Complex.arg z < π) :
    0 < z.im := by
  by_contra hn
  push Not at hn
  have him : z.im = 0 := le_antisymm hn (Complex.arg_nonneg_iff.mp h0.le)
  have hre : 0 ≤ z.re := (Complex.arg_lt_pi_iff.mp h1).resolve_right (not_not.mpr him)
  have := Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩
  linarith

/-- Rays sorted by argument inside a half-plane are counterclockwise. -/
theorem ccw_of_arg_lt {v x a b : ℂ} (hx : x ≠ v) (ha : a ≠ v) (hb : b ≠ v)
    (h0 : 0 ≤ Complex.arg ((a - v) / (x - v)))
    (hab : Complex.arg ((a - v) / (x - v)) < Complex.arg ((b - v) / (x - v)))
    (h1 : Complex.arg ((b - v) / (x - v)) < π) : ccw v a b := by
  have hpi := Real.pi_pos
  have x0 : x - v ≠ 0 := sub_ne_zero.mpr hx
  have a0 : a - v ≠ 0 := sub_ne_zero.mpr ha
  have b0 : b - v ≠ 0 := sub_ne_zero.mpr hb
  have hc := Complex.arg_div_coe_angle (div_ne_zero b0 x0) (div_ne_zero a0 x0)
  rw [show (b - v) / (x - v) / ((a - v) / (x - v)) = (b - v) / (a - v) by field_simp,
    ← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hc
  obtain ⟨k, hk⟩ := hc
  have l1 := Complex.neg_pi_lt_arg ((b - v) / (a - v))
  have l2 := Complex.arg_le_pi ((b - v) / (a - v))
  have hk1 : (k : ℝ) < 1 := by by_contra h; push Not at h; nlinarith
  have hk2 : (-1 : ℝ) < k := by by_contra h; push Not at h; nlinarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk; push_cast at hk
  exact im_pos_of_arg_mem (by linarith) (by linarith)

theorem ang_self {p a : ℂ} (h : a ≠ p) : ang p a a = 0 := by
  unfold ang; rw [div_self (sub_ne_zero.mpr h), Complex.arg_one]

theorem ang_mem {p a b : ℂ} (h : ccw p a b) : 0 < ang p a b ∧ ang p a b < π :=
  arg_mem_of_im_pos h

/-- **Vertex of a sorted fan.** A high site `p` whose other sites are `a₀ … a₄` in
counterclockwise order: narrow, or the first plus the last angular gap is below `u`. -/
theorem sorted_vertex {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hQ3 : 3 ≤ Q.card)
    (hdel : ∀ y ∈ Q, ∀ w, ¬ isSharp n (Q.erase y) w) {p a₀ a₁ a₂ a₃ a₄ : ℂ} (hp : p ∈ Q)
    (h₀ : a₀ ∈ Q) (h₄ : a₄ ∈ Q)
    (c01 : ccw p a₀ a₁) (c02 : ccw p a₀ a₂) (c03 : ccw p a₀ a₃) (c04 : ccw p a₀ a₄)
    (c12 : ccw p a₁ a₂) (c23 : ccw p a₂ a₃) (c34 : ccw p a₃ a₄)
    (hcov : ∀ y ∈ Q, y = p ∨ y = a₀ ∨ y = a₁ ∨ y = a₂ ∨ y = a₃ ∨ y = a₄)
    (hhigh : n - 3 ≤ siteSlotCount n Q p) :
    ang p a₀ a₄ < 2 * (π / n) ∨ ang p a₀ a₁ + ang p a₃ a₄ < π / n := by
  obtain ⟨h0p, -, -⟩ := ccw_ne c01
  obtain ⟨-, h4p, -⟩ := ccw_ne c04
  have e0 := ang_self h0p
  have f2 := ccw_fan_add c01 c12 c02
  have f3 := ccw_fan_add c02 c23 c03
  have f4 := ccw_fan_add c03 c34 c04
  have m1 := (ang_mem c01).1
  have m12 := (ang_mem c12).1
  have m23 := (ang_mem c23).1
  have m34 := (ang_mem c34).1
  unfold ang at e0 f2 f3 f4 m1 m12 m23 m34 ⊢
  have key := vertex_bound hn hB hQ3 hdel (s := a₁) (t := a₃) hp h₀ h₄ h0p h4p ?_ ?_ ?_ hhigh
  · rcases key with k | k
    · exact Or.inl k
    · right; linarith
  · intro y hy hyp
    rcases hcov y hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hyp
    all_goals constructor <;> linarith
  · intro y hy hyp hy0
    rcases hcov y hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hyp
    · exact absurd rfl hy0
    all_goals linarith
  · intro y hy hyp hy4
    rcases hcov y hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hyp
    any_goals linarith
    exact absurd rfl hy4

theorem hex_budget {u pp φ0 φ1 φ2 φ3 φ4 φ5 P0 P1 P2 P3 P4 P5 : ℝ} (h6 : 6 * u ≤ pp)
    (_hu : 0 < u) (hφ : φ0 + φ1 + φ2 + φ3 + φ4 + φ5 = 4 * pp)
    (hP : P0 + P1 + P2 + P3 + P4 + P5 = 2 * pp)
    (_q0 : 0 ≤ P0) (_q1 : 0 ≤ P1) (_q2 : 0 ≤ P2) (_q3 : 0 ≤ P3) (_q4 : 0 ≤ P4) (_q5 : 0 ≤ P5)
    (r0 : P0 ≤ φ0) (r1 : P1 ≤ φ1) (r2 : P2 ≤ φ2) (r3 : P3 ≤ φ3) (r4 : P4 ≤ φ4) (r5 : P5 ≤ φ5)
    (b0 : φ0 < pp - u) (b1 : φ1 < pp - u) (b2 : φ2 < pp - u) (b3 : φ3 < pp - u) (b4 : φ4 < pp - u)
    (b5 : φ5 < pp - u)
    (h0 : φ0 < 2 * u ∨ P0 < u) (h1 : φ1 < 2 * u ∨ P1 < u) (h2 : φ2 < 2 * u ∨ P2 < u)
    (h3 : φ3 < 2 * u ∨ P3 < u) (h4 : φ4 < 2 * u ∨ P4 < u) : False := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith

theorem sorted_gaps {p a₀ a₁ a₂ a₃ a₄ : ℂ}
    (c01 : ccw p a₀ a₁) (c02 : ccw p a₀ a₂) (c03 : ccw p a₀ a₃) (c04 : ccw p a₀ a₄)
    (c12 : ccw p a₁ a₂) (c23 : ccw p a₂ a₃) (c34 : ccw p a₃ a₄) :
    ang p a₀ a₁ + ang p a₃ a₄ < ang p a₀ a₄ ∧ 0 < ang p a₀ a₁ ∧ 0 < ang p a₃ a₄ := by
  have f2 := ccw_fan_add c01 c12 c02
  have f3 := ccw_fan_add c02 c23 c03
  have f4 := ccw_fan_add c03 c34 c04
  have m1 := (ang_mem c01).1
  have m12 := (ang_mem c12).1
  have m23 := (ang_mem c23).1
  have m34 := (ang_mem c34).1
  unfold ang at *
  refine ⟨by linarith, m1, m34⟩

theorem ang_lt {n : ℕ} {Q : Finset ℂ} (hB : Crossing.StrictAngleBound (π / n) Q) {p a b : ℂ}
    (hp : p ∈ Q) (ha : a ∈ Q) (hb : b ∈ Q) (h : ccw p a b) : ang p a b < π - π / n := by
  obtain ⟨hap, hbp, hab⟩ := ccw_ne h
  have k := hB b hb p hp a ha hbp hap (Ne.symm hab)
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    Complex.angle_eq_abs_arg (sub_ne_zero.mpr hbp) (sub_ne_zero.mpr hap)] at k
  have hm := (ang_mem h).1
  unfold ang at hm ⊢
  rwa [abs_of_pos hm] at k

/-- **Hexagon case.** Five high vertices of a strictly convex hexagon: the interior angles sum
to `4π`, the first-plus-last gaps sum to `2π` (ear triangles), and the per-vertex bounds leave
no room for `n ≥ 6`. -/
theorem hexagon_case_false {n : ℕ} (hn : 6 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hQ3 : 3 ≤ Q.card)
    (hdel : ∀ y ∈ Q, ∀ w, ¬ isSharp n (Q.erase y) w) (V : Fin 6 → ℂ)
    (hV : ∀ i j k : Fin 6, i < j → j < k → ccw (V i) (V j) (V k))
    (hVQ : ∀ i, V i ∈ Q) (hQV : ∀ y ∈ Q, ∃ i, y = V i) (m : Fin 6)
    (hhigh : ∀ i, i ≠ m → n - 3 ≤ siteSlotCount n Q (V i)) : False := by
  have hn4 : 4 ≤ n := by omega
  have hu : 0 < π / n := div_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))
  have h6u : 6 * (π / n) ≤ π := by
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    rw [show 6 * (π / n) = π * (6 / n) by ring]
    exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hnpos).mpr hn')
  have c := fun (i j k : Fin 6) (hc : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)) =>
    ccw_cyc V hV i j k hc
  have sums := hexagon_angle_sums V hV
  have g0 := sorted_gaps (c 0 1 2 (by decide)) (c 0 1 3 (by decide)) (c 0 1 4 (by decide)) (c 0 1 5 (by decide)) (c 0 2 3 (by decide)) (c 0 3 4 (by decide)) (c 0 4 5 (by decide))
  have b0 := ang_lt hB (hVQ 0) (hVQ 1) (hVQ 5) (c 0 1 5 (by decide))
  have e0 := ccw_angle_sum (c 0 1 2 (by decide))
  have cov0 : ∀ y ∈ Q, y = V 0 ∨ y = V 1 ∨ y = V 2 ∨ y = V 3 ∨ y = V 4 ∨ y = V 5 := by
    intro y hy
    obtain ⟨j, rfl⟩ := hQV y hy
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))
  have v0 : n - 3 ≤ siteSlotCount n Q (V 0) → ang (V 0) (V 1) (V 5) < 2 * (π / n) ∨ ang (V 0) (V 1) (V 2) + ang (V 0) (V 4) (V 5) < π / n := fun hh =>
    sorted_vertex hn4 hB hQ3 hdel (hVQ 0) (hVQ 1) (hVQ 5) (c 0 1 2 (by decide)) (c 0 1 3 (by decide)) (c 0 1 4 (by decide)) (c 0 1 5 (by decide)) (c 0 2 3 (by decide)) (c 0 3 4 (by decide)) (c 0 4 5 (by decide)) cov0 hh
  have g1 := sorted_gaps (c 1 2 3 (by decide)) (c 1 2 4 (by decide)) (c 1 2 5 (by decide)) (c 1 2 0 (by decide)) (c 1 3 4 (by decide)) (c 1 4 5 (by decide)) (c 1 5 0 (by decide))
  have b1 := ang_lt hB (hVQ 1) (hVQ 2) (hVQ 0) (c 1 2 0 (by decide))
  have e1 := ccw_angle_sum (c 1 2 3 (by decide))
  have cov1 : ∀ y ∈ Q, y = V 1 ∨ y = V 2 ∨ y = V 3 ∨ y = V 4 ∨ y = V 5 ∨ y = V 0 := by
    intro y hy
    obtain ⟨j, rfl⟩ := hQV y hy
    fin_cases j
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have v1 : n - 3 ≤ siteSlotCount n Q (V 1) → ang (V 1) (V 2) (V 0) < 2 * (π / n) ∨ ang (V 1) (V 2) (V 3) + ang (V 1) (V 5) (V 0) < π / n := fun hh =>
    sorted_vertex hn4 hB hQ3 hdel (hVQ 1) (hVQ 2) (hVQ 0) (c 1 2 3 (by decide)) (c 1 2 4 (by decide)) (c 1 2 5 (by decide)) (c 1 2 0 (by decide)) (c 1 3 4 (by decide)) (c 1 4 5 (by decide)) (c 1 5 0 (by decide)) cov1 hh
  have g2 := sorted_gaps (c 2 3 4 (by decide)) (c 2 3 5 (by decide)) (c 2 3 0 (by decide)) (c 2 3 1 (by decide)) (c 2 4 5 (by decide)) (c 2 5 0 (by decide)) (c 2 0 1 (by decide))
  have b2 := ang_lt hB (hVQ 2) (hVQ 3) (hVQ 1) (c 2 3 1 (by decide))
  have e2 := ccw_angle_sum (c 2 3 4 (by decide))
  have cov2 : ∀ y ∈ Q, y = V 2 ∨ y = V 3 ∨ y = V 4 ∨ y = V 5 ∨ y = V 0 ∨ y = V 1 := by
    intro y hy
    obtain ⟨j, rfl⟩ := hQV y hy
    fin_cases j
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have v2 : n - 3 ≤ siteSlotCount n Q (V 2) → ang (V 2) (V 3) (V 1) < 2 * (π / n) ∨ ang (V 2) (V 3) (V 4) + ang (V 2) (V 0) (V 1) < π / n := fun hh =>
    sorted_vertex hn4 hB hQ3 hdel (hVQ 2) (hVQ 3) (hVQ 1) (c 2 3 4 (by decide)) (c 2 3 5 (by decide)) (c 2 3 0 (by decide)) (c 2 3 1 (by decide)) (c 2 4 5 (by decide)) (c 2 5 0 (by decide)) (c 2 0 1 (by decide)) cov2 hh
  have g3 := sorted_gaps (c 3 4 5 (by decide)) (c 3 4 0 (by decide)) (c 3 4 1 (by decide)) (c 3 4 2 (by decide)) (c 3 5 0 (by decide)) (c 3 0 1 (by decide)) (c 3 1 2 (by decide))
  have b3 := ang_lt hB (hVQ 3) (hVQ 4) (hVQ 2) (c 3 4 2 (by decide))
  have e3 := ccw_angle_sum (c 3 4 5 (by decide))
  have cov3 : ∀ y ∈ Q, y = V 3 ∨ y = V 4 ∨ y = V 5 ∨ y = V 0 ∨ y = V 1 ∨ y = V 2 := by
    intro y hy
    obtain ⟨j, rfl⟩ := hQV y hy
    fin_cases j
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have v3 : n - 3 ≤ siteSlotCount n Q (V 3) → ang (V 3) (V 4) (V 2) < 2 * (π / n) ∨ ang (V 3) (V 4) (V 5) + ang (V 3) (V 1) (V 2) < π / n := fun hh =>
    sorted_vertex hn4 hB hQ3 hdel (hVQ 3) (hVQ 4) (hVQ 2) (c 3 4 5 (by decide)) (c 3 4 0 (by decide)) (c 3 4 1 (by decide)) (c 3 4 2 (by decide)) (c 3 5 0 (by decide)) (c 3 0 1 (by decide)) (c 3 1 2 (by decide)) cov3 hh
  have g4 := sorted_gaps (c 4 5 0 (by decide)) (c 4 5 1 (by decide)) (c 4 5 2 (by decide)) (c 4 5 3 (by decide)) (c 4 0 1 (by decide)) (c 4 1 2 (by decide)) (c 4 2 3 (by decide))
  have b4 := ang_lt hB (hVQ 4) (hVQ 5) (hVQ 3) (c 4 5 3 (by decide))
  have e4 := ccw_angle_sum (c 4 5 0 (by decide))
  have cov4 : ∀ y ∈ Q, y = V 4 ∨ y = V 5 ∨ y = V 0 ∨ y = V 1 ∨ y = V 2 ∨ y = V 3 := by
    intro y hy
    obtain ⟨j, rfl⟩ := hQV y hy
    fin_cases j
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have v4 : n - 3 ≤ siteSlotCount n Q (V 4) → ang (V 4) (V 5) (V 3) < 2 * (π / n) ∨ ang (V 4) (V 5) (V 0) + ang (V 4) (V 2) (V 3) < π / n := fun hh =>
    sorted_vertex hn4 hB hQ3 hdel (hVQ 4) (hVQ 5) (hVQ 3) (c 4 5 0 (by decide)) (c 4 5 1 (by decide)) (c 4 5 2 (by decide)) (c 4 5 3 (by decide)) (c 4 0 1 (by decide)) (c 4 1 2 (by decide)) (c 4 2 3 (by decide)) cov4 hh
  have g5 := sorted_gaps (c 5 0 1 (by decide)) (c 5 0 2 (by decide)) (c 5 0 3 (by decide)) (c 5 0 4 (by decide)) (c 5 1 2 (by decide)) (c 5 2 3 (by decide)) (c 5 3 4 (by decide))
  have b5 := ang_lt hB (hVQ 5) (hVQ 0) (hVQ 4) (c 5 0 4 (by decide))
  have e5 := ccw_angle_sum (c 5 0 1 (by decide))
  have cov5 : ∀ y ∈ Q, y = V 5 ∨ y = V 0 ∨ y = V 1 ∨ y = V 2 ∨ y = V 3 ∨ y = V 4 := by
    intro y hy
    obtain ⟨j, rfl⟩ := hQV y hy
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))
    · exact Or.inl rfl
  have v5 : n - 3 ≤ siteSlotCount n Q (V 5) → ang (V 5) (V 0) (V 4) < 2 * (π / n) ∨ ang (V 5) (V 0) (V 1) + ang (V 5) (V 3) (V 4) < π / n := fun hh =>
    sorted_vertex hn4 hB hQ3 hdel (hVQ 5) (hVQ 0) (hVQ 4) (c 5 0 1 (by decide)) (c 5 0 2 (by decide)) (c 5 0 3 (by decide)) (c 5 0 4 (by decide)) (c 5 1 2 (by decide)) (c 5 2 3 (by decide)) (c 5 3 4 (by decide)) cov5 hh
  have hPsum : (ang (V 0) (V 1) (V 2) + ang (V 0) (V 4) (V 5)) + (ang (V 1) (V 2) (V 3) + ang (V 1) (V 5) (V 0)) + (ang (V 2) (V 3) (V 4) + ang (V 2) (V 0) (V 1)) + (ang (V 3) (V 4) (V 5) + ang (V 3) (V 1) (V 2)) + (ang (V 4) (V 5) (V 0) + ang (V 4) (V 2) (V 3)) + (ang (V 5) (V 0) (V 1) + ang (V 5) (V 3) (V 4)) = 2 * π := by
    have s1 := sums.1
    unfold ang at s1 ⊢
    linarith [e0, e1, e2, e3, e4, e5]
  fin_cases m
  · have w1 := v1 (hhigh 1 (by decide)); have w2 := v2 (hhigh 2 (by decide)); have w3 := v3 (hhigh 3 (by decide)); have w4 := v4 (hhigh 4 (by decide)); have w5 := v5 (hhigh 5 (by decide))
    exact hex_budget h6u hu (by linarith [sums.1]) (by linarith [hPsum]) (add_pos g1.2.1 g1.2.2).le (add_pos g2.2.1 g2.2.2).le (add_pos g3.2.1 g3.2.2).le (add_pos g4.2.1 g4.2.2).le (add_pos g5.2.1 g5.2.2).le (add_pos g0.2.1 g0.2.2).le g1.1.le g2.1.le g3.1.le g4.1.le g5.1.le g0.1.le b1 b2 b3 b4 b5 b0 w1 w2 w3 w4 w5
  · have w2 := v2 (hhigh 2 (by decide)); have w3 := v3 (hhigh 3 (by decide)); have w4 := v4 (hhigh 4 (by decide)); have w5 := v5 (hhigh 5 (by decide)); have w0 := v0 (hhigh 0 (by decide))
    exact hex_budget h6u hu (by linarith [sums.1]) (by linarith [hPsum]) (add_pos g2.2.1 g2.2.2).le (add_pos g3.2.1 g3.2.2).le (add_pos g4.2.1 g4.2.2).le (add_pos g5.2.1 g5.2.2).le (add_pos g0.2.1 g0.2.2).le (add_pos g1.2.1 g1.2.2).le g2.1.le g3.1.le g4.1.le g5.1.le g0.1.le g1.1.le b2 b3 b4 b5 b0 b1 w2 w3 w4 w5 w0
  · have w3 := v3 (hhigh 3 (by decide)); have w4 := v4 (hhigh 4 (by decide)); have w5 := v5 (hhigh 5 (by decide)); have w0 := v0 (hhigh 0 (by decide)); have w1 := v1 (hhigh 1 (by decide))
    exact hex_budget h6u hu (by linarith [sums.1]) (by linarith [hPsum]) (add_pos g3.2.1 g3.2.2).le (add_pos g4.2.1 g4.2.2).le (add_pos g5.2.1 g5.2.2).le (add_pos g0.2.1 g0.2.2).le (add_pos g1.2.1 g1.2.2).le (add_pos g2.2.1 g2.2.2).le g3.1.le g4.1.le g5.1.le g0.1.le g1.1.le g2.1.le b3 b4 b5 b0 b1 b2 w3 w4 w5 w0 w1
  · have w4 := v4 (hhigh 4 (by decide)); have w5 := v5 (hhigh 5 (by decide)); have w0 := v0 (hhigh 0 (by decide)); have w1 := v1 (hhigh 1 (by decide)); have w2 := v2 (hhigh 2 (by decide))
    exact hex_budget h6u hu (by linarith [sums.1]) (by linarith [hPsum]) (add_pos g4.2.1 g4.2.2).le (add_pos g5.2.1 g5.2.2).le (add_pos g0.2.1 g0.2.2).le (add_pos g1.2.1 g1.2.2).le (add_pos g2.2.1 g2.2.2).le (add_pos g3.2.1 g3.2.2).le g4.1.le g5.1.le g0.1.le g1.1.le g2.1.le g3.1.le b4 b5 b0 b1 b2 b3 w4 w5 w0 w1 w2
  · have w5 := v5 (hhigh 5 (by decide)); have w0 := v0 (hhigh 0 (by decide)); have w1 := v1 (hhigh 1 (by decide)); have w2 := v2 (hhigh 2 (by decide)); have w3 := v3 (hhigh 3 (by decide))
    exact hex_budget h6u hu (by linarith [sums.1]) (by linarith [hPsum]) (add_pos g5.2.1 g5.2.2).le (add_pos g0.2.1 g0.2.2).le (add_pos g1.2.1 g1.2.2).le (add_pos g2.2.1 g2.2.2).le (add_pos g3.2.1 g3.2.2).le (add_pos g4.2.1 g4.2.2).le g5.1.le g0.1.le g1.1.le g2.1.le g3.1.le g4.1.le b5 b0 b1 b2 b3 b4 w5 w0 w1 w2 w3
  · have w0 := v0 (hhigh 0 (by decide)); have w1 := v1 (hhigh 1 (by decide)); have w2 := v2 (hhigh 2 (by decide)); have w3 := v3 (hhigh 3 (by decide)); have w4 := v4 (hhigh 4 (by decide))
    exact hex_budget h6u hu (by linarith [sums.1]) (by linarith [hPsum]) (add_pos g0.2.1 g0.2.2).le (add_pos g1.2.1 g1.2.2).le (add_pos g2.2.1 g2.2.2).le (add_pos g3.2.1 g3.2.2).le (add_pos g4.2.1 g4.2.2).le (add_pos g5.2.1 g5.2.2).le g0.1.le g1.1.le g2.1.le g3.1.le g4.1.le g5.1.le b0 b1 b2 b3 b4 b5 w0 w1 w2 w3 w4

/-- **Ear enlargement bound.** Angles `a₀ … a₄` at the interior site between consecutive
pentagon vertices sum to `2π`, each below `π - u`. Ear `k` costs `e_k = a_k + a_{k+1} - π` when
`O` lies in it and `0` otherwise. The total cost is below `π - u`. -/
theorem ear_loss_bound {u pp a0 a1 a2 a3 a4 e0 e1 e2 e3 e4 : ℝ} (hu : 0 < u)
    (hsum : a0 + a1 + a2 + a3 + a4 = 2 * pp)
    (l0 : 0 < a0) (l1 : 0 < a1) (l2 : 0 < a2) (l3 : 0 < a3) (l4 : 0 < a4)
    (m0 : a0 < pp - u) (m1 : a1 < pp - u) (m2 : a2 < pp - u) (m3 : a3 < pp - u)
    (m4 : a4 < pp - u)
    (h0 : e0 = 0 ∨ e0 = a0 + a1 - pp) (h1 : e1 = 0 ∨ e1 = a1 + a2 - pp)
    (h2 : e2 = 0 ∨ e2 = a2 + a3 - pp) (h3 : e3 = 0 ∨ e3 = a3 + a4 - pp)
    (h4 : e4 = 0 ∨ e4 = a4 + a0 - pp) : e0 + e1 + e2 + e3 + e4 < pp - u := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith

/-- **Pentagon budget, gap form.** Five high pentagon vertices, interior angles summing to `3π`,
first-plus-last gaps summing to `2π - E` with `E < π - u`: impossible when `6u ≤ π`. -/
theorem pent_budget {u pp E φ0 φ1 φ2 φ3 φ4 P0 P1 P2 P3 P4 : ℝ} (h6 : 6 * u ≤ pp)
    (_hu : 0 < u) (hφ : φ0 + φ1 + φ2 + φ3 + φ4 = 3 * pp)
    (hP : P0 + P1 + P2 + P3 + P4 = 2 * pp - E) (hE : E < pp - u)
    (_q0 : 0 ≤ P0) (_q1 : 0 ≤ P1) (_q2 : 0 ≤ P2) (_q3 : 0 ≤ P3) (_q4 : 0 ≤ P4)
    (r0 : P0 ≤ φ0) (r1 : P1 ≤ φ1) (r2 : P2 ≤ φ2) (r3 : P3 ≤ φ3) (r4 : P4 ≤ φ4)
    (b0 : φ0 < pp - u) (b1 : φ1 < pp - u) (b2 : φ2 < pp - u) (b3 : φ3 < pp - u)
    (b4 : φ4 < pp - u)
    (h0 : φ0 < 2 * u ∨ P0 < u) (h1 : φ1 < 2 * u ∨ P1 < u) (h2 : φ2 < 2 * u ∨ P2 < u)
    (h3 : φ3 < 2 * u ∨ P3 < u) (h4 : φ4 < 2 * u ∨ P4 < u) : False := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith

/-- **Inside a triangle, left of an edge.** If `O` lies strictly inside the CCW triangle
`A B C`, and `A`, `B`, `C` lie weakly left of the directed line `p → q`, at least one strictly,
then `O` lies strictly left of it. -/
theorem ccw_of_inside {p q A B C O : ℂ} (h1 : ccw A B O) (h2 : ccw B C O) (h3 : ccw C A O)
    (kA : 0 ≤ ((A - p) / (q - p)).im) (kB : 0 ≤ ((B - p) / (q - p)).im)
    (kC : 0 ≤ ((C - p) / (q - p)).im)
    (hpos : 0 < ((A - p) / (q - p)).im + ((B - p) / (q - p)).im + ((C - p) / (q - p)).im) :
    ccw p q O := by
  have hq : q - p ≠ 0 := by
    intro e; rw [e] at hpos; simp at hpos
  have k1 := ccw_rotate (ccw_rotate h1)
  have k2 := ccw_rotate (ccw_rotate h2)
  have k3 := ccw_rotate (ccw_rotate h3)
  obtain ⟨hao, -, -⟩ := ccw_ne k1
  obtain ⟨hbo, hco, -⟩ := ccw_ne k2
  unfold ccw at k1 k2 k3 ⊢
  have e1 := cross_eq_im_div (A - O) (B - O)
  have e2 := cross_eq_im_div (B - O) (C - O)
  have e3 := cross_eq_im_div (C - O) (A - O)
  have p1 := mul_pos k1 (Complex.normSq_pos.mpr (sub_ne_zero.mpr hao))
  have p2 := mul_pos k2 (Complex.normSq_pos.mpr (sub_ne_zero.mpr hbo))
  have p3 := mul_pos k3 (Complex.normSq_pos.mpr (sub_ne_zero.mpr hco))
  set la := (B - O).re * (C - O).im - (B - O).im * (C - O).re
  set lb := (C - O).re * (A - O).im - (C - O).im * (A - O).re
  set lc := (A - O).re * (B - O).im - (A - O).im * (B - O).re
  have hla : 0 < la := by rw [e2]; exact p2
  have hlb : 0 < lb := by rw [e3]; exact p3
  have hlc : 0 < lc := by rw [e1]; exact p1
  have hrel : (la : ℂ) * (A - O) + (lb : ℂ) * (B - O) + (lc : ℂ) * (C - O) = 0 := by
    apply Complex.ext <;> simp [la, lb, lc] <;> ring
  have key : (la : ℂ) * ((A - p) / (q - p)) + (lb : ℂ) * ((B - p) / (q - p)) +
      (lc : ℂ) * ((C - p) / (q - p)) = ((la + lb + lc : ℝ) : ℂ) * ((O - p) / (q - p)) := by
    field_simp
    push_cast
    linear_combination hrel
  have him := congrArg Complex.im key
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] at him
  by_contra hn
  push Not at hn
  have : 0 < la * ((A - p) / (q - p)).im + lb * ((B - p) / (q - p)).im +
      lc * ((C - p) / (q - p)).im := by
    rcases lt_or_eq_of_le kA with ha | ha
    · nlinarith [mul_nonneg hlb.le kB, mul_nonneg hlc.le kC]
    rcases lt_or_eq_of_le kB with hb | hb
    · nlinarith [mul_nonneg hla.le kA, mul_nonneg hlc.le kC]
    · have hc : 0 < ((C - p) / (q - p)).im := by linarith
      nlinarith [mul_nonneg hla.le kA, mul_nonneg hlb.le kB]
  nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨(add_pos (add_pos hla hlb) hlc).le, hn⟩)]

/-- **Edge of a polygon around an inside site.** `O` strictly inside the CCW triangle `A B C`,
each of `A`, `B`, `C` an endpoint of the directed edge `p → q` or strictly left of it: then `O`
is strictly left of the edge. -/
theorem ccw_edge_of_inside {p q A B C O : ℂ} (h1 : ccw A B O) (h2 : ccw B C O) (h3 : ccw C A O)
    (hqp : q ≠ p) (hA : A = p ∨ A = q ∨ ccw p q A) (hB : B = p ∨ B = q ∨ ccw p q B)
    (hC : C = p ∨ C = q ∨ ccw p q C) : ccw p q O := by
  have hAB := (ccw_ne h1).1
  have hBC := (ccw_ne h2).1
  have hCA := (ccw_ne h3).1
  have nn : ∀ x, (x = p ∨ x = q ∨ ccw p q x) → 0 ≤ ((x - p) / (q - p)).im := by
    intro x hx
    rcases hx with rfl | rfl | hx
    · simp
    · rw [div_self (sub_ne_zero.mpr hqp)]; simp
    · exact hx.le
  have nA := nn A hA
  have nB := nn B hB
  have nC := nn C hC
  refine ccw_of_inside h1 h2 h3 nA nB nC ?_
  unfold ccw at hA hB hC
  rcases hA with rfl | rfl | hA <;> rcases hB with rfl | rfl | hB <;>
    rcases hC with rfl | rfl | hC <;>
    first | exact absurd rfl hAB | exact absurd rfl hBC | exact absurd rfl hCA | linarith

/-- **Ear split.** Consecutive convex vertices `a, b, c` and a site `O` left of both edges. The
first gap at `a` and the last gap at `c` inside ear `b` sum to `π` minus the interior angle at
`b`, minus the ear cost `e` when `O` lies in the ear. -/
theorem ear_split {a b c O : ℂ} (habc : ccw a b c) (hab : ccw a b O) (hbc : ccw b c O)
    (hside : ((c - a) / (O - a)).im ≠ 0) :
    ∃ F L e : ℝ, F + L + ang b c a + e = π ∧ (e = 0 ∨ e = ang O a b + ang O b c - π) ∧
      ((ccw a O c ∧ F = ang a b O ∧ L = ang c O b) ∨
        (ccw a c O ∧ F = ang a b c ∧ L = ang c a b)) := by
  rcases ccw_or_swap hside with h | h
  · refine ⟨ang a b O, ang c O b, ang O a b + ang O b c - π, ?_, Or.inr rfl,
      Or.inl ⟨h, rfl, rfl⟩⟩
    have t1 := ccw_angle_sum hab
    have t2 := ccw_angle_sum hbc
    have f := ccw_fan_add hbc (ccw_rotate hab) (ccw_rotate habc)
    unfold ang
    linarith
  · refine ⟨ang a b c, ang c a b, 0, ?_, Or.inl rfl, Or.inr ⟨h, rfl, rfl⟩⟩
    have t := ccw_angle_sum habc
    unfold ang
    linarith

/-- **Pentagon vertex.** A high pentagon vertex `p`, the other vertices `b₁ … b₄` in CCW order,
the interior site `O` left of both edges at `p`. The first gap `F` (inside ear `b₁`) and the
last gap `L` (inside ear `b₄`) obey the sorted-fan bound. Both ears cannot hold `O`. -/
theorem pent_vertex {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hQ3 : 3 ≤ Q.card)
    (hdel : ∀ y ∈ Q, ∀ w, ¬ isSharp n (Q.erase y) w) {p b₁ b₂ b₃ b₄ O : ℂ} {F L F' L' : ℝ}
    (hp : p ∈ Q) (h₁ : b₁ ∈ Q) (h₄ : b₄ ∈ Q)
    (c12 : ccw p b₁ b₂) (c13 : ccw p b₁ b₃) (c14 : ccw p b₁ b₄) (c23 : ccw p b₂ b₃)
    (c34 : ccw p b₃ b₄) (e1 : ccw p b₁ O) (e4 : ccw p O b₄)
    (D1 : (ccw p O b₂ ∧ F = ang p b₁ O ∧ L' = ang b₂ O b₁) ∨
      (ccw p b₂ O ∧ F = ang p b₁ b₂ ∧ L' = ang b₂ p b₁))
    (D2 : (ccw b₃ O p ∧ F' = ang b₃ b₄ O ∧ L = ang p O b₄) ∨
      (ccw b₃ p O ∧ F' = ang b₃ b₄ p ∧ L = ang p b₃ b₄))
    (hcov : ∀ y ∈ Q, y = p ∨ y = b₁ ∨ y = b₂ ∨ y = b₃ ∨ y = b₄ ∨ y = O)
    (hhigh : n - 3 ≤ siteSlotCount n Q p) :
    (ang p b₁ b₄ < 2 * (π / n) ∨ F + L < π / n) ∧ 0 ≤ F + L ∧ F + L ≤ ang p b₁ b₄ := by
  rcases D1 with ⟨d1, rfl, -⟩ | ⟨d1, rfl, -⟩ <;> rcases D2 with ⟨d2, -, rfl⟩ | ⟨d2, -, rfl⟩
  · exfalso
    have k := ccw_rotate (ccw_rotate d2)
    have f1 := ccw_fan_add e1 d1 c12
    have f2 := ccw_fan_add c13 k e1
    have f3 := ccw_fan_add c12 c23 c13
    have m1 := (ang_mem d1).1
    have m2 := (ang_mem k).1
    have m3 := (ang_mem c23).1
    unfold ang at m1 m2 m3
    linarith
  · have g := sorted_gaps e1 c12 c13 c14 d1 c23 c34
    refine ⟨sorted_vertex hn hB hQ3 hdel hp h₁ h₄ e1 c12 c13 c14 d1 c23 c34 ?_ hhigh,
      (add_pos g.2.1 g.2.2).le, g.1.le⟩
    intro y hy
    rcases hcov y hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have k := ccw_rotate (ccw_rotate d2)
    have g := sorted_gaps c12 c13 e1 c14 c23 k e4
    refine ⟨sorted_vertex hn hB hQ3 hdel hp h₁ h₄ c12 c13 e1 c14 c23 k e4 ?_ hhigh,
      (add_pos g.2.1 g.2.2).le, g.1.le⟩
    intro y hy
    rcases hcov y hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have k := ccw_rotate d2
    have g := sorted_gaps c12 e1 c13 c14 d1 k c34
    refine ⟨sorted_vertex hn hB hQ3 hdel hp h₁ h₄ c12 e1 c13 c14 d1 k c34 ?_ hhigh,
      (add_pos g.2.1 g.2.2).le, g.1.le⟩
    intro y hy
    rcases hcov y hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Pentagon case.** Five high vertices of a strictly convex pentagon around a sixth site `O`
inside a triangle of pentagon vertices. `O` is left of every edge; the five angles at `O` sum to
`2π`; ear `k` holds `O` or not; the first-plus-last gaps sum to `2π - E` with ear cost
`E < π - u`; the per-vertex bounds leave no room for `n ≥ 6`. -/
theorem pentagon_case_false {n : ℕ} (hn : 6 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hQ3 : 3 ≤ Q.card)
    (hdel : ∀ y ∈ Q, ∀ w, ¬ isSharp n (Q.erase y) w) (P : Fin 5 → ℂ) (O : ℂ)
    (hP : ∀ i j k : Fin 5, i < j → j < k → ccw (P i) (P j) (P k))
    (hPQ : ∀ i, P i ∈ Q) (hOQ : O ∈ Q) (hQP : ∀ y ∈ Q, y = O ∨ ∃ i, y = P i)
    (hin : ∃ a c : Fin 5, ccw (P 0) (P a) O ∧ ccw (P a) (P c) O ∧ ccw (P c) (P 0) O)
    (hhigh : ∀ i, n - 3 ≤ siteSlotCount n Q (P i)) : False := by
  obtain ⟨a, c, h1, h2, h3⟩ := hin
  have hn4 : 4 ≤ n := by omega
  have hu : 0 < π / n := div_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))
  have h6u : 6 * (π / n) ≤ π := by
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    rw [show 6 * (π / n) = π * (6 / n) by ring]
    exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hnpos).mpr hn')
  have cc := fun (i j k : Fin 5) (hc : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)) =>
    ccw_cyc P hP i j k hc
  have q0 : ∀ b : Fin 5, P b = P 0 ∨ P b = P 1 ∨ ccw (P 0) (P 1) (P b) := by
    intro b; fin_cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (cc 0 1 2 (by decide)))
    · exact Or.inr (Or.inr (cc 0 1 3 (by decide)))
    · exact Or.inr (Or.inr (cc 0 1 4 (by decide)))
  have o0 : ccw (P 0) (P 1) O := ccw_edge_of_inside h1 h2 h3 (ccw_ne (cc 0 1 2 (by decide))).1 (q0 0) (q0 a) (q0 c)
  have q1 : ∀ b : Fin 5, P b = P 1 ∨ P b = P 2 ∨ ccw (P 1) (P 2) (P b) := by
    intro b; fin_cases b
    · exact Or.inr (Or.inr (cc 1 2 0 (by decide)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (cc 1 2 3 (by decide)))
    · exact Or.inr (Or.inr (cc 1 2 4 (by decide)))
  have o1 : ccw (P 1) (P 2) O := ccw_edge_of_inside h1 h2 h3 (ccw_ne (cc 1 2 3 (by decide))).1 (q1 0) (q1 a) (q1 c)
  have q2 : ∀ b : Fin 5, P b = P 2 ∨ P b = P 3 ∨ ccw (P 2) (P 3) (P b) := by
    intro b; fin_cases b
    · exact Or.inr (Or.inr (cc 2 3 0 (by decide)))
    · exact Or.inr (Or.inr (cc 2 3 1 (by decide)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (cc 2 3 4 (by decide)))
  have o2 : ccw (P 2) (P 3) O := ccw_edge_of_inside h1 h2 h3 (ccw_ne (cc 2 3 4 (by decide))).1 (q2 0) (q2 a) (q2 c)
  have q3 : ∀ b : Fin 5, P b = P 3 ∨ P b = P 4 ∨ ccw (P 3) (P 4) (P b) := by
    intro b; fin_cases b
    · exact Or.inr (Or.inr (cc 3 4 0 (by decide)))
    · exact Or.inr (Or.inr (cc 3 4 1 (by decide)))
    · exact Or.inr (Or.inr (cc 3 4 2 (by decide)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have o3 : ccw (P 3) (P 4) O := ccw_edge_of_inside h1 h2 h3 (ccw_ne (cc 3 4 0 (by decide))).1 (q3 0) (q3 a) (q3 c)
  have q4 : ∀ b : Fin 5, P b = P 4 ∨ P b = P 0 ∨ ccw (P 4) (P 0) (P b) := by
    intro b; fin_cases b
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (cc 4 0 1 (by decide)))
    · exact Or.inr (Or.inr (cc 4 0 2 (by decide)))
    · exact Or.inr (Or.inr (cc 4 0 3 (by decide)))
    · exact Or.inl rfl
  have o4 : ccw (P 4) (P 0) O := ccw_edge_of_inside h1 h2 h3 (ccw_ne (cc 4 0 1 (by decide))).1 (q4 0) (q4 a) (q4 c)
  obtain ⟨F0, G0, e0, s0, x0, d0⟩ := ear_split (cc 4 0 1 (by decide)) o4 o0
    (im_div_ne_zero' (by omega) hB (hPQ 4) hOQ (hPQ 1) (ccw_ne o4).2.1 (ccw_ne (cc 4 0 1 (by decide))).2.1 (ccw_ne o0).2.2.symm)
  obtain ⟨F1, G1, e1, s1, x1, d1⟩ := ear_split (cc 0 1 2 (by decide)) o0 o1
    (im_div_ne_zero' (by omega) hB (hPQ 0) hOQ (hPQ 2) (ccw_ne o0).2.1 (ccw_ne (cc 0 1 2 (by decide))).2.1 (ccw_ne o1).2.2.symm)
  obtain ⟨F2, G2, e2, s2, x2, d2⟩ := ear_split (cc 1 2 3 (by decide)) o1 o2
    (im_div_ne_zero' (by omega) hB (hPQ 1) hOQ (hPQ 3) (ccw_ne o1).2.1 (ccw_ne (cc 1 2 3 (by decide))).2.1 (ccw_ne o2).2.2.symm)
  obtain ⟨F3, G3, e3, s3, x3, d3⟩ := ear_split (cc 2 3 4 (by decide)) o2 o3
    (im_div_ne_zero' (by omega) hB (hPQ 2) hOQ (hPQ 4) (ccw_ne o2).2.1 (ccw_ne (cc 2 3 4 (by decide))).2.1 (ccw_ne o3).2.2.symm)
  obtain ⟨F4, G4, e4, s4, x4, d4⟩ := ear_split (cc 3 4 0 (by decide)) o3 o4
    (im_div_ne_zero' (by omega) hB (hPQ 3) hOQ (hPQ 0) (ccw_ne o3).2.1 (ccw_ne (cc 3 4 0 (by decide))).2.1 (ccw_ne o4).2.2.symm)
  have cov0 : ∀ y ∈ Q, y = P 0 ∨ y = P 1 ∨ y = P 2 ∨ y = P 3 ∨ y = P 4 ∨ y = O := by
    intro y hy
    rcases hQP y hy with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have v0 := pent_vertex hn4 hB hQ3 hdel (hPQ 0) (hPQ 1) (hPQ 4) (cc 0 1 2 (by decide)) (cc 0 1 3 (by decide)) (cc 0 1 4 (by decide)) (cc 0 2 3 (by decide)) (cc 0 3 4 (by decide)) o0 (ccw_rotate o4) d1 d4 cov0 (hhigh 0)
  have w0 := ang_lt hB (hPQ 0) (hPQ 1) (hPQ 4) (cc 0 1 4 (by decide))
  have cov1 : ∀ y ∈ Q, y = P 1 ∨ y = P 2 ∨ y = P 3 ∨ y = P 4 ∨ y = P 0 ∨ y = O := by
    intro y hy
    rcases hQP y hy with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · fin_cases j
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have v1 := pent_vertex hn4 hB hQ3 hdel (hPQ 1) (hPQ 2) (hPQ 0) (cc 1 2 3 (by decide)) (cc 1 2 4 (by decide)) (cc 1 2 0 (by decide)) (cc 1 3 4 (by decide)) (cc 1 4 0 (by decide)) o1 (ccw_rotate o0) d2 d0 cov1 (hhigh 1)
  have w1 := ang_lt hB (hPQ 1) (hPQ 2) (hPQ 0) (cc 1 2 0 (by decide))
  have cov2 : ∀ y ∈ Q, y = P 2 ∨ y = P 3 ∨ y = P 4 ∨ y = P 0 ∨ y = P 1 ∨ y = O := by
    intro y hy
    rcases hQP y hy with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · fin_cases j
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have v2 := pent_vertex hn4 hB hQ3 hdel (hPQ 2) (hPQ 3) (hPQ 1) (cc 2 3 4 (by decide)) (cc 2 3 0 (by decide)) (cc 2 3 1 (by decide)) (cc 2 4 0 (by decide)) (cc 2 0 1 (by decide)) o2 (ccw_rotate o1) d3 d1 cov2 (hhigh 2)
  have w2 := ang_lt hB (hPQ 2) (hPQ 3) (hPQ 1) (cc 2 3 1 (by decide))
  have cov3 : ∀ y ∈ Q, y = P 3 ∨ y = P 4 ∨ y = P 0 ∨ y = P 1 ∨ y = P 2 ∨ y = O := by
    intro y hy
    rcases hQP y hy with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · fin_cases j
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have v3 := pent_vertex hn4 hB hQ3 hdel (hPQ 3) (hPQ 4) (hPQ 2) (cc 3 4 0 (by decide)) (cc 3 4 1 (by decide)) (cc 3 4 2 (by decide)) (cc 3 0 1 (by decide)) (cc 3 1 2 (by decide)) o3 (ccw_rotate o2) d4 d2 cov3 (hhigh 3)
  have w3 := ang_lt hB (hPQ 3) (hPQ 4) (hPQ 2) (cc 3 4 2 (by decide))
  have cov4 : ∀ y ∈ Q, y = P 4 ∨ y = P 0 ∨ y = P 1 ∨ y = P 2 ∨ y = P 3 ∨ y = O := by
    intro y hy
    rcases hQP y hy with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · fin_cases j
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl rfl
  have v4 := pent_vertex hn4 hB hQ3 hdel (hPQ 4) (hPQ 0) (hPQ 3) (cc 4 0 1 (by decide)) (cc 4 0 2 (by decide)) (cc 4 0 3 (by decide)) (cc 4 1 2 (by decide)) (cc 4 2 3 (by decide)) o4 (ccw_rotate o3) d0 d3 cov4 (hhigh 4)
  have w4 := ang_lt hB (hPQ 4) (hPQ 0) (hPQ 3) (cc 4 0 3 (by decide))
  have t0 := ccw_angle_sum (ccw_rotate (ccw_rotate o0))
  have f0 := ccw_fan_add o0 (ccw_rotate o4) (cc 0 1 4 (by decide))
  have l0 := (ang_mem (ccw_rotate (ccw_rotate o0))).1
  have m0 := ang_lt hB hOQ (hPQ 0) (hPQ 1) (ccw_rotate (ccw_rotate o0))
  have t1 := ccw_angle_sum (ccw_rotate (ccw_rotate o1))
  have f1 := ccw_fan_add o1 (ccw_rotate o0) (cc 1 2 0 (by decide))
  have l1 := (ang_mem (ccw_rotate (ccw_rotate o1))).1
  have m1 := ang_lt hB hOQ (hPQ 1) (hPQ 2) (ccw_rotate (ccw_rotate o1))
  have t2 := ccw_angle_sum (ccw_rotate (ccw_rotate o2))
  have f2 := ccw_fan_add o2 (ccw_rotate o1) (cc 2 3 1 (by decide))
  have l2 := (ang_mem (ccw_rotate (ccw_rotate o2))).1
  have m2 := ang_lt hB hOQ (hPQ 2) (hPQ 3) (ccw_rotate (ccw_rotate o2))
  have t3 := ccw_angle_sum (ccw_rotate (ccw_rotate o3))
  have f3 := ccw_fan_add o3 (ccw_rotate o2) (cc 3 4 2 (by decide))
  have l3 := (ang_mem (ccw_rotate (ccw_rotate o3))).1
  have m3 := ang_lt hB hOQ (hPQ 3) (hPQ 4) (ccw_rotate (ccw_rotate o3))
  have t4 := ccw_angle_sum (ccw_rotate (ccw_rotate o4))
  have f4 := ccw_fan_add o4 (ccw_rotate o3) (cc 4 0 3 (by decide))
  have l4 := (ang_mem (ccw_rotate (ccw_rotate o4))).1
  have m4 := ang_lt hB hOQ (hPQ 4) (hPQ 0) (ccw_rotate (ccw_rotate o4))
  have sums := pentagon_angle_sums P hP
  have hα : ang O (P 0) (P 1) + ang O (P 1) (P 2) + ang O (P 2) (P 3) + ang O (P 3) (P 4) + ang O (P 4) (P 0) = 2 * π := by
    have s := sums.1
    unfold ang at s ⊢
    linarith [t0, t1, t2, t3, t4, f0, f1, f2, f3, f4]
  have hE := ear_loss_bound hu hα l0 l1 l2 l3 l4 m0 m1 m2 m3 m4 x1 x2 x3 x4 x0
  exact pent_budget h6u hu sums.1 (by linarith [s0, s1, s2, s3, s4, sums.1]) hE v0.2.1 v1.2.1 v2.2.1 v3.2.1 v4.2.1 v0.2.2 v1.2.2 v2.2.2 v3.2.2 v4.2.2 w0 w1 w2 w3 w4 v0.1 v1.1 v2.1 v3.1 v4.1

/-- **Five-high exclusion for `n ≥ 6`.** Sort the sites by argument around one high hull
vertex; the high sites are extreme, so the labelling is a convex hexagon, or a convex pentagon
of high sites around the one non-high site. -/
theorem sixFiveHighExclusion_ge6 (n : ℕ) (hn : 6 ≤ n) : SixFiveHighExclusion n := by
  intro Q hQ hB hns hdel H hHQ hH5
  by_contra hcon
  push Not at hcon
  have hn4 : 4 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hQ3 : 3 ≤ Q.card := by omega
  have hpi := Real.pi_pos
  obtain ⟨O, hOsd⟩ : ∃ O, Q \ H = {O} :=
    Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hHQ]; omega)
  have hOmem : O ∈ Q \ H := by rw [hOsd]; exact Finset.mem_singleton_self O
  have hOQ : O ∈ Q := (Finset.mem_sdiff.mp hOmem).1
  have hOH : O ∉ H := (Finset.mem_sdiff.mp hOmem).2
  have hrest : ∀ y ∈ Q, y ∉ H → y = O := by
    intro y hy hyH
    have : y ∈ Q \ H := Finset.mem_sdiff.mpr ⟨hy, hyH⟩
    rw [hOsd] at this
    exact Finset.mem_singleton.mp this
  obtain ⟨v₀, hv₀H⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  have hv₀ := hHQ hv₀H
  obtain ⟨x₀, hx₀, hx₀v⟩ := Finset.exists_mem_ne (show 1 < Q.card by omega) v₀
  obtain ⟨x, hx, z, hz, hxv, hzv, hfan⟩ := high_fan_exists hn4 hB hv₀ hx₀ hx₀v (hcon v₀ hv₀H)
  have hT5 : (Q.erase v₀).card = 5 := by rw [Finset.card_erase_of_mem hv₀]; omega
  have hinj : Set.InjOn (fun y => Complex.arg ((y - v₀) / (x - v₀))) (Q.erase v₀) := by
    intro a ha b hb e
    by_contra hne
    exact arg_ne_of_ne hn3 hB hv₀ (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hxv
      (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hne e
  obtain ⟨w, hwT, hwmono, hwsurj⟩ := exists_sorted hT5 _ hinj
  have hwQ : ∀ i, w i ∈ Q := fun i => Finset.mem_of_mem_erase (hwT i)
  have hwv : ∀ i, w i ≠ v₀ := fun i => Finset.ne_of_mem_erase (hwT i)
  have hwinj : Function.Injective w := fun i j e => hwmono.injective (by simp only [e])
  have hφ : Complex.arg ((z - v₀) / (x - v₀)) < π := by
    by_cases hxz : x = z
    · rw [hxz, div_self (sub_ne_zero.mpr hzv), Complex.arg_one]; exact hpi
    · exact Complex.arg_lt_pi_iff.mpr (Or.inr (im_div_ne_zero' hn3 hB hv₀ hx hz hxv hzv hxz))
  have hccw0 : ∀ i j, i < j → ccw v₀ (w i) (w j) := fun i j hij =>
    ccw_of_arg_lt hxv (hwv i) (hwv j) (hfan _ (hwQ i) (hwv i)).1 (hwmono hij)
      (lt_of_le_of_lt (hfan _ (hwQ j) (hwv j)).2 hφ)
  have hswap : ∀ i j k, i < j → j < k → ccw (w i) (w j) (w k) ∨ ccw (w i) (w k) (w j) :=
    fun i j k hij hjk => ccw_or_swap (im_div_ne_zero' hn3 hB (hwQ i) (hwQ j) (hwQ k)
      (fun e => hij.ne' (hwinj e)) (fun e => (hij.trans hjk).ne' (hwinj e))
      (fun e => hjk.ne (hwinj e)))
  have hmid : ∀ i j k, i < j → j < k → w j ∈ H → ccw (w i) (w j) (w k) := by
    intro i j k hij hjk hjH
    rcases hswap i j k hij hjk with h | h
    · exact h
    · have := slot_le_of_inside hn3 hB hv₀ (hwQ i) (hwQ k) (hwQ j) (hccw0 i j hij) h
        (ccw_rotate (ccw_rotate (hccw0 j k hjk)))
      have := hcon (w j) hjH
      omega
  have hOT : O ∈ Q.erase v₀ := Finset.mem_erase.mpr ⟨fun e => hOH (e ▸ hv₀H), hOQ⟩
  obtain ⟨m, hm⟩ := hwsurj O hOT
  by_cases hhex : ∀ i j k : Fin 5, i < j → j < k → ccw (w i) (w j) (w k)
  · let V : Fin 6 → ℂ := Fin.cons v₀ w
    have hV0 : V 0 = v₀ := rfl
    have hVs : ∀ i, V i.succ = w i := fun i => rfl
    refine hexagon_case_false hn hB hQ3 hdel V ?_ ?_ ?_ m.succ ?_
    · intro i j k hij hjk
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr
        (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) (hij.trans hjk)))
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [hV0, hVs, hVs]; exact hccw0 j' k' (Fin.succ_lt_succ_iff.mp hjk)
      · rw [hVs, hVs, hVs]
        exact hhex i' j' k' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact hv₀
      · exact hwQ i'
    · intro y hy
      by_cases hyv : y = v₀
      · exact ⟨0, hyv⟩
      · obtain ⟨i, hi⟩ := hwsurj y (Finset.mem_erase.mpr ⟨hyv, hy⟩)
        exact ⟨i.succ, hi⟩
    · intro i hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact hcon v₀ hv₀H
      · have hi' : i' ≠ m := fun e => hi (e ▸ rfl)
        refine hcon _ ?_
        by_contra hH
        exact hi' (hwinj ((hrest _ (hwQ i') hH).trans hm))
  · push Not at hhex
    obtain ⟨i, j, k, hij, hjk, hbad⟩ := hhex
    have hjO : w j = O := hrest _ (hwQ j) (fun hjH => hbad (hmid i j k hij hjk hjH))
    have hik : ccw (w i) (w k) (w j) := (hswap i j k hij hjk).resolve_left hbad
    let P : Fin 5 → ℂ := Fin.cons v₀ (fun t : Fin 4 => w (j.succAbove t))
    have hP0 : P 0 = v₀ := rfl
    have hPs : ∀ t, P t.succ = w (j.succAbove t) := fun t => rfl
    have hsaH : ∀ t, w (j.succAbove t) ∈ H := by
      intro t
      by_contra hH
      exact Fin.succAbove_ne j t (hwinj ((hrest _ (hwQ _) hH).trans hjO.symm))
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij.ne
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hjk.ne'
    refine pentagon_case_false hn hB hQ3 hdel P O ?_ ?_ hOQ ?_ ⟨i'.succ, k'.succ, ?_, ?_, ?_⟩ ?_
    · intro a b c hab hbc
      obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab))
      obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr
        (ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) (hab.trans hbc)))
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · rw [hP0, hPs, hPs]
        exact hccw0 _ _ (Fin.strictMono_succAbove j (Fin.succ_lt_succ_iff.mp hbc))
      · rw [hPs, hPs, hPs]
        exact hmid _ _ _ (Fin.strictMono_succAbove j (Fin.succ_lt_succ_iff.mp hab))
          (Fin.strictMono_succAbove j (Fin.succ_lt_succ_iff.mp hbc)) (hsaH b')
    · intro a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · exact hv₀
      · exact hwQ _
    · intro y hy
      by_cases hyv : y = v₀
      · exact Or.inr ⟨0, hyv⟩
      · obtain ⟨t, ht⟩ := hwsurj y (Finset.mem_erase.mpr ⟨hyv, hy⟩)
        by_cases htj : t = j
        · rw [htj] at ht; exact Or.inl (ht.trans hjO)
        · obtain ⟨t', ht'⟩ := Fin.exists_succAbove_eq htj
          exact Or.inr ⟨t'.succ, by rw [hPs, ht', ht]⟩
    · rw [hP0, hPs, hi', ← hjO]; exact hccw0 i j hij
    · rw [hPs, hPs, hi', hk', ← hjO]; exact hik
    · rw [hPs, hP0, hk', ← hjO]; exact ccw_rotate (ccw_rotate (hccw0 j k hjk))
    · intro a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · exact hcon v₀ hv₀H
      · exact hcon _ (hsaH a')

theorem siteWeight_card_six_ge6 {n : ℕ} (hn : 6 ≤ n) {Q : Finset ℂ} (hQ : Q.card = 6)
    (hSB : Crossing.StrictAngleBound (π / n) Q) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) :=
  siteWeight_card_six_of_exclusion_uncond (by omega) (sixFiveHighExclusion_ge6 n hn) hQ hSB

theorem card_high_le_four_ge6 {n : ℕ} (hn : 6 ≤ n) {Q : Finset ℂ} (hQ : 6 ≤ Q.card)
    (hSB : Crossing.StrictAngleBound (π / n) Q) :
    (Q.filter fun p => n - 3 ≤ siteSlotCount n Q p).card ≤ 4 :=
  card_high_le_four_of_exclusion (by omega) (sixFiveHighExclusion_ge6 n hn) hQ hSB

end Erdos504.SiteWeight
