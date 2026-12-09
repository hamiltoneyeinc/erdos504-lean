import Erdos504.SiteWeight

/-!
# Fixed-pencil packing and unconditional cluster collapse (axis A2 bridge)

* `fixed_pencil_packing`: for a cluster `C ⊆ Q` of a valid set whose chords are all far from a
  nonempty pencil `D`, `∑ y ∈ C, 2 ^ a(D_y ∪ D) ≤ 2 ^ a(D)`;
* `cluster_collapse_le`, `cluster_collapse_sub_le`, `certified_cluster_nonlosing`: the collapse
  inequalities of `Erdos504.SiteWeight` without the packing hypothesis.

The bins are the values of a rank function: the rank of an admissible direction `t` is the
largest slot set of `D` whose lifts do not exceed the lift of `t`. Directions of equal rank
differ in lift by at most `u`, and the rank is at most the slot count of `D`.
-/

open scoped Real

namespace Erdos504

namespace SiteWeight

private lemma far_ne_zero {u : ℝ} {t d : ℂ} (hu : 0 < u) (h : projectiveFar u t d) :
    t ≠ 0 ∧ d ≠ 0 := by
  have h1 := h.1
  constructor
  · rintro rfl
    rw [zero_div, Complex.arg_zero, abs_zero] at h1; linarith
  · rintro rfl
    rw [div_zero, Complex.arg_zero, abs_zero] at h1; linarith

private lemma arg_div_raw {t s d : ℂ} (ht : t ≠ 0) (hs : s ≠ 0) (hd : d ≠ 0) :
    ∃ k : ℤ, Complex.arg (t / s) - (Complex.arg (t / d) - Complex.arg (s / d)) = 2 * π * k := by
  have hquot : t / s = (t / d) / (s / d) := by field_simp
  have hang := Complex.arg_div_coe_angle (div_ne_zero ht hd) (div_ne_zero hs hd)
  rw [← hquot, ← Real.Angle.coe_sub] at hang
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang

private lemma arg_div_eq_phase {u : ℝ} {d t s : ℂ} (hu : 0 < u)
    (ht : projectiveFar u t d) (hs : projectiveFar u s d) :
    ∃ m : ℤ, Complex.arg (t / s) = phase d t - phase d s + (m : ℝ) * π := by
  obtain ⟨-, -, et, het⟩ := phase_spec ht
  obtain ⟨-, -, es, hes⟩ := phase_spec hs
  obtain ⟨k, hk⟩ := arg_div_raw (far_ne_zero hu ht).1 (far_ne_zero hu hs).1 (far_ne_zero hu ht).2
  exact ⟨et - es + 2 * k, by push_cast; linear_combination hk + het - hes⟩

/-- Far directions have lifts more than `u` apart. -/
private lemma phase_gap_of_far {u : ℝ} {d t s : ℂ} (hu : 0 < u)
    (ht : projectiveFar u t d) (hs : projectiveFar u s d) (hts : projectiveFar u t s) :
    u < |phase d t - phase d s| := by
  by_contra hcon
  have hle := abs_le.mp (not_lt.mp hcon)
  obtain ⟨m, hm⟩ := arg_div_eq_phase hu ht hs
  obtain ⟨hf1, hf2⟩ := hts
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with hneg | hzero | hpos
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hm1 hpi.le
    have habs := neg_abs_le (Complex.arg (t / s))
    linarith
  · rw [hzero, Int.cast_zero, zero_mul, add_zero] at hm
    have habs : |Complex.arg (t / s)| ≤ u := by
      rw [hm, abs_le]; exact hle
    linarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hmul := mul_le_mul_of_nonneg_right hm1 hpi.le
    have habs := le_abs_self (Complex.arg (t / s))
    linarith

/-- Directions far from `d` whose lifts are more than `u` apart are far. -/
private lemma far_of_phase_gap {u : ℝ} {d t s : ℂ} (hu : 0 < u)
    (ht : projectiveFar u t d) (hs : projectiveFar u s d)
    (hgap : u < |phase d t - phase d s|) : projectiveFar u t s := by
  obtain ⟨m, hm⟩ := arg_div_eq_phase hu ht hs
  obtain ⟨h1t, h2t, -⟩ := phase_spec ht
  obtain ⟨h1s, h2s, -⟩ := phase_spec hs
  have hpi := Real.pi_pos
  have harg1 := Complex.neg_pi_lt_arg (t / s)
  have harg2 := Complex.arg_le_pi (t / s)
  have key : ∀ a : ℝ, (u < a ∧ a < π - u) ∨ (u < -a ∧ -a < π - u) →
      u < |a| ∧ |a| < π - u := by
    intro a h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
    · rw [abs_of_neg (by linarith)]; exact ⟨h1, h2⟩
  apply key
  have hcases : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  rcases hcases with h | h | h | h | h
  · have hm1 : (m : ℝ) ≤ -2 := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hm1 hpi.le
    exfalso; linarith
  · have hmr : (m : ℝ) = -1 := by exact_mod_cast h
    rw [hmr] at hm
    rcases lt_abs.mp hgap with hg | hg
    · right; constructor <;> linarith
    · exfalso; linarith
  · have hmr : (m : ℝ) = 0 := by exact_mod_cast h
    rw [hmr] at hm
    rcases lt_abs.mp hgap with hg | hg
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · have hmr : (m : ℝ) = 1 := by exact_mod_cast h
    rw [hmr] at hm
    rcases lt_abs.mp hgap with hg | hg
    · exfalso; linarith
    · left; constructor <;> linarith
  · have hm1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hm1 hpi.le
    exfalso; linarith

/-- Reversal keeps the lift and flips the orientation. -/
private lemma phase_neg {u : ℝ} {d z : ℂ} (hu : 0 < u) (hz : projectiveFar u z d) :
    phase d (-z) = phase d z ∧
      (0 ≤ Complex.arg (z / d) ↔ ¬ 0 ≤ Complex.arg (-z / d)) := by
  obtain ⟨hz0, hd0⟩ := far_ne_zero hu hz
  have hw : z / d ≠ 0 := div_ne_zero hz0 hd0
  have h := Complex.arg_neg_coe_angle hw
  rw [← Real.Angle.coe_add] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hpi := Real.pi_pos
  have harg1 := Complex.neg_pi_lt_arg (-(z / d))
  have harg2 := Complex.arg_le_pi (-(z / d))
  obtain ⟨hf1, hf2⟩ := hz
  unfold phase
  rw [neg_div]
  by_cases h0 : 0 ≤ Complex.arg (z / d)
  · rw [abs_of_nonneg h0] at hf1 hf2
    have hk1 : k = -1 := by
      have hlo : -2 < k := by
        by_contra hc
        have hc' : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
        have hmul := mul_le_mul_of_nonneg_left hc' hpi.le
        linarith
      have hhi : k < 0 := by
        by_contra hc
        have hc' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
        have hmul := mul_nonneg hpi.le hc'
        linarith
      omega
    have hkr : (k : ℝ) = -1 := by exact_mod_cast hk1
    rw [hkr] at hk
    have hneg : ¬ 0 ≤ Complex.arg (-(z / d)) := by intro hc; linarith
    rw [if_pos h0, if_neg hneg]
    exact ⟨by linarith, fun _ => hneg, fun _ => h0⟩
  · have h0' := not_le.mp h0
    rw [abs_of_neg h0'] at hf1 hf2
    have hk0 : k = 0 := by
      have hlo : -1 < k := by
        by_contra hc
        have hc' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hmul := mul_le_mul_of_nonneg_left hc' hpi.le
        linarith
      have hhi : k < 1 := by
        by_contra hc
        have hc' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hmul := mul_le_mul_of_nonneg_left hc' hpi.le
        linarith
      omega
    have hkr : (k : ℝ) = 0 := by exact_mod_cast hk0
    rw [hkr] at hk
    have hpos : 0 ≤ Complex.arg (-(z / d)) := by linarith
    rw [if_neg h0, if_pos hpos]
    exact ⟨by linarith, fun hc => absurd hc h0, fun hc => absurd hpos hc⟩

/-- Two directions with lifts at most `u` apart and opposite orientations make an angle of at
least `π - u`. -/
private lemma opposite_wide {u : ℝ} {d t s : ℂ} (hu : 0 < u)
    (ht : projectiveFar u t d) (hs : projectiveFar u s d)
    (hnear : |phase d t - phase d s| ≤ u)
    (ht0 : 0 ≤ Complex.arg (t / d)) (hs0 : ¬ 0 ≤ Complex.arg (s / d)) :
    π - u ≤ |Complex.arg (t / s)| := by
  obtain ⟨k, hk⟩ := arg_div_raw (far_ne_zero hu ht).1 (far_ne_zero hu hs).1 (far_ne_zero hu ht).2
  have hle := abs_le.mp hnear
  unfold phase at hle
  rw [if_pos ht0, if_neg hs0] at hle
  have hpi := Real.pi_pos
  rcases le_or_gt 0 k with hk0 | hk0
  · have hc : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hmul := mul_nonneg hpi.le hc
    have habs := le_abs_self (Complex.arg (t / s))
    linarith
  · have hc : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hc hpi.le
    have habs := neg_abs_le (Complex.arg (t / s))
    linarith

/-- Rank of `t`: the largest slot set of `D` whose lifts from `d` do not exceed that of `t`. -/
private noncomputable def rank (n : ℕ) (D : Finset ℂ) (d t : ℂ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧
    (∀ f ∈ F, phase d f ≤ phase d t) ∧ F.card = k}

private lemma rankSet_nonempty (n : ℕ) (D : Finset ℂ) (d t : ℂ) :
    {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧
      (∀ f ∈ F, phase d f ≤ phase d t) ∧ F.card = k}.Nonempty :=
  ⟨0, ∅, ⟨by simp, by simp, by simp⟩, by simp, rfl⟩

private lemma rankSet_bddAbove {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) (d t : ℂ) :
    BddAbove {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧
      (∀ f ∈ F, phase d f ≤ phase d t) ∧ F.card = k} :=
  ⟨pencilSlotCount n D, by rintro k ⟨F, hF, -, rfl⟩; exact card_le_pencilSlotCount hn hF⟩

private lemma rank_le {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) (d t : ℂ) :
    rank n D d t ≤ pencilSlotCount n D :=
  csSup_le (rankSet_nonempty n D d t)
    (by rintro k ⟨F, hF, -, rfl⟩; exact card_le_pencilSlotCount hn hF)

private lemma one_le_rank {n : ℕ} (hn : 3 ≤ n) {D : Finset ℂ} (d : ℂ) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ∀ e ∈ D, projectiveFar (π / n) t e) : 1 ≤ rank n D d t :=
  le_csSup (rankSet_bddAbove hn D d t)
    ⟨{t}, ⟨by simpa using ht0, by
        intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab, by
        intro a ha e he
        rw [Finset.mem_singleton] at ha
        rw [ha]; exact ht e he⟩, by simp, by simp⟩

private lemma rank_sep {n : ℕ} (hn : 3 ≤ n) {D : Finset ℂ} {d t s : ℂ} (hd : d ∈ D)
    (hs : ∀ e ∈ D, projectiveFar (π / n) s e)
    (hgap : phase d t + π / n < phase d s) : rank n D d t + 1 ≤ rank n D d s := by
  have hu : (0 : ℝ) < π / n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  obtain ⟨F, hF, hle, hcard⟩ := Nat.sSup_mem (rankSet_nonempty n D d t) (rankSet_bddAbove hn D d t)
  have hsF : s ∉ F := fun h => by linarith [hle s h]
  have hs0 := (far_ne_zero hu (hs d hd)).1
  have hslots : pencilSlots (π / n) D (insert s F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hs0
      · exact hF.1 a ha
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with has | haF
      · rcases Finset.mem_insert.mp hb with hbs | hbF
        · exact absurd (has.trans hbs.symm) hab
        · rw [has]
          exact far_of_phase_gap hu (hs d hd) (hF.2.2 b hbF d hd)
            (lt_abs.mpr (Or.inl (by linarith [hle b hbF])))
      · rcases Finset.mem_insert.mp hb with hbs | hbF
        · rw [hbs]
          exact far_of_phase_gap hu (hF.2.2 a haF d hd) (hs d hd)
            (lt_abs.mpr (Or.inr (by linarith [hle a haF])))
        · exact hF.2.1 a haF b hbF hab
    · intro a ha e he
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hs e he
      · exact hF.2.2 a ha e he
  have hmem : (insert s F).card ∈ {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧
      (∀ f ∈ F, phase d f ≤ phase d s) ∧ F.card = k} := by
    refine ⟨insert s F, hslots, ?_, rfl⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact le_refl _
    · linarith [hle f hf]
  have h := le_csSup (rankSet_bddAbove hn D d s) hmem
  rw [Finset.card_insert_of_notMem hsF, hcard] at h
  exact h

private lemma phase_near_of_rank_eq {n : ℕ} (hn : 3 ≤ n) {D : Finset ℂ} {d t s : ℂ} (hd : d ∈ D)
    (ht : ∀ e ∈ D, projectiveFar (π / n) t e) (hs : ∀ e ∈ D, projectiveFar (π / n) s e)
    (heq : rank n D d t = rank n D d s) : |phase d t - phase d s| ≤ π / n := by
  by_contra hcon
  rcases lt_abs.mp (not_le.mp hcon) with h | h
  · have := rank_sep (t := s) (s := t) hn hd ht (by linarith)
    omega
  · have := rank_sep (t := t) (s := s) hn hd hs (by linarith)
    omega

/-- Sign-word count: sites with consistent forced signs and free bins have disjoint word sets
inside the `2 ^ m` words on `m` bins. -/
lemma kraft {C : Finset ℂ} {m : ℕ} {F : ℂ → Finset ℂ} {r : ℂ → ℕ} {sg : ℂ → Prop}
    (h1 : ∀ y ∈ C, ∀ f ∈ F y, r f ∈ Finset.Icc 1 m)
    (h2 : ∀ y ∈ C, ∀ x ∈ C, x ≠ y → r (x - y) ∈ Finset.Icc 1 m)
    (h3 : ∀ y ∈ C, ∀ f ∈ F y, ∀ g ∈ F y, r f = r g → f = g)
    (h4 : ∀ y ∈ C, ∀ f ∈ F y, ∀ x ∈ C, x ≠ y → r f ≠ r (x - y))
    (h5 : ∀ y ∈ C, ∀ x ∈ C, ∀ x' ∈ C, x ≠ y → x' ≠ y → r (x - y) = r (x' - y) →
      sg (x - y) → sg (x' - y))
    (h6 : ∀ y ∈ C, ∀ x ∈ C, x ≠ y → r (x - y) = r (y - x) ∧ (sg (x - y) ↔ ¬ sg (y - x))) :
    ∑ y ∈ C, 2 ^ (F y).card ≤ 2 ^ m := by
  classical
  obtain ⟨W, hWmem⟩ : ∃ W : ℂ → Finset (Finset ℕ), ∀ y w, w ∈ W y ↔
      (w ⊆ Finset.Icc 1 m ∧ ∀ x ∈ C, x ≠ y → (r (x - y) ∈ w ↔ sg (x - y))) :=
    ⟨fun y => (Finset.Icc 1 m).powerset.filter
      fun w => ∀ x ∈ C, x ≠ y → (r (x - y) ∈ w ↔ sg (x - y)),
      fun y w => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have hdisj : ∀ y ∈ C, ∀ x ∈ C, y ≠ x → Disjoint (W y) (W x) := by
    intro y hy x hx hyx
    rw [Finset.disjoint_left]
    intro w hwy hwx
    have hy' := ((hWmem y w).mp hwy).2 x hx (Ne.symm hyx)
    have hx' := ((hWmem x w).mp hwx).2 y hy hyx
    obtain ⟨hr, hs⟩ := h6 y hy x hx (Ne.symm hyx)
    rw [hr] at hy'
    tauto
  have hbig : ∀ y ∈ C, 2 ^ (F y).card ≤ (W y).card := by
    intro y hy
    obtain ⟨word, hword⟩ : ∃ word : Finset ℂ → Finset ℕ, ∀ S, word S =
        ((C.erase y).filter fun x => sg (x - y)).image (fun x => r (x - y)) ∪ S.image r :=
      ⟨_, fun _ => rfl⟩
    have key : ∀ S : Finset ℂ, S ⊆ F y → ∀ f ∈ F y, (r f ∈ word S ↔ f ∈ S) := by
      intro S hS f hf
      rw [hword]
      constructor
      · intro hk
        rcases Finset.mem_union.mp hk with hk | hk
        · obtain ⟨x, hx, hrr⟩ := Finset.mem_image.mp hk
          have hx' := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
          exact absurd hrr.symm (h4 y hy f hf x hx'.2 hx'.1)
        · obtain ⟨g, hg, hrr⟩ := Finset.mem_image.mp hk
          rw [← h3 y hy g (hS hg) f hf hrr]; exact hg
      · intro hfS
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem r hfS)
    rw [← Finset.card_powerset]
    apply Finset.card_le_card_of_injOn word
    · intro S hS
      have hSF : S ⊆ F y := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
      rw [Finset.mem_coe, hWmem, hword]
      constructor
      · intro k hk
        rcases Finset.mem_union.mp hk with hk | hk
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
          have hx' := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
          exact h2 y hy x hx'.2 hx'.1
        · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          exact h1 y hy f (hSF hf)
      · intro x hx hxy
        constructor
        · intro hk
          rcases Finset.mem_union.mp hk with hk | hk
          · obtain ⟨x', hx', hrr⟩ := Finset.mem_image.mp hk
            have hx'' := Finset.mem_filter.mp hx'
            have hx3 := Finset.mem_erase.mp hx''.1
            exact h5 y hy x' hx3.2 x hx hx3.1 hxy hrr hx''.2
          · obtain ⟨f, hf, hrr⟩ := Finset.mem_image.mp hk
            exact absurd hrr (h4 y hy f (hSF hf) x hx hxy)
        · intro hs
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, hs⟩, rfl⟩)
    · intro S hS T hT hST
      have hSF : S ⊆ F y := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
      have hTF : T ⊆ F y := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
      ext f
      constructor
      · intro hf
        refine (key T hTF f (hSF hf)).mp ?_
        rw [← hST]
        exact (key S hSF f (hSF hf)).mpr hf
      · intro hf
        refine (key S hSF f (hTF hf)).mp ?_
        rw [hST]
        exact (key T hTF f (hTF hf)).mpr hf
  calc ∑ y ∈ C, 2 ^ (F y).card ≤ ∑ y ∈ C, (W y).card := Finset.sum_le_sum hbig
    _ = (C.biUnion W).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.Icc 1 m).powerset.card := Finset.card_le_card (by
        intro w hw
        obtain ⟨y, -, hwy⟩ := Finset.mem_biUnion.mp hw
        exact Finset.mem_powerset.mpr ((hWmem y w).mp hwy).1)
    _ = 2 ^ m := by rw [Finset.card_powerset, Nat.card_Icc]; simp

/-- **Fixed-pencil packing inequality (1).** Let `Q` be valid at scale `π / n`, `C ⊆ Q`, and
`D` a nonempty pencil such that every chord of `C` is far from every direction of `D`. Then
`∑ y ∈ C, 2 ^ a(D_y ∪ D) ≤ 2 ^ a(D)`. -/
theorem fixed_pencil_packing {n : ℕ} (hn : 3 ≤ n) {Q C D : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q) (hDne : D.Nonempty)
    (hclear : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ d ∈ D, projectiveFar (π / n) (y - x) d) :
    ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ D) ≤ 2 ^ pencilSlotCount n D := by
  obtain ⟨d, hd⟩ := hDne
  have hu : (0 : ℝ) < π / n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  choose F hF using fun y : ℂ => exists_pencilSlots_card_eq hn (pencil Q y ∪ D)
  have hFD : ∀ y, ∀ f ∈ F y, ∀ e ∈ D, projectiveFar (π / n) f e := fun y f hf e he =>
    (hF y).1.2.2 f hf e (Finset.mem_union_right _ he)
  have hchord : ∀ y ∈ C, ∀ x ∈ C, x ≠ y → ∀ e ∈ D, projectiveFar (π / n) (x - y) e :=
    fun y hy x hx hxy => hclear y hy x hx hxy.symm
  have hFchord : ∀ y ∈ C, ∀ f ∈ F y, ∀ x ∈ C, x ≠ y → projectiveFar (π / n) f (x - y) :=
    fun y _ f hf x hx hxy => (hF y).1.2.2 f hf (x - y)
      (Finset.mem_union_left _ (mem_pencil.mpr ⟨x, hCQ hx, hxy, rfl⟩))
  have hk := kraft (C := C) (m := pencilSlotCount n D) (F := F) (r := rank n D d)
    (sg := fun z => 0 ≤ Complex.arg (z / d))
    (fun y _ f hf => Finset.mem_Icc.mpr
      ⟨one_le_rank hn d ((hF y).1.1 f hf) (hFD y f hf), rank_le hn D d f⟩)
    (fun y hy x hx hxy => Finset.mem_Icc.mpr
      ⟨one_le_rank hn d (sub_ne_zero.mpr hxy) (hchord y hy x hx hxy), rank_le hn D d _⟩)
    (fun y _ f hf g hg hr => by
      by_contra hne
      have h1 := phase_gap_of_far hu (hFD y f hf d hd) (hFD y g hg d hd)
        ((hF y).1.2.1 f hf g hg hne)
      have h2 := phase_near_of_rank_eq hn hd (hFD y f hf) (hFD y g hg) hr
      linarith)
    (fun y hy f hf x hx hxy hr => by
      have h1 := phase_gap_of_far hu (hFD y f hf d hd) (hchord y hy x hx hxy d hd)
        (hFchord y hy f hf x hx hxy)
      have h2 := phase_near_of_rank_eq hn hd (hFD y f hf) (hchord y hy x hx hxy) hr
      linarith)
    (fun y hy x hx x' hx' hxy hx'y hr hs => by
      by_contra hns
      have hxx' : x ≠ x' := fun h => hns (h ▸ hs)
      have hnear := phase_near_of_rank_eq hn hd (hchord y hy x hx hxy)
        (hchord y hy x' hx' hx'y) hr
      have hwide := opposite_wide hu (hchord y hy x hx hxy d hd) (hchord y hy x' hx' hx'y d hd)
        hnear hs hns
      have hang := hB x (hCQ hx) y (hCQ hy) x' (hCQ hx') hxy hx'y hxx'
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        Complex.angle_eq_abs_arg (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hx'y)] at hang
      linarith)
    (fun y hy x hx hxy => by
      obtain ⟨hph, hsg⟩ := phase_neg hu (hchord y hy x hx hxy d hd)
      rw [neg_sub] at hph hsg
      refine ⟨?_, hsg⟩
      unfold rank
      rw [hph])
  calc ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ D)
      = ∑ y ∈ C, 2 ^ (F y).card := Finset.sum_congr rfl fun y _ => by rw [(hF y).2]
    _ ≤ 2 ^ pencilSlotCount n D := hk

/-- Clearance of the cluster `C` against the exterior pencil at the pivot `p`. -/
def clusterClear (n : ℕ) (Q C : Finset ℂ) (p : ℂ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ e ∈ Q \ C, projectiveFar (π / n) (y - x) (e - p)

private lemma packing_of_clear {n : ℕ} (hn : 3 ≤ n) {Q C : Finset ℂ} {p : ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q) (hlt : C.card < Q.card)
    (hclear : clusterClear n Q C p) :
    ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)
      ≤ 2 ^ pencilSlotCount n ((Q \ C).image fun e => e - p) := by
  have hEne : (Q \ C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
    omega
  refine fixed_pencil_packing hn hB hCQ (hEne.image _) ?_
  intro x hx y hy hxy d hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  exact hclear x hx y hy hxy e he

/-- **Cluster collapse, additive form of (2).** -/
theorem cluster_collapse_le {n : ℕ} (hn : 3 ≤ n) {Q C : Finset ℂ} {p : ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q) (hp : p ∈ C)
    (hlt : C.card < Q.card) (hclear : clusterClear n Q C p) :
    siteWeight n Q +
        ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)
      ≤ siteWeight n (insert p (Q \ C)) + ∑ y ∈ C, 2 ^ siteSlotCount n Q y :=
  cluster_collapse_le_of_packing hn hCQ hp hlt (packing_of_clear hn hB hCQ hlt hclear)

/-- **Cluster collapse (2), subtraction form.** -/
theorem cluster_collapse_sub_le {n : ℕ} (hn : 3 ≤ n) {Q C : Finset ℂ} {p : ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q) (hp : p ∈ C)
    (hlt : C.card < Q.card) (hclear : clusterClear n Q C p) :
    siteWeight n Q ≤ siteWeight n (insert p (Q \ C)) +
      ∑ y ∈ C, (2 ^ siteSlotCount n Q y -
        2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)) :=
  cluster_collapse_sub_le_of_packing hn hCQ hp hlt (packing_of_clear hn hB hCQ hlt hclear)

/-- **Certified collapse.** A clear cluster with `a(D_y ∪ D) = a_y` at every `y ∈ C` can be
collapsed to its pivot without lowering the weight. -/
theorem certified_cluster_nonlosing {n : ℕ} (hn : 3 ≤ n) {Q C : Finset ℂ} {p : ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q) (hp : p ∈ C)
    (hlt : C.card < Q.card) (hclear : clusterClear n Q C p)
    (hcert : ∀ y ∈ C,
      pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p) = siteSlotCount n Q y) :
    siteWeight n Q ≤ siteWeight n (insert p (Q \ C)) :=
  certified_cluster_nonlosing_of_packing hn hCQ hp hlt
    (packing_of_clear hn hB hCQ hlt hclear) hcert

/-- A site is sharp when its slot count attains the one-line value `n - 2`. -/
def isSharp (n : ℕ) (Q : Finset ℂ) (v : ℂ) : Prop :=
  v ∈ Q ∧ siteSlotCount n Q v = n - 2

/-- Two sharp sites weigh `2 ^ (n - 1) = 4 * 2 ^ (n - 3)` together. -/
theorem siteWeight_eq_of_two_sharp {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ} {p q : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q) :
    siteWeight n Q =
      4 * 2 ^ (n - 3) + ∑ v ∈ (Q.erase p).erase q, 2 ^ siteSlotCount n Q v := by
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have h : n - 2 = (n - 3) + 1 := by omega
    rw [h, pow_succ']
  have hq' : q ∈ Q.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq.1⟩
  unfold siteWeight
  rw [← Finset.add_sum_erase Q _ hp.1, ← Finset.add_sum_erase (Q.erase p) _ hq', hp.2, hq.2]
  omega

/-- **Two-sharp cap, conditional on the residual bound.** If the sites other than two sharp
sites weigh at most `2 ^ (n - 3)` together, then `W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
theorem two_sharp_cap_of_rest {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ} {p q : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q)
    (hrest : ∑ v ∈ (Q.erase p).erase q, 2 ^ siteSlotCount n Q v ≤ 2 ^ (n - 3)) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  rw [siteWeight_eq_of_two_sharp hn hpq hp hq]
  omega

/-- A pencil with two far lines has slot count at most `n - 3`. -/
theorem pencilSlotCount_le_sub_three {n : ℕ} (hn : 3 ≤ n) {D : Finset ℂ} {d₁ d₂ : ℂ}
    (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D) (hfar : projectiveFar (π / n) d₂ d₁) :
    pencilSlotCount n D ≤ n - 3 := by
  have hu : (0 : ℝ) < π / n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  apply pencilSlotCount_le_of
  intro F hF
  have hd₂F : d₂ ∉ F := by
    intro h
    have h1 := (hF.2.2 d₂ h d₂ h₂).1
    rw [div_self (far_ne_zero hu hfar).1, Complex.arg_one, abs_zero] at h1
    linarith
  have hslots : pencilSlots (π / n) {d₁} (insert d₂ F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with ha | ha
      · rw [ha]; exact (far_ne_zero hu hfar).1
      · exact hF.1 a ha
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with has | haF
      · rcases Finset.mem_insert.mp hb with hbs | hbF
        · exact absurd (has.trans hbs.symm) hab
        · rw [has]
          exact far_of_phase_gap hu hfar (hF.2.2 b hbF d₁ h₁) (by
            rw [abs_sub_comm]
            exact phase_gap_of_far hu (hF.2.2 b hbF d₁ h₁) hfar (hF.2.2 b hbF d₂ h₂))
      · rcases Finset.mem_insert.mp hb with hbs | hbF
        · rw [hbs]; exact hF.2.2 a haF d₂ h₂
        · exact hF.2.1 a haF b hbF hab
    · intro a ha e he
      rw [Finset.mem_singleton.mp he]
      rcases Finset.mem_insert.mp ha with ha | ha
      · rw [ha]; exact hfar
      · exact hF.2.2 a ha d₁ h₁
  have hle := (card_le_pencilSlotCount hn hslots).trans
    (pencilSlotCount_le_sub_two hn (Finset.mem_singleton_self d₁))
  rw [Finset.card_insert_of_notMem hd₂F] at hle
  omega

/-- At a sharp site no two pencil lines are far. -/
theorem not_far_of_isSharp {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ} {v x y : ℂ}
    (hv : isSharp n Q v) (hx : x ∈ Q) (hy : y ∈ Q) (hxv : x ≠ v) (hyv : y ≠ v) :
    ¬ projectiveFar (π / n) (y - v) (x - v) := by
  intro hfar
  have hs := hv.2
  unfold siteSlotCount at hs
  split_ifs at hs with h2
  · have h3 := pencilSlotCount_le_sub_three hn (mem_pencil.mpr ⟨x, hx, hxv, rfl⟩)
      (mem_pencil.mpr ⟨y, hy, hyv, rfl⟩) hfar
    omega
  · omega

end SiteWeight

end Erdos504
