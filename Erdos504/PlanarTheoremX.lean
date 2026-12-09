import Erdos504.PlanarStar

/-!
# Theorem X: a north wedge made of peaks has at most `2 ^ (n - 3)` points

Write `u = π / n` and `U = 2 ^ (n - 3)`. Fix a direction `φ`. Rank the sites of `S` by the linear
forms `coneL (φ - u)` and `coneL (φ + u)`. `PMinus` and `PPlus` hold the sites with fewer than `2U`
sites strictly below them in the respective form. `W = PMinus \ PPlus`, `E = PPlus \ PMinus`,
`South = PMinus ∩ PPlus` and `N2U = S \ (PMinus ∪ PPlus)`.

* `lemma_H_minus`, `lemma_H_plus` (Lemma H): rank prefixes are linear half-planes.
* `inWindow_of_mem_W_of_mem_E`: every `w ∈ W`, `e ∈ E` has `e - w` in the window `J_φ`.
* `lemma_W`, `lemma_W_exact` (Lemma W): `|S| = 2U + |W| + |N2U|` and `|W| = |E|` when `2U ≤ |S|`.
* `not_inWindow_of_mem_RR` (Lemma V): two peaks form no window chord.
* `lemma_G` (Lemma G): an in-offset of an anchored peak exceeds an out-offset by more than `u`.
* `theorem_X_plus` (Theorem X+): the peaks of `N2U` with an in-neighbour in `W` and an
  out-neighbour in `E` avoid an open `3u`-arc and number at most `U`. No other hypothesis.
* `theorem_X` (Theorem X): if `N2U ⊆ RR`, then `N2U` avoids an open `3u`-arc and `|N2U| ≤ U`.
* `lemma_SC` (Lemma SC): the rank of a source (sink) is its open south cone count.
* `corollary_X3`: if `N2U ⊆ R`, then `|N2U| ≤ U + |N2U ∩ RL|`.
* `exists_butterfly_centre`, `hasButterfly_of_N2U_subset_RR`: `W` and `E` form a butterfly
  centred where the two rank boundary lines meet.
* `card_le_five_mul_of_N2U_subset_RR`, `sendov_all_n_of_P_ge7`: a generic direction with
  `N2U ⊆ RR` gives `|S| ≤ 5U`, and at every level `n ≥ 7` it gives Sendov at every `n ≥ 3`.
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing

/-! ### Linear forms and lifts -/

lemma coneL_sub (a : ℝ) (z w : ℂ) : coneL a (z - w) = coneL a z - coneL a w := by
  simp only [coneL, Complex.sub_im, Complex.sub_re]; ring

lemma coneL_lift {a t : ℝ} {z : ℂ} (ht : Cong2Pi t (Complex.arg z)) :
    coneL a z = ‖z‖ * Real.sin (t - a) := by
  obtain ⟨m, hm⟩ := ht
  rw [coneL_eq, show t - a = (Complex.arg z - a) + (m : ℝ) * (2 * π) by linarith,
    Real.sin_add_int_mul_two_pi]

lemma coneL_pos_of_lift {a t : ℝ} {z : ℂ} (hz : z ≠ 0) (ht : Cong2Pi t (Complex.arg z))
    (h1 : a < t) (h2 : t < a + π) : 0 < coneL a z := by
  rw [coneL_lift ht]
  exact mul_pos (norm_pos_iff.mpr hz) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

lemma coneL_neg_of_lift {a t : ℝ} {z : ℂ} (hz : z ≠ 0) (ht : Cong2Pi t (Complex.arg z))
    (h1 : a - π < t) (h2 : t < a) : coneL a z < 0 := by
  rw [coneL_lift ht]
  exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz)
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

lemma lift_of_coneL_pos {a t : ℝ} {z : ℂ} (ht : Cong2Pi t (Complex.arg z))
    (h : 0 < coneL a z) (h1 : a - π ≤ t) (h2 : t ≤ a + π) : a < t ∧ t < a + π := by
  rw [coneL_lift ht] at h
  have hs : 0 < Real.sin (t - a) := pos_of_mul_pos_right h (norm_nonneg z)
  constructor
  · by_contra hle
    exact absurd hs (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
      (by linarith)))
  · by_contra hle
    rw [show t - a = π by linarith, Real.sin_pi] at hs
    exact lt_irrefl _ hs

lemma lift_of_coneL_neg {a t : ℝ} {z : ℂ} (ht : Cong2Pi t (Complex.arg z))
    (h : coneL a z < 0) (h1 : a - π ≤ t) (h2 : t ≤ a + π) : a - π < t ∧ t < a := by
  rw [coneL_lift ht] at h
  have hs : Real.sin (t - a) < 0 := by
    by_contra hge
    exact absurd h (not_lt.mpr (mul_nonneg (norm_nonneg z) (not_lt.mp hge)))
  constructor
  · by_contra hle
    rw [show t - a = -π by linarith, Real.sin_neg, Real.sin_pi, neg_zero] at hs
    exact lt_irrefl _ hs
  · by_contra hle
    exact absurd hs (not_lt.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith)))

lemma cong2Pi_neg_lift {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : Cong2Pi t (Complex.arg z)) :
    Cong2Pi (t + π) (Complex.arg (-z)) := by
  obtain ⟨m, hm⟩ := ht
  obtain ⟨j, hj⟩ := cong2Pi_arg_neg hz
  exact ⟨m - j, by push_cast; linarith⟩

/-- A bearing with offset in `(u, π - u)` from `φ`: strictly above in both boundary forms. -/
lemma lift_of_above {n : ℕ} (hn : 3 ≤ n) {φ : ℝ} {z : ℂ}
    (h1 : 0 < coneL (φ - π / n) z) (h2 : 0 < coneL (φ + π / n) z) :
    ∃ t, Cong2Pi t (Complex.arg z) ∧ φ + π / n < t ∧ t < φ - π / n + π := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu2 : 2 * (π / (n : ℝ)) < π := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hz : z ≠ 0 := by rintro rfl; simp [coneL] at h1
  set t := toIcoMod Real.two_pi_pos (φ - π / n) (Complex.arg z) with ht_def
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (φ - π / n) (Complex.arg z)
  rw [← ht_def] at hmem
  have ht : Cong2Pi t (Complex.arg z) := cong2Pi_toIcoMod _ _
  by_cases hle : t ≤ φ - π / n + π
  · have hA := lift_of_coneL_pos ht h1 (by linarith [hmem.1]) hle
    have hB := lift_of_coneL_pos ht h2 (by linarith [hmem.1]) (by linarith)
    exact ⟨t, ht, hB.1, hA.2⟩
  · have ht' : Cong2Pi (t - 2 * π) (Complex.arg z) := by
      obtain ⟨m, hm⟩ := ht
      exact ⟨m - 1, by push_cast; linarith⟩
    have := coneL_neg_of_lift (a := φ - π / n) hz ht' (by linarith) (by linarith [hmem.2])
    linarith

/-- **Lemma B.** The in-step and out-step at a point of a valid set differ by more than `u`. -/
lemma turn_gap {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {p q r : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hqr : q ≠ r)
    {α β : ℝ} (hα : Cong2Pi α (Complex.arg (q - p))) (hβ : Cong2Pi β (Complex.arg (r - q))) :
    π / n < |α - β| := by
  by_contra h
  exact not_short_turn hn hB hp hq hr hpq hqr hα hβ (not_lt.mp h)

/-! ### Rank prefixes and the rank-`2U` partition -/

/-- Number of sites of `S` strictly below `p` in the linear form `coneL a`. -/
noncomputable def lowCount (a : ℝ) (S : Finset ℂ) (p : ℂ) : ℕ :=
  (@Finset.filter ℂ (fun q => coneL a q < coneL a p) (Classical.decPred _) S).card

/-- `P_-`: rank at most `2U` in `coneL (φ - u)`. -/
noncomputable def PMinus (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => lowCount (φ - π / n) S p < 2 * 2 ^ (n - 3)) (Classical.decPred _) S

/-- `P_+`: rank at most `2U` in `coneL (φ + u)`. -/
noncomputable def PPlus (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => lowCount (φ + π / n) S p < 2 * 2 ^ (n - 3)) (Classical.decPred _) S

/-- `W = P_- \ P_+`. -/
noncomputable def W (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => p ∉ PPlus n S φ) (Classical.decPred _) (PMinus n S φ)

/-- `E = P_+ \ P_-`. -/
noncomputable def E (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => p ∉ PMinus n S φ) (Classical.decPred _) (PPlus n S φ)

/-- `South = P_- ∩ P_+`. -/
noncomputable def South (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => p ∈ PPlus n S φ) (Classical.decPred _) (PMinus n S φ)

/-- `N_2U = S \ (P_- ∪ P_+)`. -/
noncomputable def N2U (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => p ∉ PMinus n S φ ∧ p ∉ PPlus n S φ) (Classical.decPred _) S

/-- A generic direction: no pair of `S` is parallel to `φ`, `φ - u` or `φ + u`. -/
def GenericDir (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → coneL φ (q - p) ≠ 0 ∧ coneL (φ - π / n) (q - p) ≠ 0 ∧
    coneL (φ + π / n) (q - p) ≠ 0

section Membership

variable {n : ℕ} {S : Finset ℂ} {φ : ℝ} {p : ℂ}

lemma mem_PMinus : p ∈ PMinus n S φ ↔ p ∈ S ∧ lowCount (φ - π / n) S p < 2 * 2 ^ (n - 3) := by
  simp only [PMinus, Finset.mem_filter]

lemma mem_PPlus : p ∈ PPlus n S φ ↔ p ∈ S ∧ lowCount (φ + π / n) S p < 2 * 2 ^ (n - 3) := by
  simp only [PPlus, Finset.mem_filter]

lemma mem_W : p ∈ W n S φ ↔ p ∈ PMinus n S φ ∧ p ∉ PPlus n S φ := by
  simp only [W, Finset.mem_filter]

lemma mem_E : p ∈ E n S φ ↔ p ∈ PPlus n S φ ∧ p ∉ PMinus n S φ := by
  simp only [E, Finset.mem_filter]

lemma mem_South : p ∈ South n S φ ↔ p ∈ PMinus n S φ ∧ p ∈ PPlus n S φ := by
  simp only [South, Finset.mem_filter]

lemma mem_N2U : p ∈ N2U n S φ ↔ p ∈ S ∧ p ∉ PMinus n S φ ∧ p ∉ PPlus n S φ := by
  simp only [N2U, Finset.mem_filter]

lemma W_subset : W n S φ ⊆ S := fun _ h => (mem_PMinus.mp (mem_W.mp h).1).1

lemma E_subset : E n S φ ⊆ S := fun _ h => (mem_PPlus.mp (mem_E.mp h).1).1

lemma N2U_subset : N2U n S φ ⊆ S := fun _ h => (mem_N2U.mp h).1

end Membership

/-- A rank prefix lies strictly below its complement. -/
lemma coneL_lt_of_lowCount {a : ℝ} {S : Finset ℂ} {m : ℕ} {p q : ℂ}
    (hp : lowCount a S p < m) (hq : ¬ lowCount a S q < m) : coneL a p < coneL a q := by
  by_contra hle
  replace hle := not_lt.mp hle
  apply hq
  refine lt_of_le_of_lt (Finset.card_le_card ?_) hp
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩

/-- **Lemma H, `P_-`.** `a ∈ P_-` and `v ∉ P_-` give `coneL (φ - u) (v - a) > 0`. -/
theorem lemma_H_minus {n : ℕ} {S : Finset ℂ} {φ : ℝ} {a v : ℂ} (ha : a ∈ PMinus n S φ)
    (hv : v ∈ S) (hv' : v ∉ PMinus n S φ) : 0 < coneL (φ - π / n) (v - a) := by
  have h := coneL_lt_of_lowCount (mem_PMinus.mp ha).2 (fun h => hv' (mem_PMinus.mpr ⟨hv, h⟩))
  rw [coneL_sub]; linarith

/-- **Lemma H, `P_+`.** `b ∈ P_+` and `x ∉ P_+` give `coneL (φ + u) (b - x) < 0`. -/
theorem lemma_H_plus {n : ℕ} {S : Finset ℂ} {φ : ℝ} {b x : ℂ} (hb : b ∈ PPlus n S φ)
    (hx : x ∈ S) (hx' : x ∉ PPlus n S φ) : coneL (φ + π / n) (b - x) < 0 := by
  have h := coneL_lt_of_lowCount (mem_PPlus.mp hb).2 (fun h => hx' (mem_PPlus.mpr ⟨hx, h⟩))
  rw [coneL_sub]; linarith

/-- **Opus-2i Lemma I.** Every `w ∈ W` and `e ∈ E` give a window chord `w → e`. -/
theorem inWindow_of_mem_W_of_mem_E {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} {w e : ℂ}
    (hw : w ∈ W n S φ) (he : e ∈ E n S φ) : e ≠ w ∧ InWindow n φ (e - w) := by
  obtain ⟨hwM, hwP⟩ := mem_W.mp hw
  obtain ⟨heP, heM⟩ := mem_E.mp he
  have h := (inWindow_iff_cone hn).mpr ⟨lemma_H_minus hwM (E_subset he) heM,
    lemma_H_plus heP (W_subset hw) hwP⟩
  exact ⟨sub_ne_zero.mp h.1, h.2⟩

/-- A rank prefix of a set on which `coneL a` is injective has at most `m` points. -/
lemma card_rank_prefix_le {a : ℝ} {S : Finset ℂ} (m : ℕ)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → coneL a p ≠ coneL a q) :
    (@Finset.filter ℂ (fun p => lowCount a S p < m) (Classical.decPred _) S).card ≤ m := by
  classical
  have hlt : ∀ p ∈ S, ∀ q ∈ S, coneL a p < coneL a q → lowCount a S p < lowCount a S q := by
    intro p hp q hq hpq
    unfold lowCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨p, by simp only [Finset.mem_filter]; exact ⟨hp, hpq⟩,
        by simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]⟩
    · intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans hpq⟩
  calc _ ≤ (Finset.range m).card := by
        apply Finset.card_le_card_of_injOn (lowCount a S)
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter] at hp
          simp only [Finset.coe_range, Set.mem_Iio]
          exact hp.2
        · intro p hp q hq hpq
          simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
          by_contra hne
          rcases lt_or_gt_of_ne (hinj p hp.1 q hq.1 hne) with h | h
          · exact absurd hpq (hlt p hp.1 q hq.1 h).ne
          · exact absurd hpq (hlt q hq.1 p hp.1 h).ne'
    _ = m := Finset.card_range m

/-- At a generic direction, `|P_-| ≤ 2U` and `|P_+| ≤ 2U`. -/
lemma card_PMinus_le {n : ℕ} {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ) :
    (PMinus n S φ).card ≤ 2 * 2 ^ (n - 3) :=
  card_rank_prefix_le _ fun p hp q hq hpq h =>
    (hG p hp q hq hpq).2.1 (by rw [coneL_sub, h, sub_self])

lemma card_PPlus_le {n : ℕ} {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ) :
    (PPlus n S φ).card ≤ 2 * 2 ^ (n - 3) :=
  card_rank_prefix_le _ fun p hp q hq hpq h =>
    (hG p hp q hq hpq).2.2 (by rw [coneL_sub, h, sub_self])

/-- **Lemma W (count form).** `|S| ≤ |P_-| + |E| + |N2U|` and `|S| ≤ |P_+| + |W| + |N2U|`. -/
theorem card_le_PMinus_add {n : ℕ} {S : Finset ℂ} {φ : ℝ} :
    S.card ≤ (PMinus n S φ).card + (E n S φ).card + (N2U n S φ).card ∧
      S.card ≤ (PPlus n S φ).card + (W n S φ).card + (N2U n S φ).card := by
  classical
  constructor
  · calc S.card ≤ (PMinus n S φ ∪ E n S φ ∪ N2U n S φ).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_union, mem_E, mem_N2U]
          by_cases h1 : p ∈ PMinus n S φ
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : p ∈ PPlus n S φ
            · exact Or.inl (Or.inr ⟨h2, h1⟩)
            · exact Or.inr ⟨hp, h1, h2⟩
      _ ≤ _ := (Finset.card_union_le _ _).trans (by
          have := Finset.card_union_le (PMinus n S φ) (E n S φ); omega)
  · calc S.card ≤ (PPlus n S φ ∪ W n S φ ∪ N2U n S φ).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_union, mem_W, mem_N2U]
          by_cases h1 : p ∈ PPlus n S φ
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : p ∈ PMinus n S φ
            · exact Or.inl (Or.inr ⟨h2, h1⟩)
            · exact Or.inr ⟨hp, h2, h1⟩
      _ ≤ _ := (Finset.card_union_le _ _).trans (by
          have := Finset.card_union_le (PPlus n S φ) (W n S φ); omega)

/-- **Lemma W.** At a generic direction, `|S| ≤ 2U + min (|W|, |E|) + |N2U|`, and every
`w ∈ W`, `e ∈ E` give a window chord `w → e`. -/
theorem lemma_W {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ) :
    S.card ≤ 2 * 2 ^ (n - 3) + (W n S φ).card + (N2U n S φ).card ∧
      S.card ≤ 2 * 2 ^ (n - 3) + (E n S φ).card + (N2U n S φ).card ∧
      ∀ w ∈ W n S φ, ∀ e ∈ E n S φ, e ≠ w ∧ InWindow n φ (e - w) := by
  obtain ⟨h1, h2⟩ := card_le_PMinus_add (n := n) (S := S) (φ := φ)
  have h3 := card_PMinus_le hG
  have h4 := card_PPlus_le hG
  exact ⟨by omega, by omega, fun w hw e he => inWindow_of_mem_W_of_mem_E hn hw he⟩

/-- A rank prefix of length `m ≤ |S|` of a set on which `coneL a` is injective has at least
`m` points. -/
lemma le_card_rank_prefix {a : ℝ} {S : Finset ℂ} {m : ℕ} (hm : m ≤ S.card)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → coneL a p ≠ coneL a q) :
    m ≤ (@Finset.filter ℂ (fun p => lowCount a S p < m) (Classical.decPred _) S).card := by
  classical
  have hlt : ∀ p ∈ S, ∀ q ∈ S, coneL a p < coneL a q → lowCount a S p < lowCount a S q := by
    intro p hp q hq hpq
    unfold lowCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨p, by simp only [Finset.mem_filter]; exact ⟨hp, hpq⟩,
        by simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]⟩
    · intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans hpq⟩
  have hrange : ∀ p ∈ S, lowCount a S p < S.card := fun p hp => by
    unfold lowCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨p, hp, by simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]⟩
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := Finset.range S.card)
    (fun p _ => lowCount a S p) (fun p hp => Finset.mem_range.mpr (hrange p hp))
    (fun p q hp hq hpq => by
      by_contra hne
      rcases lt_or_gt_of_ne (hinj p hp q hq hne) with h | h
      · exact absurd hpq (hlt p hp q hq h).ne
      · exact absurd hpq (hlt q hq p hp h).ne')
    (by rw [Finset.card_range])
  calc m = (Finset.range m).card := (Finset.card_range m).symm
    _ ≤ ((@Finset.filter ℂ (fun p => lowCount a S p < m) (Classical.decPred _) S).image
          (lowCount a S)).card := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨p, hp, hpi⟩ := hsurj i (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hi) hm))
        rw [Finset.mem_image]
        exact ⟨p, by simp only [Finset.mem_filter]; exact ⟨hp, hpi ▸ Finset.mem_range.mp hi⟩,
          hpi.symm⟩
    _ ≤ _ := Finset.card_image_le

/-- **Lemma W (exact identity).** At a generic direction with `2U ≤ |S|`,
`|P_-| = |P_+| = 2U`, `|S| = 2U + |W| + |N2U|` and `|W| = |E|`. -/
theorem lemma_W_exact {n : ℕ} {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ)
    (hS : 2 * 2 ^ (n - 3) ≤ S.card) :
    (PMinus n S φ).card = 2 * 2 ^ (n - 3) ∧ (PPlus n S φ).card = 2 * 2 ^ (n - 3) ∧
      S.card = 2 * 2 ^ (n - 3) + (W n S φ).card + (N2U n S φ).card ∧
      (W n S φ).card = (E n S φ).card := by
  classical
  have hM : (PMinus n S φ).card = 2 * 2 ^ (n - 3) :=
    le_antisymm (card_PMinus_le hG) (le_card_rank_prefix hS fun p hp q hq hpq h =>
      (hG p hp q hq hpq).2.1 (by rw [coneL_sub, h, sub_self]))
  have hP : (PPlus n S φ).card = 2 * 2 ^ (n - 3) :=
    le_antisymm (card_PPlus_le hG) (le_card_rank_prefix hS fun p hp q hq hpq h =>
      (hG p hp q hq hpq).2.2 (by rw [coneL_sub, h, sub_self]))
  have hsplit : ∀ (A B : Finset ℂ), A ⊆ S → B = S.filter (· ∉ A) → S.card = A.card + B.card :=
    fun A B hA hB => by
      rw [hB, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hpA hpB => by
        simp only [Finset.mem_filter] at hpB; exact hpB.2 hpA)]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; by_cases h : p ∈ A
        · exact Or.inl h
        · exact Or.inr ⟨hp, h⟩
      · rintro (h | h)
        · exact hA h
        · exact h.1
  have hEN : ∀ (A B C D : Finset ℂ), B ⊆ S → A ⊆ S →
      C = A.filter (· ∉ B) → D = S.filter (fun p => p ∉ B ∧ p ∉ A) →
      (S.filter (· ∉ B)).card = C.card + D.card := fun A B C D _ hA hC hD => by
    rw [hC, hD, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.1)]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hpB⟩; by_cases h : p ∈ A
        · exact Or.inl ⟨h, hpB⟩
        · exact Or.inr ⟨hp, hpB, h⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨hA h, h'⟩
        · exact ⟨h, h'.1⟩
  have hWdef : W n S φ = (PMinus n S φ).filter (· ∉ PPlus n S φ) := by
    ext p; simp only [mem_W, Finset.mem_filter]
  have hEdef : E n S φ = (PPlus n S φ).filter (· ∉ PMinus n S φ) := by
    ext p; simp only [mem_E, Finset.mem_filter]
  have hN1 : N2U n S φ = S.filter (fun p => p ∉ PPlus n S φ ∧ p ∉ PMinus n S φ) := by
    ext p; simp only [mem_N2U, Finset.mem_filter]; tauto
  have hN2 : N2U n S φ = S.filter (fun p => p ∉ PMinus n S φ ∧ p ∉ PPlus n S φ) := by
    ext p; simp only [mem_N2U, Finset.mem_filter]
  have hPMS : PMinus n S φ ⊆ S := fun _ h => (mem_PMinus.mp h).1
  have hPPS : PPlus n S φ ⊆ S := fun _ h => (mem_PPlus.mp h).1
  have e1 := hsplit (PPlus n S φ) _ hPPS rfl
  have e2 := hEN (PMinus n S φ) (PPlus n S φ) (W n S φ) (N2U n S φ) hPPS hPMS hWdef hN1
  have e3 := hsplit (PMinus n S φ) _ hPMS rfl
  have e4 := hEN (PPlus n S φ) (PMinus n S φ) (E n S φ) (N2U n S φ) hPMS hPPS hEdef hN2
  exact ⟨hM, hP, by omega, by omega⟩

/-! ### Corollary C and Lemma V -/

/-- **Corollary C, in-neighbours.** An in-neighbour of a point of `N2U` is not in `P_+`. -/
lemma not_mem_PPlus_of_in {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} {x a : ℂ}
    (hx : x ∈ N2U n S φ) (hax : a ≠ x) (haw : InWindow n φ (x - a)) : a ∉ PPlus n S φ := by
  intro ha
  obtain ⟨hxS, _, hxP⟩ := mem_N2U.mp hx
  have h1 := lemma_H_plus ha hxS hxP
  have h2 := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hax.symm, haw⟩).2
  rw [show a - x = -(x - a) by ring, show coneL (φ + π / n) (-(x - a)) =
    -coneL (φ + π / n) (x - a) by simp only [coneL, Complex.neg_im, Complex.neg_re]; ring] at h1
  linarith

/-- **Corollary C, out-neighbours.** An out-neighbour of a point of `N2U` is not in `P_-`. -/
lemma not_mem_PMinus_of_out {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} {x b : ℂ}
    (hx : x ∈ N2U n S φ) (hbx : b ≠ x) (hbw : InWindow n φ (b - x)) : b ∉ PMinus n S φ := by
  intro hb
  obtain ⟨hxS, hxM, _⟩ := mem_N2U.mp hx
  have h1 := lemma_H_minus hb hxS hxM
  have h2 := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hbx, hbw⟩).1
  rw [show x - b = -(b - x) by ring, show coneL (φ - π / n) (-(b - x)) =
    -coneL (φ - π / n) (b - x) by simp only [coneL, Complex.neg_im, Complex.neg_re]; ring] at h1
  linarith

/-- **Lemma V.** Two peaks form no window chord. -/
theorem not_inWindow_of_mem_RR {S : Finset ℂ} {n : ℕ} {φ : ℝ} {x y : ℂ}
    (hx : x ∈ RR S n φ) (hy : y ∈ RR S n φ) (hxy : x ≠ y) : ¬ InWindow n φ (y - x) := by
  intro h
  obtain ⟨hxR, hxall⟩ := mem_RR.mp hx
  obtain ⟨hyR, hyall⟩ := mem_RR.mp hy
  have h1 := (hxall y (mem_R.mp hyR).1 hxy.symm).2 h
  have h2 := (hyall x (mem_R.mp hxR).1 hxy).1 h
  linarith

/-- A pair with no window chord either way is strictly above in both boundary forms, one way. -/
lemma above_or_above {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (h1 : ¬ InWindow n φ (q - p)) (h2 : ¬ InWindow n φ (p - q)) :
    (0 < coneL (φ - π / n) (q - p) ∧ 0 < coneL (φ + π / n) (q - p)) ∨
      (0 < coneL (φ - π / n) (p - q) ∧ 0 < coneL (φ + π / n) (p - q)) := by
  obtain ⟨_, hm, hp'⟩ := hG p hp q hq hpq
  have hneg : ∀ a : ℝ, coneL a (p - q) = -coneL a (q - p) := fun a => by
    simp only [coneL, Complex.sub_im, Complex.sub_re]; ring
  rcases lt_or_gt_of_ne hm with hm | hm <;> rcases lt_or_gt_of_ne hp' with hp' | hp'
  · exact Or.inr ⟨by rw [hneg]; linarith, by rw [hneg]; linarith⟩
  · exact absurd ((inWindow_iff_cone hn).mpr ⟨by rw [hneg]; linarith,
      by rw [hneg]; linarith⟩).2 h2
  · exact absurd ((inWindow_iff_cone hn).mpr ⟨hm, hp'⟩).2 h1
  · exact Or.inl ⟨hm, hp'⟩

/-! ### Lemma G -/

/-- **Lemma G.** Let `x, y` be peaks of `N2U`, `a ∈ W` an in-neighbour of `x` and `b ∈ E` an
out-neighbour of `y`. Then the in-offset `off (x - a)` exceeds the out-offset `off (b - y)` by
more than `u`. -/
theorem lemma_G {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S) {φ : ℝ}
    (hG : GenericDir n S φ) {x y a b : ℂ} (hx : x ∈ N2U n S φ) (hy : y ∈ N2U n S φ)
    (hxR : x ∈ RR S n φ) (hyR : y ∈ RR S n φ)
    (ha : a ∈ W n S φ) (hax : a ≠ x) (haw : InWindow n φ (x - a))
    (hb : b ∈ E n S φ) (hby : b ≠ y) (hbw : InWindow n φ (b - y)) :
    windowLift φ (b - y) + π / n < windowLift φ (x - a) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu4 : 4 * (π / (n : ℝ)) ≤ π := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  obtain ⟨hxS, hxM, hxP⟩ := mem_N2U.mp hx
  obtain ⟨hyS, hyM, hyP⟩ := mem_N2U.mp hy
  obtain ⟨haM, _⟩ := mem_W.mp ha
  obtain ⟨hbP, _⟩ := mem_E.mp hb
  have haS := W_subset ha
  have hbS := E_subset hb
  have hxall := (mem_RR.mp hxR).2
  have hyall := (mem_RR.mp hyR).2
  have hα := (hxall a haS hax).1 haw
  have hαw := windowLift_mem hn1 haw
  have hβ := (hyall b hbS hby).2 hbw
  have hβw := windowLift_mem hn1 hbw
  by_cases hxy : x = y
  · subst hxy
    have h := turn_gap hn2 hB haS hxS hbS hax hby.symm (cong2Pi_windowLift φ _)
      (cong2Pi_windowLift φ _)
    rcases lt_abs.mp h with h | h <;> linarith
  have hnw1 := not_inWindow_of_mem_RR hxR hyR hxy
  have hnw2 := not_inWindow_of_mem_RR hyR hxR (Ne.symm hxy)
  rcases above_or_above hn3 hG hxS hyS hxy hnw1 hnw2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `y` above `x`: `b` is an out-neighbour of `x` with a larger out-offset.
    obtain ⟨θ, hθ, hθ1, hθ2⟩ := lift_of_above hn3 h1 h2
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hbx1 : 0 < coneL (φ - π / n) (b - x) := by
      rw [show b - x = (b - y) + (y - x) by ring, coneL_add]
      have := ((inWindow_iff_cone hn3).mp ⟨sub_ne_zero.mpr hby, hbw⟩).1
      linarith
    have hbxW := (inWindow_iff_cone hn3).mpr ⟨hbx1, lemma_H_plus hbP hxS hxP⟩
    have hbx : b ≠ x := sub_ne_zero.mp hbxW.1
    have hγ := (hxall b hbS hbx).2 hbxW.2
    have hγw := windowLift_mem hn1 hbxW.2
    have hγβ : windowLift φ (b - y) < windowLift φ (b - x) := by
      have hc : 0 < coneL (windowLift φ (b - y)) (b - x) := by
        rw [show b - x = (b - y) + (y - x) by ring, coneL_add,
          coneL_lift (cong2Pi_windowLift φ (b - y)), sub_self, Real.sin_zero, mul_zero,
          zero_add]
        exact coneL_pos_of_lift hyx hθ (by linarith) (by linarith)
      exact (lift_of_coneL_pos (cong2Pi_windowLift φ (b - x)) hc (by linarith)
        (by linarith)).1
    have h := turn_gap hn2 hB haS hxS hbS hax hbx.symm (cong2Pi_windowLift φ _)
      (cong2Pi_windowLift φ _)
    rcases lt_abs.mp h with h | h <;> linarith
  · -- `x` above `y`: `a` is an in-neighbour of `y` with a smaller in-offset.
    obtain ⟨θ, hθ, hθ1, hθ2⟩ := lift_of_above hn3 h1 h2
    have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hya2 : coneL (φ + π / n) (y - a) < 0 := by
      rw [show y - a = (x - a) - (x - y) by ring, coneL_sub]
      have := ((inWindow_iff_cone hn3).mp ⟨sub_ne_zero.mpr hax.symm, haw⟩).2
      linarith
    have hyaW := (inWindow_iff_cone hn3).mpr ⟨lemma_H_minus haM hyS hyM, hya2⟩
    have hay : a ≠ y := fun h => hyaW.1 (by rw [h, sub_self])
    have hγ := (hyall a haS hay).1 hyaW.2
    have hγw := windowLift_mem hn1 hyaW.2
    have hγα : windowLift φ (y - a) < windowLift φ (x - a) := by
      have hc : coneL (windowLift φ (x - a)) (y - a) < 0 := by
        rw [show y - a = (x - a) - (x - y) by ring, coneL_sub,
          coneL_lift (cong2Pi_windowLift φ (x - a)), sub_self, Real.sin_zero, mul_zero,
          zero_sub, neg_lt_zero]
        exact coneL_pos_of_lift hxy' hθ (by linarith) (by linarith)
      exact (lift_of_coneL_neg (cong2Pi_windowLift φ (y - a)) hc (by linarith)
        (by linarith)).2
    have h := turn_gap hn2 hB haS hyS hbS hay hby.symm (cong2Pi_windowLift φ _)
      (cong2Pi_windowLift φ _)
    rcases lt_abs.mp h with h | h <;> linarith

/-- **Lemma G, `coneL` form.** `coneL (arg (b - y) + u) (x - a) > 0`. -/
theorem lemma_G_coneL {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} (hG : GenericDir n S φ) {x y a b : ℂ} (hx : x ∈ N2U n S φ) (hy : y ∈ N2U n S φ)
    (hxR : x ∈ RR S n φ) (hyR : y ∈ RR S n φ)
    (ha : a ∈ W n S φ) (hax : a ≠ x) (haw : InWindow n φ (x - a))
    (hb : b ∈ E n S φ) (hby : b ≠ y) (hbw : InWindow n φ (b - y)) :
    0 < coneL (Complex.arg (b - y) + π / n) (x - a) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu4 : 4 * (π / (n : ℝ)) ≤ π := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hG' := lemma_G hn hB hG hx hy hxR hyR ha hax haw hb hby hbw
  have hαw := windowLift_mem hn1 haw
  have hβw := windowLift_mem hn1 hbw
  obtain ⟨m, hm⟩ := cong2Pi_windowLift φ (b - y)
  obtain ⟨j, hj⟩ := cong2Pi_windowLift φ (x - a)
  have ht : Cong2Pi (windowLift φ (x - a) - (m : ℝ) * (2 * π)) (Complex.arg (x - a)) :=
    ⟨j - m, by push_cast; linarith⟩
  exact coneL_pos_of_lift (sub_ne_zero.mpr hax.symm) ht (by linarith) (by linarith)

/-! ### Theorem X+ and Theorem X -/

/-- Peaks of `N2U` with an in-neighbour in `W` and an out-neighbour in `E`. -/
noncomputable def MStar (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun x => x ∈ RR S n φ ∧ (∃ a ∈ W n S φ, a ≠ x ∧ InWindow n φ (x - a)) ∧
    (∃ b ∈ E n S φ, b ≠ x ∧ InWindow n φ (b - x))) (Classical.decPred _) (N2U n S φ)

lemma mem_MStar {n : ℕ} {S : Finset ℂ} {φ : ℝ} {x : ℂ} :
    x ∈ MStar n S φ ↔ x ∈ N2U n S φ ∧ x ∈ RR S n φ ∧
      (∃ a ∈ W n S φ, a ≠ x ∧ InWindow n φ (x - a)) ∧
      (∃ b ∈ E n S φ, b ≠ x ∧ InWindow n φ (b - x)) := by
  simp only [MStar, Finset.mem_filter]

/-- A lift in `[θ + 2u, θ + 2π - u]` keeps a bearing out of the open arc `(θ - u, θ + 2u)`. -/
lemma not_inArc_of_lift {n : ℕ} {θ t : ℝ} {z : ℂ} (ht : Cong2Pi t (Complex.arg z))
    (h1 : θ + 2 * (π / n) ≤ t) (h2 : t ≤ θ + 2 * π - π / n) : ¬ InArc n 1 θ z := by
  rintro ⟨k, hk1, hk2⟩
  obtain ⟨m, hm⟩ := ht
  push_cast at hk2
  have hA : ((k : ℝ) - m) * (2 * π) < 0 := by linarith
  have hB : -(2 * π) < ((k : ℝ) - m) * (2 * π) := by linarith
  have hA' : ((k - m : ℤ) : ℝ) < 0 := by
    push_cast; by_contra h; replace h := not_lt.mp h; nlinarith [Real.pi_pos]
  have hB' : (-1 : ℝ) < ((k - m : ℤ) : ℝ) := by
    push_cast; by_contra h; replace h := not_lt.mp h; nlinarith [Real.pi_pos]
  have h3 : k - m < 0 := by exact_mod_cast hA'
  have h4 : -1 < k - m := by exact_mod_cast hB'
  omega

/-- **Theorem X core.** Any set `M` of peaks of `N2U`, each with an in-neighbour in `W` and an
out-neighbour in `E`, avoids an open `3u`-arc `(θ - u, θ + 2u)`; `θ = φ + O` with `O` the
largest `E`-anchored out-offset. -/
theorem arc_free_of_anchored {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} (hG : GenericDir n S φ) (M : Finset ℂ)
    (hMN : M ⊆ N2U n S φ) (hMR : M ⊆ RR S n φ)
    (hin : ∀ x ∈ M, ∃ a ∈ W n S φ, a ≠ x ∧ InWindow n φ (x - a))
    (hout : ∀ x ∈ M, ∃ b ∈ E n S φ, b ≠ x ∧ InWindow n φ (b - x)) :
    ∃ θ : ℝ, ∀ p ∈ M, ∀ q ∈ M, p ≠ q → ¬ InArc n 1 θ (q - p) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · exact ⟨0, by simp⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu4 : 4 * (π / (n : ℝ)) ≤ π := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  set f : ℂ → ℝ := fun y => outRight n φ (E n S φ) y with hf
  set θ₀ := M.sup' hM f with hθ₀
  obtain ⟨y₀, hy₀M, hy₀eq⟩ := Finset.exists_mem_eq_sup' hM f
  obtain ⟨b₀, hb₀E, hb₀y, hb₀W⟩ := hout y₀ hy₀M
  obtain ⟨b₁, hb₁E, hb₁y, hb₁W, hb₁eq⟩ := exists_outRight hb₀E hb₀y hb₀W
  have hb₁θ : windowLift φ (b₁ - y₀) = θ₀ := by rw [hb₁eq, hθ₀, hy₀eq]
  have hle : ∀ x ∈ M, ∀ b ∈ E n S φ, b ≠ x → InWindow n φ (b - x) →
      windowLift φ (b - x) ≤ θ₀ := fun x hx b hb hbx hbw =>
    (le_outRight hb hbx hbw).trans (Finset.le_sup' f hx)
  -- An upward chord `x → x'` of `M` has a lift in `(θ₀ + 2u, θ₀ + π - u)`.
  have hkey : ∀ x ∈ M, ∀ x' ∈ M, x ≠ x' → 0 < coneL (φ - π / n) (x' - x) →
      0 < coneL (φ + π / n) (x' - x) →
      ∃ δ, Cong2Pi δ (Complex.arg (x' - x)) ∧ θ₀ + 2 * (π / n) < δ ∧
        δ < θ₀ + π - π / n := by
    intro x hx x' hx' hxx' h1 h2
    obtain ⟨δ, hδ, hδ1, hδ2⟩ := lift_of_above hn3 h1 h2
    obtain ⟨a, haW, hax, haw⟩ := hin x hx
    obtain ⟨b, hbE, hbx, hbw⟩ := hout x hx
    have hxN := hMN hx
    have hx'N := hMN hx'
    have hxS := N2U_subset hxN
    have hx'S := N2U_subset hx'N
    have haS := W_subset haW
    have hbS := E_subset hbE
    have hxall := (mem_RR.mp (hMR hx)).2
    have hα := (hxall a haS hax).1 haw
    have hαw := windowLift_mem hn1 haw
    have hγ := (hxall b hbS hbx).2 hbw
    have hγw := windowLift_mem hn1 hbw
    have hγθ := hle x hx b hbE hbx hbw
    have hGap := lemma_G hn hB hG hxN (hMN hy₀M) (hMR hx) (hMR hy₀M) haW hax haw hb₁E hb₁y
      hb₁W
    rw [hb₁θ] at hGap
    have h3 := turn_gap hn2 hB haS hxS hx'S hax hxx' (cong2Pi_windowLift φ _) hδ
    have hxx'0 : x' - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxx')
    have hδ' := cong2Pi_neg_lift hxx'0 hδ
    rw [neg_sub] at hδ'
    have hδ'' : Cong2Pi (δ - π) (Complex.arg (x - x')) := by
      obtain ⟨m, hm⟩ := hδ'
      exact ⟨m - 1, by push_cast; linarith⟩
    have h4 := turn_gap hn2 hB hx'S hxS hbS (Ne.symm hxx') hbx.symm hδ''
      (cong2Pi_windowLift φ _)
    refine ⟨δ, hδ, ?_, ?_⟩
    · rcases lt_abs.mp h3 with h | h <;> linarith
    · rcases lt_abs.mp h4 with h | h <;> linarith
  refine ⟨θ₀, fun p hp q hq hpq => ?_⟩
  have hpS := N2U_subset (hMN hp)
  have hqS := N2U_subset (hMN hq)
  rcases above_or_above hn3 hG hpS hqS hpq (not_inWindow_of_mem_RR (hMR hp) (hMR hq) hpq)
    (not_inWindow_of_mem_RR (hMR hq) (hMR hp) (Ne.symm hpq)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨δ, hδ, hδ1, hδ2⟩ := hkey p hp q hq hpq h1 h2
    exact not_inArc_of_lift hδ (by linarith) (by linarith)
  · obtain ⟨δ, hδ, hδ1, hδ2⟩ := hkey q hq p hp (Ne.symm hpq) h1 h2
    have hδ' := cong2Pi_neg_lift (sub_ne_zero.mpr hpq) hδ
    rw [neg_sub] at hδ'
    exact not_inArc_of_lift hδ' (by linarith) (by linarith)

/-- **Theorem X+ (unconditional).** At every generic direction the peaks of `N2U` that have an
in-neighbour in `W` and an out-neighbour in `E` avoid an open `3u`-arc and number at most `U`. -/
theorem theorem_X_plus {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} (hG : GenericDir n S φ) :
    (MStar n S φ).card ≤ 2 ^ (n - 3) ∧
      ∃ θ : ℝ, ∀ p ∈ MStar n S φ, ∀ q ∈ MStar n S φ, p ≠ q → ¬ InArc n 1 θ (q - p) := by
  obtain ⟨θ, hθ⟩ := arc_free_of_anchored hn hB hG (MStar n S φ)
    (fun _ h => (mem_MStar.mp h).1) (fun _ h => (mem_MStar.mp h).2.1)
    (fun _ h => (mem_MStar.mp h).2.2.1) (fun _ h => (mem_MStar.mp h).2.2.2)
  have hsub : MStar n S φ ⊆ S := fun _ h => N2U_subset (mem_MStar.mp h).1
  have hc := card_le_of_arc_free (j := 1) (by omega) (MStar n S φ)
    (strictAngleBound_mono hB hsub) θ hθ
  rw [show n - 2 - 1 = n - 3 by omega] at hc
  exact ⟨hc, θ, hθ⟩

/-- If every point of `N2U` is a peak, then every point of `N2U` is anchored in `W` and `E`. -/
theorem N2U_subset_MStar {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ}
    (hsub : N2U n S φ ⊆ RR S n φ) : N2U n S φ ⊆ MStar n S φ := by
  intro x hx
  have hxR := hsub hx
  obtain ⟨hxS, ⟨b, hbS, hbx, hbw⟩, ⟨a, haS, hax, haw⟩⟩ := mem_R.mp (mem_RR.mp hxR).1
  have haN : a ∉ N2U n S φ := fun h => not_inWindow_of_mem_RR (hsub h) hxR hax haw
  have hbN : b ∉ N2U n S φ := fun h => not_inWindow_of_mem_RR hxR (hsub h) hbx.symm hbw
  have haP := not_mem_PPlus_of_in hn hx hax haw
  have hbM := not_mem_PMinus_of_out hn hx hbx hbw
  have haM : a ∈ PMinus n S φ := by
    by_contra h; exact haN (mem_N2U.mpr ⟨haS, h, haP⟩)
  have hbP : b ∈ PPlus n S φ := by
    by_contra h; exact hbN (mem_N2U.mpr ⟨hbS, hbM, h⟩)
  exact mem_MStar.mpr ⟨hx, hxR, ⟨a, mem_W.mpr ⟨haM, haP⟩, hax, haw⟩,
    ⟨b, mem_E.mpr ⟨hbP, hbM⟩, hbx, hbw⟩⟩

/-- **Theorem X (Conjecture X, selector-free).** At a generic direction where every point of
`N2U` is a peak, `N2U` avoids an open `3u`-arc and `|N2U| ≤ U`. -/
theorem theorem_X {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} (hG : GenericDir n S φ) (hsub : N2U n S φ ⊆ RR S n φ) :
    (N2U n S φ).card ≤ 2 ^ (n - 3) ∧
      ∃ θ : ℝ, ∀ p ∈ N2U n S φ, ∀ q ∈ N2U n S φ, p ≠ q → ¬ InArc n 1 θ (q - p) := by
  have hM := N2U_subset_MStar (by omega) hsub
  obtain ⟨hc, θ, hθ⟩ := theorem_X_plus hn hB hG
  exact ⟨(Finset.card_le_card hM).trans hc, θ, fun p hp q hq => hθ p (hM hp) q (hM hq)⟩

/-! ### Lemma SC -/

/-- Open south cone of `s`: sites strictly below `s` in both boundary forms. -/
noncomputable def SouthCone (n : ℕ) (S : Finset ℂ) (φ : ℝ) (s : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun p => 0 < coneL (φ - π / n) (s - p) ∧ 0 < coneL (φ + π / n) (s - p))
    (Classical.decPred _) S

/-- **Lemma SC.** At a generic direction the rank count of a source `s` in `coneL (φ - u)` is
its south cone count, and the rank count of a sink `t` in `coneL (φ + u)` is its south cone
count. So `r_-(s) = 1 + |South(s)|` and `r_+(t) = 1 + |South(t)|`. -/
theorem lemma_SC {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} (hG : GenericDir n S φ) :
    (∀ s ∈ S, ¬ DownEvent S n φ s → lowCount (φ - π / n) S s = (SouthCone n S φ s).card) ∧
    (∀ t ∈ S, ¬ UpEvent S n φ t → lowCount (φ + π / n) S t = (SouthCone n S φ t).card) := by
  have hneg : ∀ (a : ℝ) (z w : ℂ), coneL a (w - z) = -coneL a (z - w) := fun a z w => by
    simp only [coneL, Complex.sub_im, Complex.sub_re]; ring
  constructor
  · intro s hs hsrc
    unfold lowCount SouthCone
    congr 1
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    rw [show coneL (φ - π / n) p < coneL (φ - π / n) s ↔ 0 < coneL (φ - π / n) (s - p) by
      rw [coneL_sub]; constructor <;> intro h <;> linarith]
    constructor
    · intro h1
      have hps : p ≠ s := by rintro rfl; simp [coneL] at h1
      refine ⟨h1, ?_⟩
      rcases lt_or_gt_of_ne (hG p hp s hs hps).2.2 with h2 | h2
      · exact absurd ⟨p, hp, hps, ((inWindow_iff_cone hn).mpr ⟨h1, h2⟩).2⟩ hsrc
      · exact h2
    · exact fun h => h.1
  · intro t ht hsnk
    unfold lowCount SouthCone
    congr 1
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    rw [show coneL (φ + π / n) p < coneL (φ + π / n) t ↔ 0 < coneL (φ + π / n) (t - p) by
      rw [coneL_sub]; constructor <;> intro h <;> linarith]
    constructor
    · intro h2
      have hpt : p ≠ t := by rintro rfl; simp [coneL] at h2
      refine ⟨?_, h2⟩
      rcases lt_or_gt_of_ne (hG p hp t ht hpt).2.1 with h1 | h1
      · refine absurd ⟨p, hp, hpt, ((inWindow_iff_cone hn).mpr ⟨?_, ?_⟩).2⟩ hsnk
        · rw [hneg]; linarith
        · rw [hneg]; linarith
      · rw [← neg_neg (coneL _ (t - p)), ← hneg]
        linarith [show coneL (φ - π / n) (p - t) = -coneL (φ - π / n) (t - p) from hneg _ _ _]
    · exact fun h => h.2

/-! ### Corollary X3 -/

/-- If every point of `N2U` lies in `R`, every peak of `N2U` lies in `MStar`: its lowest
in-neighbour is a source, hence in `W`, and its highest out-neighbour is a sink, hence in `E`. -/
theorem mem_MStar_of_N2U_subset_R {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ}
    (hR : N2U n S φ ⊆ R S n φ) {x : ℂ} (hx : x ∈ N2U n S φ) (hxR : x ∈ RR S n φ) :
    x ∈ MStar n S φ := by
  obtain ⟨_, ⟨b, hbS, hbx, hbw⟩, ⟨a, haS, hax, haw⟩⟩ := mem_R.mp (mem_RR.mp hxR).1
  obtain ⟨m, hmA, hmin⟩ := Finset.exists_min_image
    (@Finset.filter ℂ (fun p => p ≠ x ∧ InWindow n φ (x - p)) (Classical.decPred _) S)
    (fun p => coneL (φ - π / n) p) ⟨a, by simp only [Finset.mem_filter]; exact ⟨haS, hax, haw⟩⟩
  simp only [Finset.mem_filter] at hmA
  obtain ⟨hmS, hmx, hmw⟩ := hmA
  have hmsrc : ¬ DownEvent S n φ m := by
    rintro ⟨w, hwS, hwm, hww⟩
    have h := inWindow_add hn (sub_ne_zero.mpr hmx.symm) (sub_ne_zero.mpr hwm.symm) hmw hww
    rw [show x - m + (m - w) = x - w by ring] at h
    have h1 := hmin w (by
      simp only [Finset.mem_filter]
      exact ⟨hwS, fun h' => h.1 (by rw [h', sub_self]), h.2⟩)
    have h2 := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hwm.symm, hww⟩).1
    rw [coneL_sub] at h2
    linarith
  obtain ⟨m', hmB, hmax⟩ := Finset.exists_max_image
    (@Finset.filter ℂ (fun q => q ≠ x ∧ InWindow n φ (q - x)) (Classical.decPred _) S)
    (fun q => coneL (φ - π / n) q) ⟨b, by simp only [Finset.mem_filter]; exact ⟨hbS, hbx, hbw⟩⟩
  simp only [Finset.mem_filter] at hmB
  obtain ⟨hm'S, hm'x, hm'w⟩ := hmB
  have hmsnk : ¬ UpEvent S n φ m' := by
    rintro ⟨w, hwS, hwm, hww⟩
    have h := inWindow_add hn (sub_ne_zero.mpr hwm) (sub_ne_zero.mpr hm'x) hww hm'w
    rw [show w - m' + (m' - x) = w - x by ring] at h
    have h1 := hmax w (by
      simp only [Finset.mem_filter]
      exact ⟨hwS, fun h' => h.1 (by rw [h', sub_self]), h.2⟩)
    have h2 := ((inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hwm, hww⟩).1
    rw [coneL_sub] at h2
    linarith
  have hmP := not_mem_PPlus_of_in hn hx hmx hmw
  have hm'M := not_mem_PMinus_of_out hn hx hm'x hm'w
  have hmM : m ∈ PMinus n S φ := by
    by_contra h
    exact hmsrc (mem_R.mp (hR (mem_N2U.mpr ⟨hmS, h, hmP⟩))).2.2
  have hm'P : m' ∈ PPlus n S φ := by
    by_contra h
    exact hmsnk (mem_R.mp (hR (mem_N2U.mpr ⟨hm'S, hm'M, h⟩))).2.1
  exact mem_MStar.mpr ⟨hx, hxR, ⟨m, mem_W.mpr ⟨hmM, hmP⟩, hmx, hmw⟩,
    ⟨m', mem_E.mpr ⟨hm'P, hm'M⟩, hm'x, hm'w⟩⟩

open Classical in
/-- **Corollary X3.** If every point of `N2U` lies in `R`, every peak of `N2U` lies in `MStar`,
so `|N2U| ≤ U + |N2U ∩ RL|`. -/
theorem corollary_X3 {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} (hG : GenericDir n S φ) (hR : N2U n S φ ⊆ R S n φ) :
    N2U n S φ ∩ RR S n φ ⊆ MStar n S φ ∧
      (N2U n S φ).card ≤ 2 ^ (n - 3) + (N2U n S φ ∩ RL S n φ).card := by
  have h1 : N2U n S φ ∩ RR S n φ ⊆ MStar n S φ := fun x hx => by
    rw [Finset.mem_inter] at hx
    exact mem_MStar_of_N2U_subset_R (by omega) hR hx.1 hx.2
  refine ⟨h1, ?_⟩
  have hsplit : N2U n S φ ⊆ (N2U n S φ ∩ RR S n φ) ∪ (N2U n S φ ∩ RL S n φ) := by
    intro x hx
    have hxR : x ∈ RL S n φ ∪ RR S n φ := R_eq_RL_union_RR (by omega) hB φ ▸ hR hx
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    rcases Finset.mem_union.mp hxR with h | h
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl ⟨hx, h⟩
  have h2 := Finset.card_le_card hsplit
  have h3 := Finset.card_union_le (N2U n S φ ∩ RR S n φ) (N2U n S φ ∩ RL S n φ)
  have h4 := Finset.card_le_card h1
  have h5 := (theorem_X_plus hn hB hG).1
  omega

/-! ### Butterfly centre -/

/-- **Butterfly centre.** When `W` and `E` are nonempty, the point `O` on the two rank boundary
lines `coneL (φ - u) O = c_-` and `coneL (φ + u) O = c_+` has `O - w` and `e - O` in the window
for every `w ∈ W` and `e ∈ E`. -/
theorem exists_butterfly_centre {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ}
    (hW : (W n S φ).Nonempty) (hE : (E n S φ).Nonempty) :
    ∃ O : ℂ, (∀ w ∈ W n S φ, w ≠ O ∧ InWindow n φ (O - w)) ∧
      (∀ e ∈ E n S φ, e ≠ O ∧ InWindow n φ (e - O)) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu2 : 2 * (π / (n : ℝ)) < π := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  set a₁ := φ - π / n with ha₁
  set a₂ := φ + π / n with ha₂
  have hlt1 : ∀ w ∈ W n S φ, ∀ e ∈ E n S φ, coneL a₁ w < coneL a₁ e := fun w hw e he => by
    have h := lemma_H_minus (mem_W.mp hw).1 (E_subset he) (mem_E.mp he).2
    rw [coneL_sub] at h; linarith
  have hlt2 : ∀ w ∈ W n S φ, ∀ e ∈ E n S φ, coneL a₂ e < coneL a₂ w := fun w hw e he => by
    have h := lemma_H_plus (mem_E.mp he).1 (W_subset hw) (mem_W.mp hw).2
    rw [coneL_sub] at h; linarith
  set c₁ := ((W n S φ).sup' hW (coneL a₁) + (E n S φ).inf' hE (coneL a₁)) / 2 with hc₁
  set c₂ := ((E n S φ).sup' hE (coneL a₂) + (W n S φ).inf' hW (coneL a₂)) / 2 with hc₂
  have hs1 : (W n S φ).sup' hW (coneL a₁) < (E n S φ).inf' hE (coneL a₁) :=
    (Finset.sup'_lt_iff hW).mpr fun w hw => (Finset.lt_inf'_iff hE).mpr fun e he =>
      hlt1 w hw e he
  have hs2 : (E n S φ).sup' hE (coneL a₂) < (W n S φ).inf' hW (coneL a₂) :=
    (Finset.sup'_lt_iff hE).mpr fun e he => (Finset.lt_inf'_iff hW).mpr fun w hw =>
      hlt2 w hw e he
  have hD : 0 < Real.sin a₂ * Real.cos a₁ - Real.cos a₂ * Real.sin a₁ := by
    rw [← Real.sin_sub, show a₂ - a₁ = 2 * (π / n) by rw [ha₁, ha₂]; ring]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hu2
  set D := Real.sin a₂ * Real.cos a₁ - Real.cos a₂ * Real.sin a₁ with hD_def
  set O : ℂ := ⟨(c₁ * Real.cos a₂ - c₂ * Real.cos a₁) / D,
    (c₁ * Real.sin a₂ - c₂ * Real.sin a₁) / D⟩ with hO
  have hO1 : coneL a₁ O = c₁ := by
    simp only [coneL, hO]
    field_simp
    rw [hD_def]
    ring
  have hO2 : coneL a₂ O = c₂ := by
    simp only [coneL, hO]
    field_simp
    rw [hD_def]
    ring
  refine ⟨O, fun w hw => ?_, fun e he => ?_⟩
  · have h1 : 0 < coneL a₁ (O - w) := by
      rw [coneL_sub, hO1]
      linarith [Finset.le_sup' (coneL a₁) hw]
    have h2 : coneL a₂ (O - w) < 0 := by
      rw [coneL_sub, hO2]
      linarith [Finset.inf'_le (coneL a₂) hw]
    have h := (inWindow_iff_cone hn).mpr ⟨h1, h2⟩
    exact ⟨fun h' => h.1 (by rw [h', sub_self]), h.2⟩
  · have h1 : 0 < coneL a₁ (e - O) := by
      rw [coneL_sub, hO1]
      linarith [Finset.inf'_le (coneL a₁) he]
    have h2 : coneL a₂ (e - O) < 0 := by
      rw [coneL_sub, hO2]
      linarith [Finset.le_sup' (coneL a₂) he]
    have h := (inWindow_iff_cone hn).mpr ⟨h1, h2⟩
    exact ⟨fun h' => h.1 (by rw [h', sub_self]), h.2⟩

/-- A generic direction with `N2U ⊆ RR` and `|S| > 3U` gives a `k`-butterfly with
`|S| ≤ 3U + k`, centred on the two rank boundary lines. -/
theorem hasButterfly_of_N2U_subset_RR {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} (hG : GenericDir n S φ)
    (hsub : N2U n S φ ⊆ RR S n φ) (hbig : 3 * 2 ^ (n - 3) < S.card) :
    ∃ (k : ℕ) (O : ℂ), 0 < k ∧ HasButterfly n k S φ O ∧ S.card ≤ 3 * 2 ^ (n - 3) + k := by
  obtain ⟨hW, hE, _⟩ := lemma_W (by omega) hG
  have hX := (theorem_X hn hB hG hsub).1
  have hWn : (W n S φ).Nonempty := Finset.card_pos.mp (by omega)
  have hEn : (E n S φ).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨O, hWO, hEO⟩ := exists_butterfly_centre (by omega) hWn hEn
  refine ⟨min (W n S φ).card (E n S φ).card, O, ?_,
    ⟨W n S φ, E n S φ, W_subset, E_subset, min_le_left _ _, min_le_right _ _, hWO, hEO⟩, ?_⟩
  · rcases le_total (W n S φ).card (E n S φ).card with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  · rcases le_total (W n S φ).card (E n S φ).card with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega

/-! ### All-`n` Sendov bridge -/

/-- **Bridge.** A generic direction where every point of `N2U` is a peak bounds a valid set by
`5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_N2U_subset_RR {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} (hG : GenericDir n S φ)
    (hsub : N2U n S φ ⊆ RR S n φ) : S.card ≤ 5 * 2 ^ (n - 3) := by
  by_cases hbig : 3 * 2 ^ (n - 3) < S.card
  · obtain ⟨k, O, hk, hBF, hN⟩ := hasButterfly_of_N2U_subset_RR hn hB hG hsub hbig
    exact card_le_five_mul_of_butterfly hn hk S hB hBF hN
  · omega

/-- **All-`n` Sendov from `(P)` at levels `n ≥ 7`.** If every valid set above `5 * 2 ^ (n - 3)`
at a level `n ≥ 7` has a generic direction where every point of `N2U` is a peak, Sendov's
determination holds at every level `n ≥ 3`. -/
theorem sendov_all_n_of_P_ge7
    (hP : ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, GenericDir n S φ ∧ N2U n S φ ⊆ RR S n φ)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_butterfly_ge7 (fun m hm S hS hc => by
    obtain ⟨φ, hG, hsub⟩ := hP m hm S hS (by omega)
    obtain ⟨k, O, hk, hBF, hN⟩ := hasButterfly_of_N2U_subset_RR (by omega) hS hG hsub (by omega)
    exact ⟨k, φ, O, hk, hBF, hN⟩) hn h1 h2

/-- **Cardinal form of the bridge at levels `n ≥ 7`.** -/
theorem card_le_five_mul_of_P_ge7
    (hP : ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, GenericDir n S φ ∧ N2U n S φ ⊆ RR S n φ)
    {n : ℕ} (hn : 7 ≤ n) (S : Finset ℂ) (hB : StrictAngleBound (π / n) S) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  by_contra hlt
  obtain ⟨φ, hG, hsub⟩ := hP n hn S hB (by omega)
  exact hlt (card_le_five_mul_of_N2U_subset_RR (by omega) hB hG hsub)

end PlanarWindow

end Erdos504
