import Erdos504.SiteWeight
import Erdos504.SiteWeightPacking
import Erdos504.SiteWeightEndpoint
import Erdos504.SiteWeightPolar
import Erdos504.SiteWeightSixProof

/-!
# INS-MIN scoping wrapper (Track 4, `v5.3` Rank 1 Step 1)

Write `U = 2 ^ (n - 3)` and `hW n` for `∀ Q, StrictAngleBound (π / n) Q → siteWeight n Q ≤ 5U`.

* `pencilSlotSet_bddAbove`, `pencilSlotCount_erase_le`, `siteSlotCount_le_erase`,
  `strictAngleBound_of_subset`: bounded slot sets, deletion monotonicity, angle heredity.
* `siteWeight_le_of_card_le_six`: the base `|Q| ≤ 6` for `n ≥ 6`.
* `IsMinSiteWeightCounterexample`, `siteWeight_le_iff_no_min`: `hW n` holds iff no
  minimum-cardinality counterexample exists (`EQUIVALENT`).
* `insMinPackage`: at `n ≥ 7` a minimum counterexample satisfies all five `INS-MIN` properties.
* `sendov_all_n_of_no_min_counterexample`: conditional bridge from the open `INS-MIN` exclusion
  hypothesis to Sendov at every `n ≥ 3` (the exclusion lemma itself remains open and is not
  assumed or admitted).
-/

open scoped Real

namespace Erdos504.SiteWeight

/-! ### 1. Bounded slot sets, deletion monotonicity, heredity -/

/-- The set of slot-set sizes is bounded above (by `n`). -/
theorem pencilSlotSet_bddAbove {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) :
    BddAbove {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧ F.card = k} :=
  ⟨n, by
    rintro k ⟨F, hF, rfl⟩
    exact (card_le_pencilSlotCount hn hF).trans (pencilSlotCount_le hn D)⟩

theorem pencil_erase_subset (Q : Finset ℂ) (x v : ℂ) : pencil (Q.erase x) v ⊆ pencil Q v := by
  intro d hd
  obtain ⟨y, hy, hne, rfl⟩ := mem_pencil.mp hd
  exact mem_pencil.mpr ⟨y, Finset.mem_of_mem_erase hy, hne, rfl⟩

/-- Deleting a point never lowers a pencil slot count (`csSup` monotonicity on bounded sets). -/
theorem pencilSlotCount_erase_le {n : ℕ} (hn : 3 ≤ n) (Q : Finset ℂ) (x v : ℂ) :
    pencilSlotCount n (pencil Q v) ≤ pencilSlotCount n (pencil (Q.erase x) v) := by
  unfold pencilSlotCount
  refine csSup_le_csSup (pencilSlotSet_bddAbove hn _) ⟨0, ∅, ⟨by simp, by simp, by simp⟩, rfl⟩ ?_
  rintro k ⟨F, hF, rfl⟩
  exact ⟨F, ⟨hF.1, hF.2.1, fun t ht d hd => hF.2.2 t ht d (pencil_erase_subset Q x v hd)⟩, rfl⟩

/-- Site-level deletion monotonicity through `pencilSlotCount_erase_le`. `3 ≤ Q.card` keeps both
`2 ≤ card` branches of `siteSlotCount` live; at `Q.card = 2` deleting the partner drops a slot
count to `0`. The kernel lemma `siteSlotCount_le_erase` (`SiteWeightSix.lean:59`) has the same
statement and is the one used below. -/
example {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ} (hQ : 3 ≤ Q.card) (x v : ℂ) :
    siteSlotCount n Q v ≤ siteSlotCount n (Q.erase x) v := by
  have h2 : 2 ≤ (Q.erase x).card := by
    have := Finset.pred_card_le_card_erase (s := Q) (a := x)
    omega
  unfold siteSlotCount
  rw [if_pos (by omega : 2 ≤ Q.card), if_pos h2]
  exact pencilSlotCount_erase_le hn Q x v

theorem strictAngleBound_of_subset {α : ℝ} {P Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound α Q) (hPQ : P ⊆ Q) : Crossing.StrictAngleBound α P :=
  fun x hx z hz y hy => hB x (hPQ hx) z (hPQ hz) y (hPQ hy)

/-! ### 2. Base `|Q| ≤ 6` -/

theorem siteWeight_le_card_mul_of_sharpFree {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hs : ∀ v ∈ Q, ¬ isSharp n Q v) : siteWeight n Q ≤ Q.card * 2 ^ (n - 3) := by
  have h := Finset.sum_le_card_nsmul Q (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 3))
    fun v hv => Nat.pow_le_pow_right (by norm_num)
      (siteSlotCount_le_sub_three_of_not_isSharp hn hv (hs v hv))
  rwa [smul_eq_mul] at h

theorem siteWeight_le_of_card_le_six {n : ℕ} (hn : 6 ≤ n) {Q : Finset ℂ}
    (hQ : Q.card ≤ 6) (hB : Crossing.StrictAngleBound (Real.pi / n) Q) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  rcases (by omega : Q.card ≤ 4 ∨ Q.card = 5 ∨ Q.card = 6) with h | h | h
  · by_cases hs : ∃ p, isSharp n Q p
    · obtain ⟨p, hp⟩ := hs
      exact siteWeight_card_le_seven_of_sharp (by omega) (by omega) hB hp
    · calc siteWeight n Q ≤ Q.card * 2 ^ (n - 3) :=
            siteWeight_le_card_mul_of_sharpFree (by omega) fun v _ hv => hs ⟨v, hv⟩
        _ ≤ 5 * 2 ^ (n - 3) := Nat.mul_le_mul_right _ (by omega)
  · exact siteWeight_card_five (by omega) h hB
  · exact siteWeight_card_six_ge6 hn h hB

/-! ### 3. Minimum counterexamples -/

/-- A minimum-cardinality valid counterexample to `siteWeight n Q ≤ 5 * 2 ^ (n - 3)`. -/
structure IsMinSiteWeightCounterexample (n : ℕ) (Q : Finset ℂ) : Prop where
  valid : Crossing.StrictAngleBound (π / n) Q
  exceeds : 5 * 2 ^ (n - 3) < siteWeight n Q
  minimal : ∀ P : Finset ℂ, Crossing.StrictAngleBound (π / n) P → P.card < Q.card →
    siteWeight n P ≤ 5 * 2 ^ (n - 3)

theorem exists_isMin_of_not {n : ℕ}
    (h : ¬ ∀ Q : Finset ℂ, Crossing.StrictAngleBound (π / n) Q →
      siteWeight n Q ≤ 5 * 2 ^ (n - 3)) :
    ∃ Q, IsMinSiteWeightCounterexample n Q := by
  classical
  have hex : ∃ k, ∃ Q : Finset ℂ, Crossing.StrictAngleBound (π / n) Q ∧ Q.card = k ∧
      5 * 2 ^ (n - 3) < siteWeight n Q := by
    simp only [not_forall, not_le] at h
    obtain ⟨Q, hB, hW⟩ := h
    exact ⟨Q.card, Q, hB, rfl, hW⟩
  obtain ⟨Q, hB, hk, hW⟩ := Nat.find_spec hex
  refine ⟨Q, hB, hW, fun P hP hlt => ?_⟩
  by_contra hPW
  exact Nat.find_min hex (hk ▸ hlt) ⟨P, hP, rfl, not_le.mp hPW⟩

/-- **`EQUIVALENT`.** `hW n` holds iff no minimum counterexample exists. -/
theorem siteWeight_le_iff_no_min {n : ℕ} :
    (∀ Q : Finset ℂ, Crossing.StrictAngleBound (π / n) Q → siteWeight n Q ≤ 5 * 2 ^ (n - 3)) ↔
      ∀ Q, ¬ IsMinSiteWeightCounterexample n Q := by
  constructor
  · intro hW Q hQ
    exact absurd (hW Q hQ.valid) (not_le.mpr hQ.exceeds)
  · intro hNo
    by_contra h
    obtain ⟨Q, hQ⟩ := exists_isMin_of_not h
    exact hNo Q hQ

/-- `m = min_{v ∈ Q} 2 ^ a_v(Q)` (`0` on the empty set). -/
noncomputable def minSiteWeight (n : ℕ) (Q : Finset ℂ) : ℕ :=
  if h : Q.Nonempty then Q.inf' h (fun v => 2 ^ siteSlotCount n Q v) else 0

theorem minSiteWeight_eq {n : ℕ} {Q : Finset ℂ} (hne : Q.Nonempty) :
    minSiteWeight n Q = Q.inf' hne (fun v => 2 ^ siteSlotCount n Q v) :=
  dif_pos hne

theorem minSiteWeight_le {n : ℕ} {Q : Finset ℂ} {v : ℂ} (hv : v ∈ Q) :
    minSiteWeight n Q ≤ 2 ^ siteSlotCount n Q v := by
  rw [minSiteWeight_eq ⟨v, hv⟩]
  exact Finset.inf'_le _ hv

theorem exists_minSiteWeight {n : ℕ} {Q : Finset ℂ} (hne : Q.Nonempty) :
    ∃ x ∈ Q, minSiteWeight n Q = 2 ^ siteSlotCount n Q x ∧
      ∀ v ∈ Q, siteSlotCount n Q x ≤ siteSlotCount n Q v := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image Q (siteSlotCount n Q) hne
  refine ⟨x, hx, le_antisymm (minSiteWeight_le hx) ?_, hmin⟩
  rw [minSiteWeight_eq hne]
  exact Finset.le_inf' _ _ fun v hv => Nat.pow_le_pow_right (by norm_num) (hmin v hv)

theorem siteWeight_eq_add_erase {n : ℕ} {Q : Finset ℂ} {x : ℂ} (hx : x ∈ Q) :
    siteWeight n Q = 2 ^ siteSlotCount n Q x + ∑ v ∈ Q.erase x, 2 ^ siteSlotCount n Q v :=
  (Finset.add_sum_erase Q _ hx).symm

/-- The five `INS-MIN` properties of a minimum counterexample (`m = minSiteWeight n Q`). -/
structure InsMinPackage (n : ℕ) (Q : Finset ℂ) : Prop where
  min_eq_inf' : ∀ hne : Q.Nonempty,
    minSiteWeight n Q = Q.inf' hne (fun v => 2 ^ siteSlotCount n Q v)
  -- (1) base and exact excess
  card_ge_seven : 7 ≤ Q.card
  min_le_half : minSiteWeight n Q ≤ 2 ^ (n - 4)
  two_min_dvd : 2 * minSiteWeight n Q ∣ 5 * 2 ^ (n - 3)
  exact_excess : siteWeight n Q = 5 * 2 ^ (n - 3) + minSiteWeight n Q
  -- (2) proper subsets
  proper_bounded : ∀ P, P ⊂ Q → siteWeight n P ≤ 5 * 2 ^ (n - 3)
  -- (3) invisibility and odd multiplicity of minimum-weight sites
  invisible : ∀ x ∈ Q, 2 ^ siteSlotCount n Q x = minSiteWeight n Q →
    x ∉ Q.erase x ∧ 6 ≤ (Q.erase x).card ∧ siteWeight n (Q.erase x) = 5 * 2 ^ (n - 3) ∧
      ∀ v ∈ Q.erase x, siteSlotCount n (Q.erase x) v = siteSlotCount n Q v
  odd_min_count : Odd (Q.filter fun x => 2 ^ siteSlotCount n Q x = minSiteWeight n Q).card
  -- (4) global deletion gain cap
  gain_cap : ∀ z ∈ Q, ∑ v ∈ Q.erase z,
      (2 ^ siteSlotCount n (Q.erase z) v - 2 ^ siteSlotCount n Q v) ≤
    2 ^ siteSlotCount n Q z - minSiteWeight n Q
  no_heavy_gain : ∀ z ∈ Q, ∀ v ∈ Q.erase z, siteSlotCount n Q z ≤ siteSlotCount n Q v →
    ¬ siteSlotCount n Q v < siteSlotCount n (Q.erase z) v
  -- (5) kernel sharp-site constraints
  seven_sharp_free : Q.card = 7 → ∀ v ∈ Q, ¬ isSharp n Q v
  seven_profile : Q.card = 7 → ∀ x ∈ Q, 2 ^ siteSlotCount n Q x = minSiteWeight n Q →
    (Q.erase x).card = 6 ∧
      ((Q.erase x).filter fun v => siteSlotCount n (Q.erase x) v = n - 3).card = 4 ∧
      ((Q.erase x).filter fun v => siteSlotCount n (Q.erase x) v = n - 4).card = 2
  sharp_rest_low : 8 ≤ Q.card → ∀ p, isSharp n Q p → ∀ y ∈ Q, y ≠ p →
    siteSlotCount n Q y ≤ n - 4

namespace IsMinSiteWeightCounterexample

variable {n : ℕ} {Q : Finset ℂ}

theorem seven_le_card (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) : 7 ≤ Q.card := by
  by_contra h
  exact absurd (siteWeight_le_of_card_le_six (by omega) (by omega) hQ.valid)
    (not_le.mpr hQ.exceeds)

theorem proper_bounded (hQ : IsMinSiteWeightCounterexample n Q) {P : Finset ℂ} (hPQ : P ⊂ Q) :
    siteWeight n P ≤ 5 * 2 ^ (n - 3) :=
  hQ.minimal P (strictAngleBound_of_subset hQ.valid hPQ.subset) (Finset.card_lt_card hPQ)

/-- `W(Q) = 5U + m`, `m ≤ U / 2` and `2m ∣ 5U`, with `m = 2 ^ a` a lower bound of all weights. -/
theorem excess (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) :
    ∃ a, minSiteWeight n Q = 2 ^ a ∧ (∀ v ∈ Q, a ≤ siteSlotCount n Q v) ∧ a ≤ n - 4 ∧
      siteWeight n Q = 5 * 2 ^ (n - 3) + 2 ^ a := by
  have hk := hQ.seven_le_card hn
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hm, hmin⟩ := exists_minSiteWeight (n := n) hne
  set a := siteSlotCount n Q x with hxa
  have hT := hQ.proper_bounded (Finset.erase_ssubset hx)
  have hTc : (Q.erase x).card = Q.card - 1 := Finset.card_erase_of_mem hx
  have hsum := siteWeight_le_of_subset (n := n) (by omega) (Finset.erase_subset x Q)
    (by omega : 2 ≤ (Q.erase x).card)
  have hlow : (Q.erase x).card * 2 ^ a ≤ ∑ v ∈ Q.erase x, 2 ^ siteSlotCount n Q v := by
    have h := Finset.card_nsmul_le_sum (Q.erase x) (fun v => 2 ^ siteSlotCount n Q v) (2 ^ a)
      fun v hv => Nat.pow_le_pow_right (by norm_num) (hmin v (Finset.mem_of_mem_erase hv))
    rwa [smul_eq_mul] at h
  have hpos : 0 < 2 ^ (n - 3) := by positivity
  have ha : a ≤ n - 4 := by
    by_contra hlt
    have h1 : 2 ^ (n - 3) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 6 * 2 ^ a ≤ (Q.erase x).card * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨a, hm, hmin, ha, ?_⟩
  have hdec := siteWeight_eq_add_erase (n := n) hx
  rw [← hxa] at hdec
  have hdvdW : 2 ^ a ∣ siteWeight n Q :=
    Finset.dvd_sum fun v hv => pow_dvd_pow 2 (hmin v hv)
  have hdvdU : 2 ^ a ∣ 5 * 2 ^ (n - 3) :=
    Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) 5
  obtain ⟨q1, hq1⟩ := hdvdW
  obtain ⟨q2, hq2⟩ := hdvdU
  have hapos : 0 < 2 ^ a := by positivity
  have hlt : 2 ^ a * q2 < 2 ^ a * q1 := by rw [← hq1, ← hq2]; exact hQ.exceeds
  have hle : 2 ^ a * q1 ≤ 2 ^ a * (q2 + 1) := by
    rw [← hq1, mul_add, mul_one, ← hq2]; omega
  have h1 := Nat.lt_of_mul_lt_mul_left hlt
  have h2 := Nat.le_of_mul_le_mul_left hle hapos
  rw [hq1, hq2, show q1 = q2 + 1 by omega, mul_add, mul_one]

/-- Deleting a minimum-weight site leaves exactly `5U` with zero slot gain everywhere. -/
theorem invisible (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) {x : ℂ} (hx : x ∈ Q)
    (hxm : 2 ^ siteSlotCount n Q x = minSiteWeight n Q) :
    x ∉ Q.erase x ∧ 6 ≤ (Q.erase x).card ∧ siteWeight n (Q.erase x) = 5 * 2 ^ (n - 3) ∧
      ∀ v ∈ Q.erase x, siteSlotCount n (Q.erase x) v = siteSlotCount n Q v := by
  have hk := hQ.seven_le_card hn
  obtain ⟨a, hm, -, -, hW⟩ := hQ.excess hn
  have hT := hQ.proper_bounded (Finset.erase_ssubset hx)
  have hTc : (Q.erase x).card = Q.card - 1 := Finset.card_erase_of_mem hx
  have hsum := siteWeight_le_of_subset (n := n) (by omega) (Finset.erase_subset x Q)
    (by omega : 2 ≤ (Q.erase x).card)
  have hdec := siteWeight_eq_add_erase (n := n) hx
  rw [hxm, hm] at hdec
  have hTW : siteWeight n (Q.erase x) = 5 * 2 ^ (n - 3) := by omega
  refine ⟨Finset.notMem_erase x Q, by omega, hTW, ?_⟩
  have heq : ∑ v ∈ Q.erase x, 2 ^ siteSlotCount n Q v =
      ∑ v ∈ Q.erase x, 2 ^ siteSlotCount n (Q.erase x) v := by
    unfold siteWeight at hTW; omega
  have hterm := (Finset.sum_eq_sum_iff_of_le fun v _ =>
    Nat.pow_le_pow_right (by norm_num) (siteSlotCount_le_erase (n := n) (by omega)
      (by omega : 3 ≤ Q.card) x v)).mp heq
  intro v hv
  exact (Nat.pow_right_injective le_rfl (hterm v hv)).symm

/-- The number of minimum-weight sites is odd. -/
theorem odd_min_count (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) :
    Odd (Q.filter fun x => 2 ^ siteSlotCount n Q x = minSiteWeight n Q).card := by
  obtain ⟨a, hm, hmin, ha, hW⟩ := hQ.excess hn
  set M := Q.filter fun x => 2 ^ siteSlotCount n Q x = minSiteWeight n Q with hM
  have hsplit := Finset.sum_filter_add_sum_filter_not Q
    (fun x => 2 ^ siteSlotCount n Q x = minSiteWeight n Q) (fun v => 2 ^ siteSlotCount n Q v)
  have hMsum : ∑ v ∈ M, 2 ^ siteSlotCount n Q v = M.card * 2 ^ a := by
    rw [Finset.sum_const_nat fun v hv => (Finset.mem_filter.mp hv).2.trans hm]
  have hRdvd : 2 * 2 ^ a ∣ ∑ v ∈ Q.filter (fun x => ¬ 2 ^ siteSlotCount n Q x = minSiteWeight n Q),
      2 ^ siteSlotCount n Q v := by
    refine Finset.dvd_sum fun v hv => ?_
    obtain ⟨hvQ, hvm⟩ := Finset.mem_filter.mp hv
    have hge := hmin v hvQ
    have hne : siteSlotCount n Q v ≠ a := fun h => hvm (by rw [h, hm])
    rw [← pow_succ']
    exact pow_dvd_pow 2 (by omega)
  have hUdvd : 2 * 2 ^ a ∣ 5 * 2 ^ (n - 3) := by
    rw [← pow_succ']
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) 5
  obtain ⟨r, hr⟩ := hRdvd
  obtain ⟨s, hs⟩ := hUdvd
  have hWs : siteWeight n Q = M.card * 2 ^ a + 2 * 2 ^ a * r := by
    rw [← hMsum, ← hr]; exact hsplit.symm
  rw [hW, hs] at hWs
  have hapos : 0 < 2 ^ a := by positivity
  have hcancel : 2 ^ a * (2 * s + 1) = 2 ^ a * (M.card + 2 * r) := by
    rw [mul_add, mul_add]; linarith
  have h := Nat.eq_of_mul_eq_mul_left hapos hcancel
  exact ⟨s - r, by omega⟩

/-- Global deletion gain cap: `∑_{v ≠ z} gain_v ≤ w_z - m`. -/
theorem gain_cap (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) {z : ℂ} (hz : z ∈ Q) :
    ∑ v ∈ Q.erase z, (2 ^ siteSlotCount n (Q.erase z) v - 2 ^ siteSlotCount n Q v) ≤
      2 ^ siteSlotCount n Q z - minSiteWeight n Q := by
  have hk := hQ.seven_le_card hn
  obtain ⟨a, hm, -, -, hW⟩ := hQ.excess hn
  have hT := hQ.proper_bounded (Finset.erase_ssubset hz)
  have hdec := siteWeight_eq_add_erase (n := n) hz
  have hsplit : siteWeight n (Q.erase z) = ∑ v ∈ Q.erase z, 2 ^ siteSlotCount n Q v +
      ∑ v ∈ Q.erase z, (2 ^ siteSlotCount n (Q.erase z) v - 2 ^ siteSlotCount n Q v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => (Nat.add_sub_cancel' ?_).symm
    exact Nat.pow_le_pow_right (by norm_num)
      (siteSlotCount_le_erase (n := n) (by omega) (by omega : 3 ≤ Q.card) z v)
  rw [hm]
  omega

/-- No survivor at least as heavy as the deleted site gains a slot. -/
theorem no_heavy_gain (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) {z : ℂ} (hz : z ∈ Q)
    {v : ℂ} (hv : v ∈ Q.erase z) (hzv : siteSlotCount n Q z ≤ siteSlotCount n Q v) :
    ¬ siteSlotCount n Q v < siteSlotCount n (Q.erase z) v := by
  intro hgain
  have hcap := hQ.gain_cap hn hz
  have hsingle := Finset.single_le_sum (f := fun v =>
      2 ^ siteSlotCount n (Q.erase z) v - 2 ^ siteSlotCount n Q v)
    (fun _ _ => Nat.zero_le _) hv
  have h1 : 2 * 2 ^ siteSlotCount n Q v ≤ 2 ^ siteSlotCount n (Q.erase z) v := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgain
  have h2 : 2 ^ siteSlotCount n Q z ≤ 2 ^ siteSlotCount n Q v :=
    Nat.pow_le_pow_right (by norm_num) hzv
  have h3 := minSiteWeight_le (n := n) hz
  obtain ⟨a, hm, -⟩ := hQ.excess hn
  have h4 : 0 < minSiteWeight n Q := by rw [hm]; positivity
  omega

/-- At `|Q| = 7` there is no sharp site. -/
theorem seven_sharp_free (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q)
    (h7 : Q.card = 7) {v : ℂ} (hv : isSharp n Q v) : False :=
  absurd (siteWeight_card_le_seven_of_sharp (by omega) h7.le hQ.valid hv) (not_le.mpr hQ.exceeds)

/-- At `|Q| = 7`, deleting a minimum-weight site leaves the profile `(U, U, U, U, U/2, U/2)`. -/
theorem seven_profile (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) (h7 : Q.card = 7)
    {x : ℂ} (hx : x ∈ Q) (hxm : 2 ^ siteSlotCount n Q x = minSiteWeight n Q) :
    (Q.erase x).card = 6 ∧
      ((Q.erase x).filter fun v => siteSlotCount n (Q.erase x) v = n - 3).card = 4 ∧
      ((Q.erase x).filter fun v => siteSlotCount n (Q.erase x) v = n - 4).card = 2 := by
  obtain ⟨-, -, hTW, hgain⟩ := hQ.invisible hn hx hxm
  set T := Q.erase x with hTdef
  have hT6 : T.card = 6 := by rw [Finset.card_erase_of_mem hx, h7]
  have hTB : Crossing.StrictAngleBound (π / n) T :=
    strictAngleBound_of_subset hQ.valid (Finset.erase_subset x Q)
  have hle : ∀ v ∈ T, siteSlotCount n T v ≤ n - 3 := by
    intro v hv
    rw [hgain v hv]
    exact siteSlotCount_le_sub_three_of_not_isSharp (by omega) (Finset.mem_of_mem_erase hv)
      fun hs => hQ.seven_sharp_free hn h7 hs
  set H := T.filter fun v => siteSlotCount n T v = n - 3 with hH
  set L := T.filter fun v => ¬ siteSlotCount n T v = n - 3 with hL
  have hHeq : H = T.filter fun v => n - 3 ≤ siteSlotCount n T v :=
    Finset.filter_congr fun v hv => ⟨fun h => h.ge, fun h => le_antisymm (hle v hv) h⟩
  have hH4 : H.card ≤ 4 := by
    rw [hHeq]; exact card_high_le_four_ge6 (by omega) hT6.ge hTB
  have hHL : H.card + L.card = 6 := by
    rw [hH, hL, Finset.card_filter_add_card_filter_not, hT6]
  set V := 2 ^ (n - 4) with hV
  have hU : 2 ^ (n - 3) = 2 * V := by
    rw [hV, ← pow_succ']; congr 1; omega
  have hVpos : 0 < V := by positivity
  have hHsum : ∑ v ∈ H, 2 ^ siteSlotCount n T v = H.card * (2 * V) := by
    rw [Finset.sum_const_nat fun v hv => by rw [(Finset.mem_filter.mp hv).2, hU]]
  have hLle : ∀ v ∈ L, 2 ^ siteSlotCount n T v ≤ V := by
    intro v hv
    obtain ⟨hvT, hvne⟩ := Finset.mem_filter.mp hv
    exact Nat.pow_le_pow_right (by norm_num) (by have := hle v hvT; omega)
  have hLsum : ∑ v ∈ L, 2 ^ siteSlotCount n T v ≤ L.card * V := by
    have h := Finset.sum_le_card_nsmul L (fun v => 2 ^ siteSlotCount n T v) V hLle
    rwa [smul_eq_mul] at h
  have hsplit := Finset.sum_filter_add_sum_filter_not T
    (fun v => siteSlotCount n T v = n - 3) (fun v => 2 ^ siteSlotCount n T v)
  have hWT : siteWeight n T = ∑ v ∈ T, 2 ^ siteSlotCount n T v := rfl
  rw [← hsplit, ← hH, ← hL, hHsum, hTW, hU] at hWT
  have h10 : 10 * V ≤ (6 + H.card) * V := by
    have : (6 + H.card) * V = H.card * (2 * V) + L.card * V := by rw [← hHL]; ring
    rw [this]; linarith
  have hH4' : H.card = 4 := by
    have := Nat.le_of_mul_le_mul_right h10 hVpos
    omega
  have hL2 : L.card = 2 := by omega
  have hLeq : ∑ v ∈ L, 2 ^ siteSlotCount n T v = ∑ v ∈ L, V := by
    rw [Finset.sum_const, smul_eq_mul, hL2]
    rw [hH4'] at hWT
    linarith
  have hterm := (Finset.sum_eq_sum_iff_of_le hLle).mp hLeq
  have hLeq' : (T.filter fun v => siteSlotCount n T v = n - 4) = L := by
    rw [hL]
    refine Finset.filter_congr fun v hv => ⟨fun h => by omega, fun h => ?_⟩
    exact Nat.pow_right_injective le_rfl (hterm v (Finset.mem_filter.mpr ⟨hv, h⟩))
  exact ⟨hT6, hH4', by rw [hLeq', hL2]⟩

/-- With a sharp site `p`, every other site has slot count at most `n - 4`. -/
theorem sharp_rest_low (hn : 7 ≤ n) (hQ : IsMinSiteWeightCounterexample n Q) {p : ℂ}
    (hp : isSharp n Q p) {y : ℂ} (hy : y ∈ Q) (hyp : y ≠ p) : siteSlotCount n Q y ≤ n - 4 := by
  by_contra h
  exact absurd (siteWeight_le_of_sharp_and_high (by omega) hQ.valid hp hy hyp (by omega))
    (not_le.mpr hQ.exceeds)

end IsMinSiteWeightCounterexample

/-- **`INS-MIN` package.** At `n ≥ 7` a minimum counterexample has all five properties. -/
theorem insMinPackage {n : ℕ} (hn : 7 ≤ n) {Q : Finset ℂ}
    (hQ : IsMinSiteWeightCounterexample n Q) : InsMinPackage n Q := by
  obtain ⟨a, hm, -, ha, hW⟩ := hQ.excess hn
  refine
    { min_eq_inf' := fun hne => minSiteWeight_eq hne
      card_ge_seven := hQ.seven_le_card hn
      min_le_half := by rw [hm]; exact Nat.pow_le_pow_right (by norm_num) ha
      two_min_dvd := by
        rw [hm, ← pow_succ']; exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) 5
      exact_excess := by rw [hm]; exact hW
      proper_bounded := fun _ hP => hQ.proper_bounded hP
      invisible := fun _ hx hxm => hQ.invisible hn hx hxm
      odd_min_count := hQ.odd_min_count hn
      gain_cap := fun _ hz => hQ.gain_cap hn hz
      no_heavy_gain := fun _ hz _ hv hzv => hQ.no_heavy_gain hn hz hv hzv
      seven_sharp_free := fun h7 _ _ hs => hQ.seven_sharp_free hn h7 hs
      seven_profile := fun h7 _ hx hxm => hQ.seven_profile hn h7 hx hxm
      sharp_rest_low := fun _ _ hp _ hy hyp => hQ.sharp_rest_low hn hp hy hyp }

/-- A failure of `hW n` at `n ≥ 7` yields a minimum counterexample carrying the full package. -/
theorem exists_insMin_of_not {n : ℕ} (hn : 7 ≤ n)
    (h : ¬ ∀ Q : Finset ℂ, Crossing.StrictAngleBound (π / n) Q →
      siteWeight n Q ≤ 5 * 2 ^ (n - 3)) :
    ∃ Q, IsMinSiteWeightCounterexample n Q ∧ InsMinPackage n Q := by
  obtain ⟨Q, hQ⟩ := exists_isMin_of_not h
  exact ⟨Q, hQ, insMinPackage hn hQ⟩

/-! ### 4. Bridge -/

/-- **Sendov at every `n ≥ 3` from the exclusion of minimum counterexamples at `n ≥ 7`.** -/
theorem sendov_all_n_of_no_min_counterexample
    (hNo : ∀ n : ℕ, 7 ≤ n → ∀ Q : Finset ℂ, ¬ IsMinSiteWeightCounterexample n Q)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_siteWeight_ge7 (fun m hm => siteWeight_le_iff_no_min.mpr (hNo m hm)) hn h1 h2

end Erdos504.SiteWeight
