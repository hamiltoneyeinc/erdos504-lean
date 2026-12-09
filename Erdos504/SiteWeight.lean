import Erdos504.PlanarWindow

/-!
# Site weight (axis A2 bridge)

Fix `n ≥ 3` and `u = π / n`. A direction is any nonzero complex vector; two directions are
*projectively far* when the absolute principal argument of their quotient lies strictly between
`u` and `π - u` (invariant under reversal of either vector).

* `sendov_of_card_bound`: Sendov's determination for `2 ^ (n - 1) < N ≤ 2 ^ n`, conditional on
  `S.card ≤ 5 * 2 ^ (n - 3)` for every valid set;
* `pencilSlots u D F`: `F` is a set of nonzero directions, pairwise far, each far from every
  direction of the pencil `D`;
* `pencilSlotCount n D`: the largest cardinality of such an `F` (at most `n`, antitone in `D`,
  and `n - 2` for a one-line pencil);
* `siteSlotCount n Q v`: the slot count of the pencil `{y - v | y ∈ Q, y ≠ v}`, and `0` when
  `Q` has fewer than two points;
* `siteWeight n Q = ∑ v ∈ Q, 2 ^ siteSlotCount n Q v`, with `card_le_siteWeight`,
  `sendov_of_siteWeight` and the pair value `siteWeight n {p, q} = 4 * 2 ^ (n - 3)`.
-/

open scoped Real

namespace Erdos504

namespace SiteWeight

/-- **Conditional Sendov bridge, cardinal form.** If every valid planar set has at most
`5 * 2 ^ (n - 3)` points, then Sendov's determination holds on `2 ^ (n - 1) < N ≤ 2 ^ n`. -/
theorem sendov_of_card_bound {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hCard : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      S.card ≤ 5 * 2 ^ (n - 3)) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  have hpow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    have h : n - 1 = (n - 3) + 2 := by omega
    rw [h, pow_add]; ring
  split_ifs with hgt
  · have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
    have hinv_le : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hv0 : 0 ≤ (1 - 1 / (n : ℝ)) * π := mul_nonneg (by linarith) Real.pi_pos.le
    have hvπ : (1 - 1 / (n : ℝ)) * π ≤ π := by nlinarith [Real.pi_pos]
    apply minimaxAngle_eq_of_bounds hv0 hvπ
    · intro S hcard
      by_contra h
      have hB : Crossing.StrictAngleBound (π / n) S := by
        intro x hx z hz y hy hxz hyz hxy
        by_contra hge
        have hid : (1 - 1 / (n : ℝ)) * π = π - π / (n : ℝ) := by ring
        exact h ⟨x, hx, z, hz, y, hy, hxz, hyz, hxy, by linarith [not_lt.mp hge]⟩
      have hle := hCard S hB
      omega
    · intro ε hε
      obtain ⟨S, hcard, hS⟩ := Erdos504.szekeres_upper (by omega : 0 < n) hε
      exact ⟨S, by omega, fun x hx z hz y hy hxz hyz _ => hS x hx z hz y hy hxz hyz⟩
  · exact sendov_band_one hn h1 (by omega)

/-- The lines through `0` spanned by `z` and `t` are at projective distance strictly greater
than `u`. -/
def projectiveFar (u : ℝ) (z t : ℂ) : Prop :=
  u < |Complex.arg (z / t)| ∧ |Complex.arg (z / t)| < π - u

/-- `F` is a set of slots for the pencil `D`: nonzero directions, pairwise far, each far from
every direction of `D`. -/
def pencilSlots (u : ℝ) (D F : Finset ℂ) : Prop :=
  (∀ t ∈ F, t ≠ 0) ∧
  (∀ t ∈ F, ∀ s ∈ F, t ≠ s → projectiveFar u t s) ∧
  (∀ t ∈ F, ∀ d ∈ D, projectiveFar u t d)

/-- The largest number of slots of the pencil `D` at scale `u = π / n`. -/
noncomputable def pencilSlotCount (n : ℕ) (D : Finset ℂ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧ F.card = k}

/-- Lift of the line through `t` to `(0, π)`, measured from the line through `d`. -/
noncomputable def phase (d t : ℂ) : ℝ :=
  if 0 ≤ Complex.arg (t / d) then Complex.arg (t / d) else Complex.arg (t / d) + π

lemma phase_spec {u : ℝ} {d t : ℂ} (h : projectiveFar u t d) :
    u < phase d t ∧ phase d t < π - u ∧
      ∃ e : ℤ, Complex.arg (t / d) = phase d t + e * π := by
  obtain ⟨h1, h2⟩ := h
  unfold phase
  split_ifs with h0
  · rw [abs_of_nonneg h0] at h1 h2
    exact ⟨h1, h2, 0, by simp⟩
  · rw [abs_of_neg (not_le.mp h0)] at h1 h2
    exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩

/-- Directions pairwise far and all far from one direction `d` number at most `n - 2`: their
lifts lie in `(u, π - u)`, and no two share one of the `n - 2` half-open bins of width `u`. -/
private lemma card_le_of_far {n : ℕ} (hn : 3 ≤ n) {d : ℂ} {F : Finset ℂ}
    (hpair : ∀ t ∈ F, ∀ s ∈ F, t ≠ s → projectiveFar (π / n) t s)
    (hd : ∀ t ∈ F, projectiveFar (π / n) t d) :
    F.card ≤ n - 2 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = π / (n : ℝ) := ⟨_, rfl⟩
  rw [← hu_def] at hpair hd
  have hu : 0 < u := by rw [hu_def]; positivity
  have hnu : (n : ℝ) * u = π := by rw [hu_def]; field_simp
  have hd0 : ∀ t ∈ F, d ≠ 0 ∧ t ≠ 0 := by
    intro t ht
    have h := (hd t ht).1
    constructor
    · rintro rfl
      rw [div_zero, Complex.arg_zero, abs_zero] at h; linarith
    · rintro rfl
      rw [zero_div, Complex.arg_zero, abs_zero] at h; linarith
  have hmaps : ∀ t ∈ F, ⌊phase d t / u⌋₊ ∈ Finset.Ico 1 (n - 1) := by
    intro t ht
    obtain ⟨hlo, hhi, -⟩ := phase_spec (hd t ht)
    rw [Finset.mem_Ico]
    constructor
    · exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hu]; linarith)
    · have hlt : phase d t / u < ((n - 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hu, Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      exact (Nat.floor_lt (div_nonneg (by linarith) hu.le)).mpr hlt
  have hinj : Set.InjOn (fun t => ⌊phase d t / u⌋₊) (F : Set ℂ) := by
    intro t ht s hs hts
    by_contra hne
    have ht' : t ∈ F := ht
    have hs' : s ∈ F := hs
    obtain ⟨h1t, h2t, et, het⟩ := phase_spec (hd t ht')
    obtain ⟨h1s, h2s, es, hes⟩ := phase_spec (hd s hs')
    have hnnt : 0 ≤ phase d t / u := div_nonneg (by linarith) hu.le
    have hnns : 0 ≤ phase d s / u := div_nonneg (by linarith) hu.le
    have hbin : ((⌊phase d t / u⌋₊ : ℕ) : ℝ) = ((⌊phase d s / u⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hts
    have ht_lo := (le_div_iff₀ hu).mp (Nat.floor_le hnnt)
    have ht_hi := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (phase d t / u))
    have hs_lo := (le_div_iff₀ hu).mp (Nat.floor_le hnns)
    have hs_hi := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (phase d s / u))
    rw [hbin] at ht_lo ht_hi
    have hdiff1 : phase d t - phase d s < u := by linarith
    have hdiff2 : phase d s - phase d t < u := by linarith
    obtain ⟨hd0', ht0⟩ := hd0 t ht'
    obtain ⟨-, hs0⟩ := hd0 s hs'
    have hquot : t / s = (t / d) / (s / d) := by field_simp
    have hang := Complex.arg_div_coe_angle (div_ne_zero ht0 hd0') (div_ne_zero hs0 hd0')
    rw [← hquot, ← Real.Angle.coe_sub] at hang
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Complex.arg (t / s) = phase d t - phase d s + (m : ℝ) * π :=
      ⟨et - es + 2 * k, by push_cast; linear_combination hk + het - hes⟩
    obtain ⟨hf1, hf2⟩ := hpair t ht' s hs' hne
    have hpi := Real.pi_pos
    rcases lt_trichotomy m 0 with hneg | hzero | hpos
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hm1 hpi.le
      have habs := neg_abs_le (Complex.arg (t / s))
      linarith
    · rw [hzero, Int.cast_zero, zero_mul, add_zero] at hm
      have habs : |Complex.arg (t / s)| < u := by
        rw [hm, abs_lt]; constructor <;> linarith
      linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hmul := mul_le_mul_of_nonneg_right hm1 hpi.le
      have habs := le_abs_self (Complex.arg (t / s))
      linarith
  have hcard := Finset.card_le_card_of_injOn (fun t => ⌊phase d t / u⌋₊) hmaps hinj
  rw [Nat.card_Ico] at hcard
  omega

private lemma pencilSlots_card_le {n : ℕ} (hn : 3 ≤ n) {D F : Finset ℂ}
    (h : pencilSlots (π / n) D F) : F.card ≤ n := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨d, hdF⟩
  · simp
  · have hK := card_le_of_far hn (d := d) (F := F.erase d)
      (fun t ht s hs hts =>
        h.2.1 t (Finset.mem_of_mem_erase ht) s (Finset.mem_of_mem_erase hs) hts)
      (fun t ht => h.2.1 t (Finset.mem_of_mem_erase ht) d hdF (Finset.ne_of_mem_erase ht))
    rw [Finset.card_erase_of_mem hdF] at hK
    omega

private lemma slotSet_nonempty (n : ℕ) (D : Finset ℂ) :
    {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧ F.card = k}.Nonempty :=
  ⟨0, ∅, ⟨by simp, by simp, by simp⟩, rfl⟩

private lemma slotSet_bddAbove {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) :
    BddAbove {k : ℕ | ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧ F.card = k} :=
  ⟨n, by rintro k ⟨F, hF, rfl⟩; exact pencilSlots_card_le hn hF⟩

/-- Every slot set is at most as large as the slot count. -/
theorem card_le_pencilSlotCount {n : ℕ} (hn : 3 ≤ n) {D F : Finset ℂ}
    (h : pencilSlots (π / n) D F) : F.card ≤ pencilSlotCount n D :=
  le_csSup (slotSet_bddAbove hn D) ⟨F, h, rfl⟩

/-- A uniform bound on slot sets bounds the slot count. -/
theorem pencilSlotCount_le_of {n m : ℕ} {D : Finset ℂ}
    (h : ∀ F : Finset ℂ, pencilSlots (π / n) D F → F.card ≤ m) : pencilSlotCount n D ≤ m :=
  csSup_le (slotSet_nonempty n D) (by rintro k ⟨F, hF, rfl⟩; exact h F hF)

/-- The slot count is attained. -/
theorem exists_pencilSlots_card_eq {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) :
    ∃ F : Finset ℂ, pencilSlots (π / n) D F ∧ F.card = pencilSlotCount n D := by
  have h := Nat.sSup_mem (slotSet_nonempty n D) (slotSet_bddAbove hn D)
  exact h

/-- The slot count is at most `n`. -/
theorem pencilSlotCount_le {n : ℕ} (hn : 3 ≤ n) (D : Finset ℂ) : pencilSlotCount n D ≤ n :=
  pencilSlotCount_le_of fun _ hF => pencilSlots_card_le hn hF

/-- A nonempty pencil has slot count at most `n - 2`. -/
theorem pencilSlotCount_le_sub_two {n : ℕ} (hn : 3 ≤ n) {D : Finset ℂ} {d : ℂ} (hd : d ∈ D) :
    pencilSlotCount n D ≤ n - 2 :=
  pencilSlotCount_le_of fun _ hF => card_le_of_far hn hF.2.1 fun t ht => hF.2.2 t ht d hd

/-- Adding lines to a pencil can only reduce its slot count. -/
theorem pencilSlotCount_anti {n : ℕ} (hn : 3 ≤ n) {D₁ D₂ : Finset ℂ} (h : D₁ ⊆ D₂) :
    pencilSlotCount n D₂ ≤ pencilSlotCount n D₁ :=
  pencilSlotCount_le_of fun _ hF =>
    card_le_pencilSlotCount hn ⟨hF.1, hF.2.1, fun t ht d hd => hF.2.2 t ht d (h hd)⟩

private lemma arg_exp_of_abs_lt_pi {θ : ℝ} (h : |θ| < π) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [abs_lt.mp h], by linarith [abs_lt.mp h]⟩

private lemma far_exp {u a b : ℝ} {d : ℂ} (hd : d ≠ 0) (hu : 0 < u)
    (h1 : u < |a - b|) (h2 : |a - b| < π - u) :
    projectiveFar u (d * Complex.exp ((a : ℂ) * Complex.I))
      (d * Complex.exp ((b : ℂ) * Complex.I)) := by
  have hq : d * Complex.exp ((a : ℂ) * Complex.I) / (d * Complex.exp ((b : ℂ) * Complex.I))
      = Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) := by
    rw [mul_div_mul_left _ _ hd, ← Complex.exp_sub]
    congr 1
    push_cast; ring
  unfold projectiveFar
  rw [hq, arg_exp_of_abs_lt_pi (by linarith)]
  exact ⟨h1, h2⟩

/-- The direction `d` rotated by `j * s`. -/
private noncomputable def slotDir (d : ℂ) (s : ℝ) (j : ℕ) : ℂ :=
  d * Complex.exp ((((j : ℝ) * s : ℝ) : ℂ) * Complex.I)

/-- **One-line pencil.** A single line has slot count `n - 2`: the `n - 2` directions evenly
spaced at `π / (n - 1) > u` attain the bound. -/
theorem pencilSlotCount_singleton {n : ℕ} (hn : 3 ≤ n) {d : ℂ} (hd : d ≠ 0) :
    pencilSlotCount n {d} = n - 2 := by
  apply le_antisymm (pencilSlotCount_le_sub_two hn (Finset.mem_singleton_self d))
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = π / (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = π / ((n : ℝ) - 1) := ⟨_, rfl⟩
  have hu : 0 < u := by rw [hu_def]; positivity
  have hnu : (n : ℝ) * u = π := by rw [hu_def]; field_simp
  have hns : ((n : ℝ) - 1) * s = π := by rw [hs_def]; field_simp
  have hsu : u < s := by
    by_contra h
    have hmul := mul_le_mul_of_nonneg_left (not_lt.mp h) (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)
    linarith
  have hs : 0 < s := by linarith
  have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hkey : ∀ m : ℝ, 1 ≤ |m| → |m| ≤ (n : ℝ) - 2 → u < |m * s| ∧ |m * s| < π - u := by
    intro m hm1 hm2
    rw [abs_mul, abs_of_pos hs]
    have h1 := mul_le_mul_of_nonneg_right hm1 hs.le
    have h2 := mul_le_mul_of_nonneg_right hm2 hs.le
    constructor <;> linarith
  have hgne : ∀ j : ℕ, slotDir d s j ≠ 0 := fun j =>
    mul_ne_zero hd (Complex.exp_ne_zero _)
  have hg0 : slotDir d s 0 = d := by simp [slotDir]
  have hgfar : ∀ i j : ℕ, i ≤ n - 2 → j ≤ n - 2 → i ≠ j →
      projectiveFar u (slotDir d s i) (slotDir d s j) := by
    intro i j hi hj hij
    have hcast : (i : ℝ) * s - (j : ℝ) * s = ((i : ℝ) - (j : ℝ)) * s := by ring
    have hm1 : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      have h : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
      exact_mod_cast h
    have hi' : (i : ℝ) ≤ (n : ℝ) - 2 := by rw [← hc]; exact_mod_cast hi
    have hj' : (j : ℝ) ≤ (n : ℝ) - 2 := by rw [← hc]; exact_mod_cast hj
    have hm2 : |(i : ℝ) - (j : ℝ)| ≤ (n : ℝ) - 2 := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨h1, h2⟩ := hkey _ hm1 hm2
    unfold slotDir
    exact far_exp hd hu (by rw [hcast]; exact h1) (by rw [hcast]; exact h2)
  have hinj : Set.InjOn (slotDir d s) (Finset.Ico 1 (n - 1) : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    have hi' := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
    have h := (hgfar i j (by omega) (by omega) hne).1
    rw [hij, div_self (hgne j), Complex.arg_one, abs_zero] at h
    linarith
  have hslots : pencilSlots u {d} ((Finset.Ico 1 (n - 1)).image (slotDir d s)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      exact hgne j
    · intro t ht t' ht' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht'
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      exact hgfar i j (by omega) (by omega) (fun h => hne (by rw [h]))
    · intro t ht d' hd'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have hi' := Finset.mem_Ico.mp hi
      have h := hgfar i 0 (by omega) (by omega) (by omega)
      rw [hg0] at h
      rw [Finset.mem_singleton.mp hd']
      exact h
  have hcard : ((Finset.Ico 1 (n - 1)).image (slotDir d s)).card = n - 2 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]; omega
  rw [hu_def] at hslots
  have hle := card_le_pencilSlotCount hn hslots
  omega

/-- The direction pencil at `v`: `{y - v | y ∈ Q, y ≠ v}`. -/
noncomputable def pencil (Q : Finset ℂ) (v : ℂ) : Finset ℂ :=
  (Q.erase v).image fun y => y - v

lemma mem_pencil {Q : Finset ℂ} {v d : ℂ} :
    d ∈ pencil Q v ↔ ∃ y ∈ Q, y ≠ v ∧ y - v = d := by
  simp only [pencil, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    exact ⟨y, hy, hne, rfl⟩
  · rintro ⟨y, hy, hne, rfl⟩
    exact ⟨y, ⟨hne, hy⟩, rfl⟩

/-- Slots of the pencil at `v`, with the pencil written out over the points of `Q`. -/
theorem pencilSlots_pencil_iff {u : ℝ} {Q F : Finset ℂ} {v : ℂ} :
    pencilSlots u (pencil Q v) F ↔
      (∀ t ∈ F, t ≠ 0) ∧
      (∀ t ∈ F, ∀ s ∈ F, t ≠ s → projectiveFar u t s) ∧
      (∀ t ∈ F, ∀ y ∈ Q, y ≠ v → projectiveFar u t (y - v)) := by
  unfold pencilSlots
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h t ht y hy hne
    exact h t ht _ (mem_pencil.mpr ⟨y, hy, hne, rfl⟩)
  · intro h t ht d hd
    obtain ⟨y, hy, hne, rfl⟩ := mem_pencil.mp hd
    exact h t ht y hy hne

/-- Slot count of the site `v` of `Q`; `0` when `Q` has fewer than two points. -/
noncomputable def siteSlotCount (n : ℕ) (Q : Finset ℂ) (v : ℂ) : ℕ :=
  if 2 ≤ Q.card then pencilSlotCount n (pencil Q v) else 0

/-- Site weight `W(Q) = ∑ v ∈ Q, 2 ^ a_v`. -/
noncomputable def siteWeight (n : ℕ) (Q : Finset ℂ) : ℕ :=
  ∑ v ∈ Q, 2 ^ siteSlotCount n Q v

/-- Every site weighs at least `1`. -/
theorem card_le_siteWeight (n : ℕ) (Q : Finset ℂ) : Q.card ≤ siteWeight n Q := by
  unfold siteWeight
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v _ => Nat.one_le_two_pow

/-- **Conditional Sendov bridge, weight form.** If every valid planar set has site weight at
most `5 * 2 ^ (n - 3)`, then Sendov's determination holds on `2 ^ (n - 1) < N ≤ 2 ^ n`. -/
theorem sendov_of_siteWeight {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hW : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      siteWeight n S ≤ 5 * 2 ^ (n - 3)) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_card_bound hn h1 h2 fun S hB => (card_le_siteWeight n S).trans (hW S hB)

private lemma pencil_pair_left {p q : ℂ} (hpq : p ≠ q) : pencil {p, q} p = {q - p} := by
  ext d
  rw [mem_pencil, Finset.mem_singleton]
  constructor
  · rintro ⟨y, hy, hne, rfl⟩
    rcases Finset.mem_insert.mp hy with h | h
    · exact absurd h hne
    · rw [Finset.mem_singleton.mp h]
  · rintro rfl
    exact ⟨q, by simp, hpq.symm, rfl⟩

/-- **Pair control.** Two sites weigh `2 * 2 ^ (n - 2) = 4 * 2 ^ (n - 3)`. -/
theorem siteWeight_pair {n : ℕ} (hn : 3 ≤ n) {p q : ℂ} (hpq : p ≠ q) :
    siteWeight n {p, q} = 4 * 2 ^ (n - 3) := by
  have hcard : 2 ≤ ({p, q} : Finset ℂ).card := (Finset.card_pair hpq).ge
  have hp : siteSlotCount n {p, q} p = n - 2 := by
    unfold siteSlotCount
    rw [if_pos hcard, pencil_pair_left hpq,
      pencilSlotCount_singleton hn (sub_ne_zero.mpr hpq.symm)]
  have hq : siteSlotCount n {p, q} q = n - 2 := by
    unfold siteSlotCount
    rw [if_pos hcard, Finset.pair_comm p q, pencil_pair_left hpq.symm,
      pencilSlotCount_singleton hn (sub_ne_zero.mpr hpq)]
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have h : n - 2 = (n - 3) + 1 := by omega
    rw [h, pow_succ']
  unfold siteWeight
  rw [Finset.sum_pair hpq, hp, hq]
  omega

/-- Every site has slot count at most `n - 2`. -/
theorem siteSlotCount_le_sub_two {n : ℕ} (hn : 3 ≤ n) (Q : Finset ℂ) (v : ℂ) :
    siteSlotCount n Q v ≤ n - 2 := by
  unfold siteSlotCount
  split_ifs with h
  · have hpos : 0 < (Q.erase v).card := by
      have hpred := Finset.pred_card_le_card_erase (s := Q) (a := v)
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact pencilSlotCount_le_sub_two hn (Finset.mem_image_of_mem _ hy)
  · exact Nat.zero_le _

/-- Every site weighs at most `2 ^ (n - 2)`. -/
theorem siteWeight_le_card_mul {n : ℕ} (hn : 3 ≤ n) (Q : Finset ℂ) :
    siteWeight n Q ≤ Q.card * 2 ^ (n - 2) := by
  have h := Finset.sum_le_card_nsmul Q (fun v => 2 ^ siteSlotCount n Q v) (2 ^ (n - 2))
    (fun v _ => Nat.pow_le_pow_right (by norm_num) (siteSlotCount_le_sub_two hn Q v))
  rwa [smul_eq_mul] at h

/-- Deleting sites can only raise a surviving slot count. -/
theorem siteSlotCount_le_of_subset {n : ℕ} (hn : 3 ≤ n) {Q' Q : Finset ℂ} (hsub : Q' ⊆ Q)
    (h2 : 2 ≤ Q'.card) (v : ℂ) : siteSlotCount n Q v ≤ siteSlotCount n Q' v := by
  unfold siteSlotCount
  rw [if_pos (h2.trans (Finset.card_le_card hsub)), if_pos h2]
  apply pencilSlotCount_anti hn
  intro d hd
  obtain ⟨y, hy, hne, rfl⟩ := mem_pencil.mp hd
  exact mem_pencil.mpr ⟨y, hsub hy, hne, rfl⟩

private lemma collapse_aux {n : ℕ} (hn : 3 ≤ n) {Q C E : Finset ℂ} {p : ℂ}
    (hCQ : C ⊆ Q) (hp : p ∈ C) (hdisj : Disjoint E C) (hunion : E ∪ C = Q)
    (hEne : E.Nonempty)
    (hpack : ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ E.image fun e => e - p)
      ≤ 2 ^ pencilSlotCount n (E.image fun e => e - p)) :
    siteWeight n Q + ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ E.image fun e => e - p)
      ≤ siteWeight n (insert p E) + ∑ y ∈ C, 2 ^ siteSlotCount n Q y := by
  have hpE : p ∉ E := fun h => Finset.disjoint_left.mp hdisj h hp
  have hsub : E ⊆ Q := hunion ▸ Finset.subset_union_left
  have hE1 : 0 < E.card := Finset.card_pos.mpr hEne
  have hQ'card : (insert p E).card = E.card + 1 := Finset.card_insert_of_notMem hpE
  have hQ'2 : 2 ≤ (insert p E).card := by omega
  have hQ'sub : insert p E ⊆ Q := Finset.insert_subset (hCQ hp) hsub
  have hWQ : siteWeight n Q =
      ∑ e ∈ E, 2 ^ siteSlotCount n Q e + ∑ y ∈ C, 2 ^ siteSlotCount n Q y := by
    unfold siteWeight
    rw [← Finset.sum_union hdisj, hunion]
  have hWQ' : siteWeight n (insert p E) =
      2 ^ siteSlotCount n (insert p E) p + ∑ e ∈ E, 2 ^ siteSlotCount n (insert p E) e := by
    unfold siteWeight
    rw [Finset.sum_insert hpE]
  have hslot_p : siteSlotCount n (insert p E) p =
      pencilSlotCount n (E.image fun e => e - p) := by
    unfold siteSlotCount pencil
    rw [if_pos hQ'2, Finset.erase_insert hpE]
  have hsumE : ∑ e ∈ E, 2 ^ siteSlotCount n Q e ≤
      ∑ e ∈ E, 2 ^ siteSlotCount n (insert p E) e :=
    Finset.sum_le_sum fun e _ => Nat.pow_le_pow_right (by norm_num)
      (siteSlotCount_le_of_subset hn hQ'sub hQ'2 e)
  rw [hWQ, hWQ', hslot_p]
  omega

/-- **Cluster collapse, additive form of (2), conditional on the packing inequality (1).**
Retain `p ∈ C`, put `E = Q \ C` and `D = {e - p | e ∈ E}`. If the fixed-pencil inequality holds
for `C` against `D`, then
`W(Q) + ∑ y ∈ C, 2 ^ a(D_y ∪ D) ≤ W(E ∪ {p}) + ∑ y ∈ C, 2 ^ a_y`. -/
theorem cluster_collapse_le_of_packing {n : ℕ} (hn : 3 ≤ n) {Q C : Finset ℂ} {p : ℂ}
    (hCQ : C ⊆ Q) (hp : p ∈ C) (hlt : C.card < Q.card)
    (hpack : ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)
      ≤ 2 ^ pencilSlotCount n ((Q \ C).image fun e => e - p)) :
    siteWeight n Q +
        ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)
      ≤ siteWeight n (insert p (Q \ C)) + ∑ y ∈ C, 2 ^ siteSlotCount n Q y := by
  have hEne : (Q \ C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
    omega
  exact collapse_aux hn hCQ hp Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hCQ)
    hEne hpack

/-- **Cluster collapse (2), subtraction form, conditional on the packing inequality (1).** -/
theorem cluster_collapse_sub_le_of_packing {n : ℕ} (hn : 3 ≤ n) {Q C : Finset ℂ} {p : ℂ}
    (hCQ : C ⊆ Q) (hp : p ∈ C) (hlt : C.card < Q.card)
    (hpack : ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)
      ≤ 2 ^ pencilSlotCount n ((Q \ C).image fun e => e - p)) :
    siteWeight n Q ≤ siteWeight n (insert p (Q \ C)) +
      ∑ y ∈ C, (2 ^ siteSlotCount n Q y -
        2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)) := by
  have hadd := cluster_collapse_le_of_packing hn hCQ hp hlt hpack
  have hQ2 : 2 ≤ Q.card := by
    have := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have hle : ∀ y ∈ C,
      2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)
        ≤ 2 ^ siteSlotCount n Q y := by
    intro y _
    unfold siteSlotCount
    rw [if_pos hQ2]
    exact Nat.pow_le_pow_right (by norm_num)
      (pencilSlotCount_anti hn Finset.subset_union_left)
  have hsplit : ∑ y ∈ C, 2 ^ siteSlotCount n Q y =
      ∑ y ∈ C, (2 ^ siteSlotCount n Q y -
        2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)) +
      ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y hy => (Nat.sub_add_cancel (hle y hy)).symm
  omega

/-- **Certified collapse, conditional on the packing inequality (1).** If moreover
`a(D_y ∪ D) = a_y` at every `y ∈ C`, deleting `C \ {p}` does not lower the weight. -/
theorem certified_cluster_nonlosing_of_packing {n : ℕ} (hn : 3 ≤ n) {Q C : Finset ℂ} {p : ℂ}
    (hCQ : C ⊆ Q) (hp : p ∈ C) (hlt : C.card < Q.card)
    (hpack : ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p)
      ≤ 2 ^ pencilSlotCount n ((Q \ C).image fun e => e - p))
    (hcert : ∀ y ∈ C,
      pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p) = siteSlotCount n Q y) :
    siteWeight n Q ≤ siteWeight n (insert p (Q \ C)) := by
  have hadd := cluster_collapse_le_of_packing hn hCQ hp hlt hpack
  have hsum : ∑ y ∈ C, 2 ^ pencilSlotCount n (pencil Q y ∪ (Q \ C).image fun e => e - p) =
      ∑ y ∈ C, 2 ^ siteSlotCount n Q y :=
    Finset.sum_congr rfl fun y hy => by rw [hcert y hy]
  omega

end SiteWeight

end Erdos504
