import Erdos504.PlanarTheoremX

/-!
# Highest-lens bound and adjacent-shift bound

Write `u = π / n` and `U = 2 ^ (n - 3)`.

* `card_le_five_mul_of_highest_lens` (Astra-1h §1): let `a → b` be a supporting edge in direction
  `φ` (every site has `coneL φ (x - a) ≥ 0` and `coneL φ (b - a) = 0`) and let `c` be a highest
  site with `c - a` and `b - c` in the window `J_φ`. Then `|S| ≤ 5U`. The left class
  (`x - a` at or above the upper window edge) consists of sources and the right class
  (`b - x` at or below the lower window edge) of sinks, so each has at most `2U` sites. The
  remaining lens sites receive from `a` above `φ` and send to `b` below `φ`; they avoid an open
  `3u`-arc (`arc_free_of_lens`) and number at most `U`.
* `adjacent_shift_antichain_sum` (Opus-1l): window-free sets at `φ` and `φ + u` satisfy
  `|A| + |B| ≤ |S| + U`.
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing

/-! ### Adjacent-shift bound -/

/-- The open arc `(φ - u, φ + 2u)` is the union of the windows at `φ` and `φ + u`. -/
lemma inWindow_or_of_inArc_one {n : ℕ} {φ : ℝ} {z : ℂ} (h : InArc n 1 φ z) :
    InWindow n φ z ∨ InWindow n (φ + π / n) z := by
  obtain ⟨k, hk1, hk2⟩ := h
  push_cast at hk2
  by_cases ht : Complex.arg z + (k : ℝ) * (2 * π) < φ + π / n
  · exact Or.inl ⟨k, hk1, ht⟩
  · exact Or.inr ⟨k, by linarith, by linarith⟩

open Classical in
/-- **Adjacent-shift intersection.** A set window-free at both `φ` and `φ + u` has at most `U`
points. -/
theorem card_inter_le_of_adjacent {n : ℕ} (hn : 4 ≤ n) {S A B : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (hAS : A ⊆ S) (φ : ℝ)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ InWindow n φ (q - p))
    (hBf : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ¬ InWindow n (φ + π / n) (q - p)) :
    (A ∩ B).card ≤ 2 ^ (n - 3) := by
  have hsub : A ∩ B ⊆ S := fun x hx => hAS (Finset.mem_inter.mp hx).1
  have h := card_le_of_arc_free (j := 1) (by omega) (A ∩ B) (strictAngleBound_mono hB hsub) φ
    (fun p hp q hq hpq harc => by
      rcases inWindow_or_of_inArc_one harc with h | h
      · exact hA p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1 hpq h
      · exact hBf p (Finset.mem_inter.mp hp).2 q (Finset.mem_inter.mp hq).2 hpq h)
  rwa [show n - 2 - 1 = n - 3 by omega] at h

/-- **Adjacent-shift bound (Opus-1l).** Antichains at `φ` and `φ + u` satisfy
`|A| + |B| ≤ |S| + U`. -/
theorem adjacent_shift_antichain_sum {n : ℕ} (hn : 4 ≤ n) {S A B : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (hAS : A ⊆ S) (hBS : B ⊆ S) (φ : ℝ)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ InWindow n φ (q - p))
    (hBf : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ¬ InWindow n (φ + π / n) (q - p)) :
    A.card + B.card ≤ S.card + 2 ^ (n - 3) := by
  classical
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_le_card (Finset.union_subset hAS hBS)
  have h3 := card_inter_le_of_adjacent hn hB hAS φ hA hBf
  omega

/-! ### Cone and lift helpers -/

lemma coneL_neg' (a : ℝ) (z : ℂ) : coneL a (-z) = -coneL a z := by
  simp only [coneL, Complex.neg_re, Complex.neg_im]; ring

lemma coneL_pair (φ u : ℝ) (z : ℂ) :
    coneL (φ - u) z + coneL (φ + u) z = 2 * (Real.cos u * coneL φ z) := by
  simp only [coneL, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring

lemma cos_u_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (π / n) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu2 : π / (n : ℝ) < π / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2⟩

/-- A weakly rising vector below the upper window edge is a window vector. -/
lemma win_of_up {n : ℕ} (hn : 3 ≤ n) {φ : ℝ} {z : ℂ} (h0 : 0 ≤ coneL φ z)
    (h : coneL (φ + π / n) z < 0) : z ≠ 0 ∧ InWindow n φ z := by
  have hm : 0 ≤ Real.cos (π / n) * coneL φ z := mul_nonneg (cos_u_pos hn).le h0
  have hp := coneL_pair φ (π / n) z
  exact (inWindow_iff_cone hn).mpr ⟨by linarith, h⟩

/-- A weakly falling vector above the lower window edge is a window vector. -/
lemma win_of_down {n : ℕ} (hn : 3 ≤ n) {φ : ℝ} {z : ℂ} (h0 : coneL φ z ≤ 0)
    (h : 0 < coneL (φ - π / n) z) : z ≠ 0 ∧ InWindow n φ z := by
  have hm : 0 ≤ Real.cos (π / n) * (-coneL φ z) := mul_nonneg (cos_u_pos hn).le (by linarith)
  have hp := coneL_pair φ (π / n) z
  exact (inWindow_iff_cone hn).mpr ⟨h, by linarith⟩

lemma lift_up {n : ℕ} (hn : 1 ≤ n) {φ : ℝ} {z : ℂ} (hz : z ≠ 0) (hw : InWindow n φ z)
    (h0 : 0 ≤ coneL φ z) : φ ≤ windowLift φ z ∧ windowLift φ z < φ + π / n := by
  obtain ⟨h1, h2⟩ := windowLift_mem hn hw
  have hu : π / (n : ℝ) ≤ π := div_le_self Real.pi_pos.le (by exact_mod_cast hn)
  refine ⟨not_lt.mp fun h => ?_, h2⟩
  have := coneL_neg_of_lift (a := φ) hz (cong2Pi_windowLift φ z) (by linarith) h
  linarith

lemma lift_down {n : ℕ} (hn : 1 ≤ n) {φ : ℝ} {z : ℂ} (hz : z ≠ 0) (hw : InWindow n φ z)
    (h0 : coneL φ z ≤ 0) : φ - π / n < windowLift φ z ∧ windowLift φ z ≤ φ := by
  obtain ⟨h1, h2⟩ := windowLift_mem hn hw
  have hu : π / (n : ℝ) ≤ π := div_le_self Real.pi_pos.le (by exact_mod_cast hn)
  refine ⟨h1, not_lt.mp fun h => ?_⟩
  have := coneL_pos_of_lift (a := φ) hz (cong2Pi_windowLift φ z) h (by linarith)
  linarith

/-- Two consecutive weakly rising window steps make a short turn. -/
lemma no_up_turn {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S) {φ : ℝ}
    {p q r : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hqr : q ≠ r)
    (h1 : InWindow n φ (q - p)) (h2 : InWindow n φ (r - q))
    (u1 : 0 ≤ coneL φ (q - p)) (u2 : 0 ≤ coneL φ (r - q)) : False := by
  obtain ⟨a1, a2⟩ := lift_up (by omega) (sub_ne_zero.mpr hpq.symm) h1 u1
  obtain ⟨b1, b2⟩ := lift_up (by omega) (sub_ne_zero.mpr hqr.symm) h2 u2
  exact not_short_turn hn hB hp hq hr hpq hqr (cong2Pi_windowLift φ _) (cong2Pi_windowLift φ _)
    (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

/-- Two consecutive weakly falling window steps make a short turn. -/
lemma no_down_turn {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} {p q r : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hqr : q ≠ r)
    (h1 : InWindow n φ (q - p)) (h2 : InWindow n φ (r - q))
    (u1 : coneL φ (q - p) ≤ 0) (u2 : coneL φ (r - q) ≤ 0) : False := by
  obtain ⟨a1, a2⟩ := lift_down (by omega) (sub_ne_zero.mpr hpq.symm) h1 u1
  obtain ⟨b1, b2⟩ := lift_down (by omega) (sub_ne_zero.mpr hqr.symm) h2 u2
  exact not_short_turn hn hB hp hq hr hpq hqr (cong2Pi_windowLift φ _) (cong2Pi_windowLift φ _)
    (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

/-! ### Fixed-anchor lens -/

/-- **Fixed-anchor lens (Astra-1h §1).** Sites that each receive a weakly rising window step
from `a` and send a weakly falling window step to `b` avoid an open `3u`-arc. -/
theorem arc_free_of_lens {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (M : Finset ℂ) (hMS : M ⊆ S)
    (hin : ∀ x ∈ M, (x - a ≠ 0 ∧ InWindow n φ (x - a)) ∧ 0 ≤ coneL φ (x - a))
    (hout : ∀ x ∈ M, (b - x ≠ 0 ∧ InWindow n φ (b - x)) ∧ coneL φ (b - x) ≤ 0) :
    ∃ θ : ℝ, ∀ p ∈ M, ∀ q ∈ M, p ≠ q → ¬ InArc n 1 θ (q - p) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · exact ⟨0, by simp⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu4 : 4 * (π / (n : ℝ)) ≤ π := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hI : ∀ x ∈ M, φ ≤ windowLift φ (x - a) ∧ windowLift φ (x - a) < φ + π / n :=
    fun x hx => lift_up hn1 (hin x hx).1.1 (hin x hx).1.2 (hin x hx).2
  have hO : ∀ x ∈ M, φ - π / n < windowLift φ (b - x) ∧ windowLift φ (b - x) ≤ φ :=
    fun x hx => lift_down hn1 (hout x hx).1.1 (hout x hx).1.2 (hout x hx).2
  have hax : ∀ x ∈ M, a ≠ x := fun x hx e => (hin x hx).1.1 (by rw [e, sub_self])
  have hxb : ∀ x ∈ M, x ≠ b := fun x hx e => (hout x hx).1.1 (by rw [e, sub_self])
  have hIO : ∀ x ∈ M, windowLift φ (b - x) + π / n < windowLift φ (x - a) := by
    intro x hx
    obtain ⟨i1, i2⟩ := hI x hx
    obtain ⟨o1, o2⟩ := hO x hx
    by_contra h
    exact not_short_turn hn2 hB ha (hMS hx) hb (hax x hx) (hxb x hx) (cong2Pi_windowLift φ _)
      (cong2Pi_windowLift φ _) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  have hnw : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → ¬ InWindow n φ (q - p) := by
    intro p hp q hq hpq hw
    rcases le_total 0 (coneL φ (q - p)) with h0 | h0
    · exact no_up_turn hn2 hB ha (hMS hp) (hMS hq) (hax p hp) hpq (hin p hp).1.2 hw
        (hin p hp).2 h0
    · exact no_down_turn hn2 hB (hMS hp) (hMS hq) hb hpq (hxb q hq) hw (hout q hq).1.2 h0
        (hout q hq).2
  have hasc : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → 0 ≤ coneL φ (q - p) →
      windowLift φ (p - a) + π / n < windowLift φ (q - p) ∧
      windowLift φ (q - p) < π + windowLift φ (b - p) - π / n ∧
      windowLift φ (p - a) < windowLift φ (q - a) ∧
      windowLift φ (b - q) < windowLift φ (b - p) := by
    intro p hp q hq hpq h0
    have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hD := cong2Pi_windowLift φ (q - p)
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (φ - π) (Complex.arg (q - p))
    change φ - π ≤ windowLift φ (q - p) ∧ windowLift φ (q - p) < φ - π + 2 * π at hmem
    obtain ⟨i1, i2⟩ := hI p hp
    obtain ⟨o1, o2⟩ := hO p hp
    obtain ⟨j1, j2⟩ := hI q hq
    obtain ⟨k1, k2⟩ := hO q hq
    have hD1 : φ + π / n ≤ windowLift φ (q - p) := by
      refine not_lt.mp fun hlt => ?_
      rcases lt_or_ge (windowLift φ (q - p)) φ with h1 | h1
      · rcases eq_or_lt_of_le hmem.1 with h2 | h2
        · apply hnw q hq p hp hpq.symm
          have hneg := cong2Pi_neg_lift hqp hD
          rw [neg_sub, ← h2] at hneg
          obtain ⟨m, hm⟩ := hneg
          exact ⟨m, by linarith, by linarith⟩
        · have := coneL_neg_of_lift (a := φ) hqp hD (by linarith) h1
          linarith
      · apply hnw p hp q hq hpq
        obtain ⟨m, hm⟩ := hD
        exact ⟨m, by linarith, by linarith⟩
    have hD2 : windowLift φ (p - a) + π / n < windowLift φ (q - p) := by
      by_contra h
      exact not_short_turn hn2 hB ha (hMS hp) (hMS hq) (hax p hp) hpq (cong2Pi_windowLift φ _) hD
        (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    have hD3 : windowLift φ (q - p) < π + windowLift φ (b - p) - π / n := by
      by_contra h
      have h1 := cong2Pi_neg_lift hqp hD
      rw [neg_sub] at h1
      have h2 : Cong2Pi (windowLift φ (b - p) + 2 * π) (Complex.arg (b - p)) := by
        obtain ⟨m, hm⟩ := cong2Pi_windowLift φ (b - p)
        exact ⟨m + 1, by push_cast; linarith⟩
      exact not_short_turn hn2 hB (hMS hq) (hMS hp) hb hpq.symm (hxb p hp) h1 h2
        (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    have hmono1 : windowLift φ (p - a) < windowLift φ (q - a) := by
      have hc1 : coneL (windowLift φ (p - a)) (q - a) =
          coneL (windowLift φ (p - a)) (p - a) + coneL (windowLift φ (p - a)) (q - p) := by
        rw [← coneL_add, show p - a + (q - p) = q - a by ring]
      have hc2 : coneL (windowLift φ (p - a)) (p - a) = 0 := by
        rw [coneL_lift (cong2Pi_windowLift φ (p - a)), sub_self, Real.sin_zero, mul_zero]
      have hc3 := coneL_pos_of_lift (a := windowLift φ (p - a)) hqp hD (by linarith)
        (by linarith)
      exact (lift_of_coneL_pos (a := windowLift φ (p - a)) (cong2Pi_windowLift φ (q - a))
        (by rw [hc1, hc2]; linarith) (by linarith) (by linarith)).1
    have hmono2 : windowLift φ (b - q) < windowLift φ (b - p) := by
      have hc1 : coneL (windowLift φ (b - q)) (b - p) =
          coneL (windowLift φ (b - q)) (b - q) + coneL (windowLift φ (b - q)) (q - p) := by
        rw [← coneL_add, show b - q + (q - p) = b - p by ring]
      have hc2 : coneL (windowLift φ (b - q)) (b - q) = 0 := by
        rw [coneL_lift (cong2Pi_windowLift φ (b - q)), sub_self, Real.sin_zero, mul_zero]
      have hc3 := coneL_pos_of_lift (a := windowLift φ (b - q)) hqp hD (by linarith)
        (by linarith)
      exact (lift_of_coneL_pos (a := windowLift φ (b - q)) (cong2Pi_windowLift φ (b - p))
        (by rw [hc1, hc2]; linarith) (by linarith) (by linarith)).1
    exact ⟨hD2, hD3, hmono1, hmono2⟩
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image M (fun x => coneL φ (x - a)) hM
  have hzI : ∀ q ∈ M, windowLift φ (z - a) ≤ windowLift φ (q - a) ∧
      windowLift φ (b - q) ≤ windowLift φ (b - z) := by
    intro q hq
    by_cases hzq : z = q
    · subst hzq; exact ⟨le_rfl, le_rfl⟩
    · have hq' : coneL φ (z - a) ≤ coneL φ (q - a) := hzmin q hq
      have h0 : 0 ≤ coneL φ (q - z) := by
        rw [show q - z = (q - a) - (z - a) by ring, coneL_sub]; linarith
      obtain ⟨-, -, h3, h4⟩ := hasc z hz q hq hzq h0
      exact ⟨h3.le, h4.le⟩
  have hOz := hO z hz
  have hIOz := hIO z hz
  refine ⟨π + windowLift φ (b - z), fun p hp q hq hpq => ?_⟩
  rcases le_total 0 (coneL φ (q - p)) with h0 | h0
  · obtain ⟨h1, h2, -, -⟩ := hasc p hp q hq hpq h0
    have hOp := (hzI p hp).2
    have hIp := hI p hp
    have ht : Cong2Pi (windowLift φ (q - p) + 2 * π) (Complex.arg (q - p)) := by
      obtain ⟨m, hm⟩ := cong2Pi_windowLift φ (q - p)
      exact ⟨m + 1, by push_cast; linarith⟩
    exact not_inArc_of_lift ht (by linarith [hIp.1, hOz.2]) (by linarith)
  · have h0' : 0 ≤ coneL φ (p - q) := by rw [← neg_sub, coneL_neg']; linarith
    obtain ⟨h1, h2, -, -⟩ := hasc q hq p hp hpq.symm h0'
    have ht := cong2Pi_neg_lift (sub_ne_zero.mpr hpq) (cong2Pi_windowLift φ (p - q))
    rw [neg_sub] at ht
    have hIq := (hzI q hq).1
    have hOq := (hzI q hq).2
    exact not_inArc_of_lift ht (by linarith) (by linarith)

/-- **Fixed-anchor lens bound.** Such a lens has at most `U` sites. -/
theorem card_le_of_lens {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (M : Finset ℂ) (hMS : M ⊆ S)
    (hin : ∀ x ∈ M, (x - a ≠ 0 ∧ InWindow n φ (x - a)) ∧ 0 ≤ coneL φ (x - a))
    (hout : ∀ x ∈ M, (b - x ≠ 0 ∧ InWindow n φ (b - x)) ∧ coneL φ (b - x) ≤ 0) :
    M.card ≤ 2 ^ (n - 3) := by
  obtain ⟨θ, hθ⟩ := arc_free_of_lens hn hB ha hb M hMS hin hout
  have hc := card_le_of_arc_free (j := 1) (by omega) M (strictAngleBound_mono hB hMS) θ hθ
  rwa [show n - 2 - 1 = n - 3 by omega] at hc

/-! ### Highest-lens theorem -/

/-- Highest-lens data: `a → b` is a supporting edge in direction `φ`, `c` is a highest site, and
`c - a`, `b - c` lie in the window `J_φ` (the coordinate condition `w cot u < C < L - w cot u`). -/
def HighestLens (n : ℕ) (S : Finset ℂ) (φ : ℝ) (a b c : ℂ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ c ∧ c ≠ b ∧ (∀ x ∈ S, 0 ≤ coneL φ (x - a)) ∧
    coneL φ (b - a) = 0 ∧ (∀ x ∈ S, coneL φ (x - c) ≤ 0) ∧
    InWindow n φ (c - a) ∧ InWindow n φ (b - c)

/-- Left class: `x - a` at or above the upper window edge. -/
noncomputable def HLeft (n : ℕ) (S : Finset ℂ) (φ : ℝ) (a : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun x => 0 ≤ coneL (φ + π / n) (x - a)) (Classical.decPred _) S

/-- Right class: `b - x` at or below the lower window edge. -/
noncomputable def HRight (n : ℕ) (S : Finset ℂ) (φ : ℝ) (b : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun x => coneL (φ - π / n) (b - x) ≤ 0) (Classical.decPred _) S

/-- Lens: the remaining sites. -/
noncomputable def HLens (n : ℕ) (S : Finset ℂ) (φ : ℝ) (a b : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun x => coneL (φ + π / n) (x - a) < 0 ∧ 0 < coneL (φ - π / n) (b - x))
    (Classical.decPred _) S

lemma mem_HLeft {n : ℕ} {S : Finset ℂ} {φ : ℝ} {a x : ℂ} :
    x ∈ HLeft n S φ a ↔ x ∈ S ∧ 0 ≤ coneL (φ + π / n) (x - a) := by
  simp only [HLeft, Finset.mem_filter]

lemma mem_HRight {n : ℕ} {S : Finset ℂ} {φ : ℝ} {b x : ℂ} :
    x ∈ HRight n S φ b ↔ x ∈ S ∧ coneL (φ - π / n) (b - x) ≤ 0 := by
  simp only [HRight, Finset.mem_filter]

lemma mem_HLens {n : ℕ} {S : Finset ℂ} {φ : ℝ} {a b x : ℂ} :
    x ∈ HLens n S φ a b ↔
      x ∈ S ∧ coneL (φ + π / n) (x - a) < 0 ∧ 0 < coneL (φ - π / n) (b - x) := by
  simp only [HLens, Finset.mem_filter]

/-- Left sites are sources: each sends a rising window step to `c` and a falling one to `b`. -/
theorem card_HLeft_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} {a b c : ℂ} (h : HighestLens n S φ a b c) :
    (HLeft n S φ a).card ≤ 2 * 2 ^ (n - 3) := by
  obtain ⟨_, hb, hc, hac, hcb, hlow, hab, htop, hca, hbc⟩ := h
  have hca' := (inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hac.symm, hca⟩
  have key : ∀ x ∈ HLeft n S φ a,
      (c - x ≠ 0 ∧ InWindow n φ (c - x)) ∧ 0 ≤ coneL φ (c - x) ∧
      (b - x ≠ 0 ∧ InWindow n φ (b - x)) ∧ coneL φ (b - x) ≤ 0 := by
    intro x hx
    obtain ⟨hxS, hxL⟩ := mem_HLeft.mp hx
    have u1 : 0 ≤ coneL φ (c - x) := by
      rw [← neg_sub, coneL_neg']; linarith [htop x hxS]
    have w1 := win_of_up hn u1 (by
      rw [show c - x = (c - a) - (x - a) by ring, coneL_sub]; linarith [hca'.2])
    have w2 := inWindow_add hn (sub_ne_zero.mpr hcb.symm) w1.1 hbc w1.2
    rw [show b - c + (c - x) = b - x by ring] at w2
    refine ⟨w1, u1, w2, ?_⟩
    rw [show b - x = (b - a) - (x - a) by ring, coneL_sub]; linarith [hlow x hxS]
  have hsub : HLeft n S φ a ⊆ S := fun x hx => (mem_HLeft.mp hx).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) φ ?_
  intro p hp q hq hpq hw
  obtain ⟨w1, u1, w2, d2⟩ := key q hq
  rcases le_total 0 (coneL φ (q - p)) with h0 | h0
  · exact no_up_turn (by omega) hB (hsub hp) (hsub hq) hc hpq
      (fun e => w1.1 (by rw [e, sub_self])) hw w1.2 h0 u1
  · exact no_down_turn (by omega) hB (hsub hp) (hsub hq) hb hpq
      (fun e => w2.1 (by rw [e, sub_self])) hw w2.2 h0 d2

/-- Right sites are sinks: each receives a rising window step from `a` and a falling one from
`c`. -/
theorem card_HRight_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} {a b c : ℂ} (h : HighestLens n S φ a b c) :
    (HRight n S φ b).card ≤ 2 * 2 ^ (n - 3) := by
  obtain ⟨ha, _, hc, hac, hcb, hlow, _, htop, hca, hbc⟩ := h
  have hbc' := (inWindow_iff_cone hn).mp ⟨sub_ne_zero.mpr hcb.symm, hbc⟩
  have key : ∀ x ∈ HRight n S φ b,
      (x - c ≠ 0 ∧ InWindow n φ (x - c)) ∧ coneL φ (x - c) ≤ 0 ∧
      (x - a ≠ 0 ∧ InWindow n φ (x - a)) ∧ 0 ≤ coneL φ (x - a) := by
    intro x hx
    obtain ⟨hxS, hxR⟩ := mem_HRight.mp hx
    have w1 := win_of_down hn (htop x hxS) (by
      rw [show x - c = (b - c) - (b - x) by ring, coneL_sub]; linarith [hbc'.1])
    have w2 := inWindow_add hn w1.1 (sub_ne_zero.mpr hac.symm) w1.2 hca
    rw [show x - c + (c - a) = x - a by ring] at w2
    exact ⟨w1, htop x hxS, w2, hlow x hxS⟩
  have hsub : HRight n S φ b ⊆ S := fun x hx => (mem_HRight.mp hx).1
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB hsub) φ ?_
  intro p hp q hq hpq hw
  obtain ⟨w1, d1, w2, u2⟩ := key p hp
  rcases le_total 0 (coneL φ (q - p)) with h0 | h0
  · exact no_up_turn (by omega) hB ha (hsub hp) (hsub hq)
      (fun e => w2.1 (by rw [e, sub_self])) hpq w2.2 hw u2 h0
  · exact no_down_turn (by omega) hB hc (hsub hp) (hsub hq)
      (fun e => w1.1 (by rw [e, sub_self])) hpq w1.2 hw d1 h0

/-- **Highest-lens theorem (Astra-1h §1).** A supporting edge `a → b` whose highest site `c` has
`c - a` and `b - c` in the edge window forces `|S| ≤ 5U`. -/
theorem card_le_five_mul_of_highest_lens {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {φ : ℝ} {a b c : ℂ} (h : HighestLens n S φ a b c) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  classical
  have hL := card_HLeft_le (by omega) hB h
  have hR := card_HRight_le (by omega) hB h
  obtain ⟨ha, hb, _, _, _, hlow, hab, _, _, _⟩ := h
  have hM := card_le_of_lens hn hB ha hb (HLens n S φ a b) (fun x hx => (mem_HLens.mp hx).1)
    (fun x hx => by
      obtain ⟨hxS, h1, _⟩ := mem_HLens.mp hx
      exact ⟨win_of_up (by omega) (hlow x hxS) h1, hlow x hxS⟩)
    (fun x hx => by
      obtain ⟨hxS, _, h2⟩ := mem_HLens.mp hx
      have d : coneL φ (b - x) ≤ 0 := by
        rw [show b - x = (b - a) - (x - a) by ring, coneL_sub]; linarith [hlow x hxS]
      exact ⟨win_of_down (by omega) d h2, d⟩)
  have hcover : S ⊆ (HLeft n S φ a ∪ HRight n S φ b) ∪ HLens n S φ a b := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_union, mem_HLeft, mem_HRight, mem_HLens]
    by_cases h1 : 0 ≤ coneL (φ + π / n) (x - a)
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    by_cases h2 : coneL (φ - π / n) (b - x) ≤ 0
    · exact Or.inl (Or.inr ⟨hx, h2⟩)
    exact Or.inr ⟨hx, not_le.mp h1, not_le.mp h2⟩
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (HLeft n S φ a ∪ HRight n S φ b) (HLens n S φ a b)
  have h3 := Finset.card_union_le (HLeft n S φ a) (HRight n S φ b)
  omega

/-- **Highest-lens bound at levels `n ≥ 7`.** If every overweight valid set has a highest lens,
then no valid set is overweight. -/
theorem card_le_five_mul_of_highest_lens_ge7
    (hHL : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ (φ : ℝ) (a b c : ℂ), HighestLens n S φ a b c)
    {n : ℕ} (hn : 7 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  by_contra hc
  obtain ⟨φ, a, b, c, h⟩ := hHL n hn S hB (by omega)
  exact hc (card_le_five_mul_of_highest_lens (by omega) hB h)

/-- **All-`n` Sendov from the highest-lens test at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_highest_lens_ge7
    (hHL : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ (φ : ℝ) (a b c : ℂ), HighestLens n S φ a b c)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_butterfly_ge7 (fun m hm S hB hc => by
    have := card_le_five_mul_of_highest_lens_ge7 hHL hm hB
    exfalso; omega) hn h1 h2

end PlanarWindow

end Erdos504
