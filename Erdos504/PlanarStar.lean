import Erdos504.PlanarCore

/-!
# Planar butterflies, Lemma T′ and `STAR`, width-`3u` chains, and all-`n` Sendov wrappers

Write `u = π / n`, `U = 2 ^ (n - 3)` and let `J_φ = (φ - u, φ + u)` be the open window.

* `inWindow_iff_cone`, `inWindow_add`: for `n ≥ 3` the window is an open convex cone cut out by
  two linear forms, so it is closed under addition of nonzero bearings.
* `HasButterfly`: `k` points `p` with `O - p` in `J_φ` and `k` points `q` with `q - O` in `J_φ`.
  `exists_lh1_of_butterfly`, `card_le_five_mul_of_butterfly`, `sendov_of_butterfly` (Astra-1b):
  the two wings form a window `k`-core, so `PlanarCore.exists_lh1_of_window_core` applies.
* Far cubes (Opus-2b §4b): the `n - 2` closed far sectors `[θ + u + k u, θ + u + (k + 1) u]`
  cover `[θ + u, θ + π - u]`; `farCube S n θ v ⊆ Fin (n - 2) → Bool` fixes `true` where `v` has an
  out-step and `false` where it has an in-step. `farCube_nonempty`; `inWindow_of_mem_farCube`
  (cubes meet only along window events); within each of `T+`, `T-`, `R_L`, `R_R` cubes are
  disjoint and a `Z` cube meets no other (`ownerCount_le_four`, `ownerCount_eq_one_of_mem_Z`).
* `lemma_T_prime`: `N + k1 + 2 k0 ≤ 4 U + |R*|`; `card_add_card_Z_le_Rstar`: `N + |Z| ≤ 4 U + |R*|`.
* `STARAt`, `STARZAt`: `card_le_five_mul_of_STARAt`, `sendov_of_STAR`.
* `Lt3`, `H3At` (Opus-1b): width-`3u` cone chains; `card_le_mul_of_chain_le` (Mirsky),
  `card_le_five_mul_of_H3U`, `sendov_of_H3U`.
* `sendov_all_n_of_ge7`: Sendov's determination at every level `n ≥ 7` extends to every `n ≥ 3`
  through the banked `sendov_n3` to `sendov_n6`; `sendov_all_n_of_LH1_ge7`,
  `sendov_all_n_of_window_core_ge7`, `sendov_all_n_of_butterfly_ge7`, `sendov_all_n_of_RL_ge7`,
  `sendov_all_n_of_STAR_ge7`, `sendov_all_n_of_H3U_ge7` take only the level-`n ≥ 7` input.
-/

open scoped Real EuclideanGeometry

namespace Erdos504

namespace PlanarWindow

open Crossing

/-- The linear form `im (z * exp (-a * I)) = z.im * cos a - z.re * sin a`. -/
noncomputable def coneL (a : ℝ) (z : ℂ) : ℝ := z.im * Real.cos a - z.re * Real.sin a

lemma coneL_add (a : ℝ) (z w : ℂ) : coneL a (z + w) = coneL a z + coneL a w := by
  simp only [coneL, Complex.add_im, Complex.add_re]; ring

lemma coneL_eq (a : ℝ) (z : ℂ) : coneL a z = ‖z‖ * Real.sin (Complex.arg z - a) := by
  rw [Real.sin_sub]
  unfold coneL
  rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  ring

/-- For `n ≥ 3` a nonzero bearing lies in the open window `J_φ` exactly when it lies in the open
cone cut out by two linear forms. -/
theorem inWindow_iff_cone {n : ℕ} (hn : 3 ≤ n) {φ : ℝ} {z : ℂ} :
    (z ≠ 0 ∧ InWindow n φ z) ↔
      (0 < coneL (φ - π / n) z ∧ coneL (φ + π / n) z < 0) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hu2 : 2 * (π / (n : ℝ)) < π := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hper : ∀ (a : ℝ) (m : ℤ), coneL a z =
      ‖z‖ * Real.sin (Complex.arg z + (m : ℝ) * (2 * π) - a) := by
    intro a m
    rw [coneL_eq, show Complex.arg z + (m : ℝ) * (2 * π) - a =
      (Complex.arg z - a) + (m : ℝ) * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
  constructor
  · rintro ⟨hz, k, hk1, hk2⟩
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [hper _ k, hper _ k]
    constructor
    · exact mul_pos hnz (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · exact mul_neg_of_pos_of_neg hnz (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith))
  · rintro ⟨h1, h2⟩
    have hz : z ≠ 0 := by
      rintro rfl
      simp [coneL] at h1
    set t := toIcoMod Real.two_pi_pos (φ - π) (Complex.arg z) with ht
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (φ - π) (Complex.arg z)
    rw [← ht] at hmem
    obtain ⟨m, hm⟩ := cong2Pi_toIcoMod (φ - π) (Complex.arg z)
    rw [← ht] at hm
    have htm : t = Complex.arg z + (m : ℝ) * (2 * π) := by linarith
    rw [hper _ m, ← htm] at h1 h2
    have hs1 : 0 < Real.sin (t - (φ - π / n)) := pos_of_mul_pos_right h1 (norm_nonneg z)
    have hs2 : Real.sin (t - (φ + π / n)) < 0 := by
      by_contra hge
      exact absurd h2 (not_lt.mpr (mul_nonneg (norm_nonneg z) (not_lt.mp hge)))
    refine ⟨hz, m, ?_, ?_⟩
    · rw [← htm]
      by_contra hle
      exact absurd hs1 (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [hmem.1])))
    · rw [← htm]
      by_contra hle
      exact absurd hs2 (not_lt.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [hmem.2])))

/-- **Open-window convexity.** For `n ≥ 3` the open window `J_φ` is closed under addition of
nonzero bearings. -/
theorem inWindow_add {n : ℕ} (hn : 3 ≤ n) {φ : ℝ} {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzW : InWindow n φ z) (hwW : InWindow n φ w) : z + w ≠ 0 ∧ InWindow n φ (z + w) := by
  obtain ⟨hz1, hz2⟩ := (inWindow_iff_cone hn).mp ⟨hz, hzW⟩
  obtain ⟨hw1, hw2⟩ := (inWindow_iff_cone hn).mp ⟨hw, hwW⟩
  exact (inWindow_iff_cone hn).mpr ⟨by rw [coneL_add]; linarith, by rw [coneL_add]; linarith⟩

/-- A `k`-butterfly at `O` in direction `φ`: `k` points `p ∈ S` with `O - p` in `J_φ` and `k`
points `q ∈ S` with `q - O` in `J_φ`. -/
def HasButterfly (n k : ℕ) (S : Finset ℂ) (φ : ℝ) (O : ℂ) : Prop :=
  ∃ A B : Finset ℂ, A ⊆ S ∧ B ⊆ S ∧ k ≤ A.card ∧ k ≤ B.card ∧
    (∀ p ∈ A, p ≠ O ∧ InWindow n φ (O - p)) ∧ (∀ q ∈ B, q ≠ O ∧ InWindow n φ (q - O))

/-- **Butterfly gives `LH1`** (Astra-1b). Every wing pair `p ∈ A`, `q ∈ B` has `q - p` in `J_φ`,
so the two wings form a window `k`-core. -/
theorem exists_lh1_of_butterfly {n k : ℕ} (hn : 4 ≤ n) (hk : 0 < k)
    (S : Finset ℂ) (hSB : StrictAngleBound (π / n) S) {φ : ℝ} {O : ℂ}
    (hBF : HasButterfly n k S φ O) (hN : S.card ≤ 3 * 2 ^ (n - 3) + k) :
    ∃ θ : ℝ, LH1At n S θ := by
  obtain ⟨A, B, hA, hBS, hkA, hkB, hAO, hBO⟩ := hBF
  have hpair : ∀ p ∈ A, ∀ q ∈ B, q ≠ p ∧ InWindow n φ (q - p) := by
    intro p hp q hq
    obtain ⟨hpO, hpW⟩ := hAO p hp
    obtain ⟨hqO, hqW⟩ := hBO q hq
    have h := inWindow_add (by omega) (sub_ne_zero.mpr hqO) (sub_ne_zero.mpr hpO.symm) hqW hpW
    rw [show q - O + (O - p) = q - p by ring] at h
    exact ⟨sub_ne_zero.mp h.1, h.2⟩
  exact exists_lh1_of_window_core hn hk S hSB φ A B hA hBS (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) (fun p hp => ⟨B, subset_rfl, hkB, fun q hq => hpair p hp q hq⟩)
    (fun q hq => ⟨A, subset_rfl, hkA, fun p hp => ⟨(hpair p hp q hq).1.symm, (hpair p hp q hq).2⟩⟩)
    hN

/-- A `k`-butterfly with `S.card ≤ 3 * 2 ^ (n - 3) + k` bounds a valid set by `5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_butterfly {n k : ℕ} (hn : 4 ≤ n) (hk : 0 < k)
    (S : Finset ℂ) (hSB : StrictAngleBound (π / n) S) {φ : ℝ} {O : ℂ}
    (hBF : HasButterfly n k S φ O) (hN : S.card ≤ 3 * 2 ^ (n - 3) + k) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  obtain ⟨θ, hθ⟩ := exists_lh1_of_butterfly hn hk S hSB hBF hN
  exact card_le_five_mul_of_LH1At (by omega) hSB hθ

/-- **Conditional Sendov bridge from butterflies.** -/
theorem sendov_of_butterfly {n N : ℕ} (hn : 4 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hBF : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card →
      ∃ (k : ℕ) (φ : ℝ) (O : ℂ), 0 < k ∧ HasButterfly n k S φ O ∧ S.card ≤ 3 * 2 ^ (n - 3) + k) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_LH1 (by omega) h1 h2 fun S hSB hc => by
    obtain ⟨k, φ, O, hk, hb, hN⟩ := hBF S hSB hc
    exact exists_lh1_of_butterfly hn hk S hSB hb hN

/-- Bearing of `z` lifted into `[θ, θ + 2π)`. -/
noncomputable def farDir (θ : ℝ) (z : ℂ) : ℝ :=
  toIcoMod Real.two_pi_pos θ (Complex.arg z)

lemma cong2Pi_farDir (θ : ℝ) (z : ℂ) : Cong2Pi (farDir θ z) (Complex.arg z) :=
  cong2Pi_toIcoMod _ _

/-- `p → q` is a far step in the closed sector `k`: its lifted bearing lies in
`[θ + u + k u, θ + u + (k + 1) u]`, `u = π / n`. -/
def FarFwd (n : ℕ) (θ : ℝ) (k : Fin (n - 2)) (p q : ℂ) : Prop :=
  p ≠ q ∧ θ + π / n + (k.val : ℝ) * (π / n) ≤ farDir θ (q - p) ∧
    farDir θ (q - p) ≤ θ + π / n + ((k.val : ℝ) + 1) * (π / n)

/-- The far cube of `v`: cells `x` with `x k = true` when `v` has an out-step in far sector `k`
and `x k = false` when `v` has an in-step there. -/
noncomputable def farCube (S : Finset ℂ) (n : ℕ) (θ : ℝ) (v : ℂ) : Finset (Fin (n - 2) → Bool) :=
  @Finset.filter _ (fun x => ∀ k, ((∃ w ∈ S, FarFwd n θ k v w) → x k = true) ∧
    ((∃ w ∈ S, FarFwd n θ k w v) → x k = false)) (Classical.decPred _) Finset.univ

lemma mem_farCube {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} {x : Fin (n - 2) → Bool} :
    x ∈ farCube S n θ v ↔ ∀ k, ((∃ w ∈ S, FarFwd n θ k v w) → x k = true) ∧
      ((∃ w ∈ S, FarFwd n θ k w v) → x k = false) := by
  simp only [farCube, Finset.mem_filter, Finset.mem_univ, true_and]

/-- No two-step path inside one closed far sector. -/
lemma farFwd_no_path {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {θ : ℝ} {k : Fin (n - 2)} {p q r : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (h1 : FarFwd n θ k p q) (h2 : FarFwd n θ k q r) : False := by
  obtain ⟨hpq, a1, a2⟩ := h1
  obtain ⟨hqr, b1, b2⟩ := h2
  exact not_short_turn hn hB hp hq hr hpq hqr (cong2Pi_farDir θ _) (cong2Pi_farDir θ _)
    (by rw [abs_le]; constructor <;> linarith)

/-- Every far cube of a point of a valid set is nonempty. -/
theorem farCube_nonempty {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) {v : ℂ} (hv : v ∈ S) : (farCube S n θ v).Nonempty := by
  classical
  refine ⟨fun k => decide (∃ w ∈ S, FarFwd n θ k v w), mem_farCube.mpr fun k =>
    ⟨fun h => decide_eq_true h, fun ⟨w, hw, hwv⟩ => decide_eq_false ?_⟩⟩
  rintro ⟨w', hw', hvw'⟩
  exact farFwd_no_path hn hB hw hv hw' hwv hvw'

/-- A direction in `[θ + u, θ + π - u]` lies in one of the `n - 2` closed far sectors. -/
lemma exists_sector {n : ℕ} (hn : 3 ≤ n) {θ d : ℝ} (hlo : θ + π / n ≤ d)
    (hhi : d ≤ θ + π - π / n) : ∃ k : Fin (n - 2), θ + π / n + (k.val : ℝ) * (π / n) ≤ d ∧
      d ≤ θ + π / n + ((k.val : ℝ) + 1) * (π / n) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  have hnu : (n : ℝ) * (π / n) = π := by field_simp
  set u := π / (n : ℝ) with hu_def
  have hnn : 0 ≤ (d - θ - u) / u := div_nonneg (by linarith) hu.le
  by_cases hlt : (d - θ - u) / u < ((n - 2 : ℕ) : ℝ)
  · refine ⟨⟨Nat.floor ((d - θ - u) / u), (Nat.floor_lt hnn).mpr hlt⟩, ?_, ?_⟩
    · have h := (le_div_iff₀ hu).mp (Nat.floor_le hnn)
      change θ + u + ((Nat.floor ((d - θ - u) / u) : ℕ) : ℝ) * u ≤ d
      linarith
    · have h := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((d - θ - u) / u))
      change d ≤ θ + u + (((Nat.floor ((d - θ - u) / u) : ℕ) : ℝ) + 1) * u
      linarith
  · have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hge := (le_div_iff₀ hu).mp (not_lt.mp hlt)
    rw [hcast2] at hge
    refine ⟨⟨n - 3, by omega⟩, ?_, ?_⟩
    · change θ + u + ((n - 3 : ℕ) : ℝ) * u ≤ d
      rw [hcast3]; nlinarith
    · change d ≤ θ + u + (((n - 3 : ℕ) : ℝ) + 1) * u
      rw [hcast3]; nlinarith

/-- A bearing outside the window lifts into `[θ + u, θ + 2π - u]`. -/
lemma farDir_out {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} {z : ℂ} (h : ¬ InWindow n θ z) :
    θ + π / n ≤ farDir θ z ∧ farDir θ z ≤ θ + 2 * π - π / n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < π / (n : ℝ) := by positivity
  obtain ⟨m, hm⟩ := cong2Pi_toIcoMod θ (Complex.arg z)
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos θ (Complex.arg z)
  unfold farDir
  constructor
  · by_contra hlt
    exact h ⟨m, by linarith [hmem.1], by linarith [not_le.mp hlt]⟩
  · by_contra hgt
    exact h ⟨m - 1, by push_cast; linarith [not_le.mp hgt], by push_cast; linarith [hmem.2]⟩

lemma cong2Pi_arg_neg {z : ℂ} (hz : z ≠ 0) :
    Cong2Pi (Complex.arg (-z)) (Complex.arg z + π) := by
  rw [cong2Pi_iff_exp_eq]
  have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
  apply mul_left_cancel₀ hn
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have h1 := Complex.norm_mul_exp_arg_mul_I (-z)
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [norm_neg] at h1
  rw [h1]
  linear_combination h2

/-- **Sector cover.** A pair that is not a window event in either direction is a far step in
some closed far sector. -/
theorem farFwd_cover {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} {p q : ℂ} (hpq : p ≠ q)
    (h1 : ¬ InWindow n θ (q - p)) (h2 : ¬ InWindow n θ (p - q)) :
    ∃ k : Fin (n - 2), FarFwd n θ k p q ∨ FarFwd n θ k q p := by
  obtain ⟨a1, a2⟩ := farDir_out (by omega) h1
  obtain ⟨b1, b2⟩ := farDir_out (by omega) h2
  by_cases hd : farDir θ (q - p) ≤ θ + π - π / n
  · obtain ⟨k, hk1, hk2⟩ := exists_sector hn a1 hd
    exact ⟨k, Or.inl ⟨hpq, hk1, hk2⟩⟩
  by_cases hd' : farDir θ (p - q) ≤ θ + π - π / n
  · obtain ⟨k, hk1, hk2⟩ := exists_sector hn b1 hd'
    exact ⟨k, Or.inr ⟨hpq.symm, hk1, hk2⟩⟩
  exfalso
  have hc : Cong2Pi (farDir θ (p - q)) (farDir θ (q - p) + π) := by
    rw [show p - q = -(q - p) by ring]
    exact cong2Pi_trans (cong2Pi_farDir θ _)
      (cong2Pi_trans (cong2Pi_arg_neg (sub_ne_zero.mpr hpq.symm))
        (cong2Pi_add (cong2Pi_symm (cong2Pi_farDir θ _)) (cong2Pi_refl π)))
  have := eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- **Cubes meet only along events.** -/
theorem inWindow_of_mem_farCube {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {θ : ℝ} {p q : ℂ}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) {x : Fin (n - 2) → Bool}
    (hxp : x ∈ farCube S n θ p) (hxq : x ∈ farCube S n θ q) :
    InWindow n θ (q - p) ∨ InWindow n θ (p - q) := by
  by_contra h
  obtain ⟨k, hk | hk⟩ := farFwd_cover hn hpq (not_or.mp h).1 (not_or.mp h).2
  · have h1 := ((mem_farCube.mp hxp) k).1 ⟨q, hq, hk⟩
    have h2 := ((mem_farCube.mp hxq) k).2 ⟨p, hp, hk⟩
    rw [h1] at h2; exact Bool.noConfusion h2
  · have h1 := ((mem_farCube.mp hxq) k).1 ⟨p, hp, hk⟩
    have h2 := ((mem_farCube.mp hxp) k).2 ⟨q, hq, hk⟩
    rw [h1] at h2; exact Bool.noConfusion h2

/-- Owners of a cell `x`: the points of `S` whose far cube contains `x`. -/
noncomputable def owners (S : Finset ℂ) (n : ℕ) (θ : ℝ) (x : Fin (n - 2) → Bool) : Finset ℂ :=
  S.filter fun v => x ∈ farCube S n θ v

/-- The number of owners of a cell. -/
noncomputable def ownerCount (S : Finset ℂ) (n : ℕ) (θ : ℝ) (x : Fin (n - 2) → Bool) : ℕ :=
  (owners S n θ x).card

lemma mem_owners {S : Finset ℂ} {n : ℕ} {θ : ℝ} {x : Fin (n - 2) → Bool} {v : ℂ} :
    v ∈ owners S n θ x ↔ v ∈ S ∧ x ∈ farCube S n θ v := by
  simp only [owners, Finset.mem_filter]

/-- Cells with exactly `j` owners. -/
noncomputable def cellsWith (S : Finset ℂ) (n : ℕ) (θ : ℝ) (j : ℕ) :
    Finset (Fin (n - 2) → Bool) :=
  Finset.univ.filter fun x => ownerCount S n θ x = j

/-- `k_j`: the number of cells with exactly `j` owners. -/
noncomputable def k0 (S : Finset ℂ) (n : ℕ) (θ : ℝ) : ℕ := (cellsWith S n θ 0).card
noncomputable def k1 (S : Finset ℂ) (n : ℕ) (θ : ℝ) : ℕ := (cellsWith S n θ 1).card
noncomputable def k3 (S : Finset ℂ) (n : ℕ) (θ : ℝ) : ℕ := (cellsWith S n θ 3).card
noncomputable def k4 (S : Finset ℂ) (n : ℕ) (θ : ℝ) : ℕ := (cellsWith S n θ 4).card

/-- `R*`: points of `R` whose far cube meets a cell with at least three owners. -/
noncomputable def Rstar (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  (R S n θ).filter fun v => ∃ x ∈ farCube S n θ v, 3 ≤ ownerCount S n θ x

lemma mem_Rstar {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ Rstar S n θ ↔ v ∈ R S n θ ∧ ∃ x ∈ farCube S n θ v, 3 ≤ ownerCount S n θ x := by
  simp only [Rstar, Finset.mem_filter]

/-- `T+` cubes are pairwise disjoint. -/
lemma card_owners_inter_Tplus_le {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ) (θ : ℝ)
    (x : Fin (n - 2) → Bool) : (owners S n θ x ∩ Tplus S n θ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  simp only [Finset.mem_inter, mem_owners, mem_Tplus] at ha hb
  rcases inWindow_of_mem_farCube hn ha.1.1 hb.1.1 hab ha.1.2 hb.1.2 with h | h
  · exact hb.2.2.2 ⟨a, ha.1.1, hab, h⟩
  · exact ha.2.2.2 ⟨b, hb.1.1, Ne.symm hab, h⟩

/-- `T-` cubes are pairwise disjoint. -/
lemma card_owners_inter_Tminus_le {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ) (θ : ℝ)
    (x : Fin (n - 2) → Bool) : (owners S n θ x ∩ Tminus S n θ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  simp only [Finset.mem_inter, mem_owners, mem_Tminus] at ha hb
  rcases inWindow_of_mem_farCube hn ha.1.1 hb.1.1 hab ha.1.2 hb.1.2 with h | h
  · exact ha.2.2.1 ⟨b, hb.1.1, Ne.symm hab, h⟩
  · exact hb.2.2.1 ⟨a, ha.1.1, hab, h⟩

/-- `R_L` cubes are pairwise disjoint. -/
lemma card_owners_inter_RL_le {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ) (θ : ℝ)
    (x : Fin (n - 2) → Bool) : (owners S n θ x ∩ RL S n θ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  simp only [Finset.mem_inter, mem_owners] at ha hb
  rcases inWindow_of_mem_farCube hn ha.1.1 hb.1.1 hab ha.1.2 hb.1.2 with h | h
  · have h1 := ((mem_RL.mp hb.2).2 a ha.1.1 hab).1 h
    have h2 := ((mem_RL.mp ha.2).2 b hb.1.1 (Ne.symm hab)).2 h
    linarith
  · have h1 := ((mem_RL.mp ha.2).2 b hb.1.1 (Ne.symm hab)).1 h
    have h2 := ((mem_RL.mp hb.2).2 a ha.1.1 hab).2 h
    linarith

/-- `R_R` cubes are pairwise disjoint. -/
lemma card_owners_inter_RR_le {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ) (θ : ℝ)
    (x : Fin (n - 2) → Bool) : (owners S n θ x ∩ RR S n θ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  simp only [Finset.mem_inter, mem_owners] at ha hb
  rcases inWindow_of_mem_farCube hn ha.1.1 hb.1.1 hab ha.1.2 hb.1.2 with h | h
  · have h1 := ((mem_RR.mp hb.2).2 a ha.1.1 hab).1 h
    have h2 := ((mem_RR.mp ha.2).2 b hb.1.1 (Ne.symm hab)).2 h
    linarith
  · have h1 := ((mem_RR.mp ha.2).2 b hb.1.1 (Ne.symm hab)).1 h
    have h2 := ((mem_RR.mp hb.2).2 a ha.1.1 hab).2 h
    linarith

/-- A `Z` cube meets no other cube. -/
lemma eq_of_mem_owners_of_mem_Z {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {θ : ℝ}
    {x : Fin (n - 2) → Bool} {v w : ℂ} (hv : v ∈ owners S n θ x) (hvZ : v ∈ Z S n θ)
    (hw : w ∈ owners S n θ x) : w = v := by
  by_contra hwv
  obtain ⟨hvS, hxv⟩ := mem_owners.mp hv
  obtain ⟨hwS, hxw⟩ := mem_owners.mp hw
  rcases inWindow_of_mem_farCube hn hvS hwS (Ne.symm hwv) hxv hxw with h | h
  · exact (mem_Z.mp hvZ).2.1 ⟨w, hwS, hwv, h⟩
  · exact (mem_Z.mp hvZ).2.2 ⟨w, hwS, hwv, h⟩

/-- A cell owned by a `Z` point has exactly one owner. -/
theorem ownerCount_eq_one_of_mem_Z {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {θ : ℝ}
    {x : Fin (n - 2) → Bool} {v : ℂ} (hvZ : v ∈ Z S n θ) (hx : x ∈ farCube S n θ v) :
    ownerCount S n θ x = 1 := by
  have hv : v ∈ owners S n θ x := mem_owners.mpr ⟨(mem_Z.mp hvZ).1, hx⟩
  unfold ownerCount
  rw [Finset.card_eq_one]
  exact ⟨v, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hv, fun w hw => eq_of_mem_owners_of_mem_Z hn hv hvZ hw⟩⟩

/-- Every cell has at most four owners: one from each of `T+`, `T-`, `R_L`, `R_R`. -/
theorem ownerCount_le_four {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) (x : Fin (n - 2) → Bool) : ownerCount S n θ x ≤ 4 := by
  by_cases hz : ∃ v ∈ owners S n θ x, v ∈ Z S n θ
  · obtain ⟨v, hv, hvZ⟩ := hz
    have : ownerCount S n θ x = 1 := ownerCount_eq_one_of_mem_Z hn hvZ (mem_owners.mp hv).2
    omega
  · have hsub : owners S n θ x ⊆ owners S n θ x ∩ Tplus S n θ ∪ owners S n θ x ∩ Tminus S n θ ∪
        owners S n θ x ∩ RL S n θ ∪ owners S n θ x ∩ RR S n θ := by
      intro v hv
      have hvS := (mem_owners.mp hv).1
      have hR := R_eq_RL_union_RR (by omega) hB θ
      simp only [Finset.mem_union, Finset.mem_inter, mem_Tplus, mem_Tminus]
      by_cases hu : UpEvent S n θ v <;> by_cases hd : DownEvent S n θ v
      · have hvR : v ∈ RL S n θ ∪ RR S n θ := hR ▸ mem_R.mpr ⟨hvS, hu, hd⟩
        rcases Finset.mem_union.mp hvR with h | h <;> tauto
      · tauto
      · tauto
      · exact absurd ⟨v, hv, mem_Z.mpr ⟨hvS, hu, hd⟩⟩ hz
    have h := Finset.card_le_card hsub
    have := Finset.card_union_le (owners S n θ x ∩ Tplus S n θ ∪ owners S n θ x ∩ Tminus S n θ ∪
      owners S n θ x ∩ RL S n θ) (owners S n θ x ∩ RR S n θ)
    have := Finset.card_union_le (owners S n θ x ∩ Tplus S n θ ∪ owners S n θ x ∩ Tminus S n θ)
      (owners S n θ x ∩ RL S n θ)
    have := Finset.card_union_le (owners S n θ x ∩ Tplus S n θ) (owners S n θ x ∩ Tminus S n θ)
    have := card_owners_inter_Tplus_le hn S θ x
    have := card_owners_inter_Tminus_le hn S θ x
    have := card_owners_inter_RL_le hn S θ x
    have := card_owners_inter_RR_le hn S θ x
    unfold ownerCount
    omega

/-- Double counting: `∑_{v ∈ T} |C(v)| = ∑_x #{v ∈ T : x ∈ C(v)}`. -/
lemma sum_card_farCube (S T : Finset ℂ) (n : ℕ) (θ : ℝ) :
    ∑ v ∈ T, (farCube S n θ v).card = ∑ x, (T.filter fun v => x ∈ farCube S n θ v).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun v (x : Fin (n - 2) → Bool) => x ∈ farCube S n θ v) (s := T) (t := Finset.univ)
  simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using h

/-- Cell charge: `O(x) + 2 [O(x) = 0] + [O(x) = 1] ≤ 2 + #{v ∈ R* : x ∈ C(v)}`. A cell with at
least three owners has no `Z` owner, at most one `T+` and one `T-` owner, and all its `R` owners
lie in `R*`. -/
lemma cell_charge {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ) (θ : ℝ) (x : Fin (n - 2) → Bool) :
    ownerCount S n θ x + 2 * (if ownerCount S n θ x = 0 then 1 else 0) +
      (if ownerCount S n θ x = 1 then 1 else 0) ≤
    2 + ((Rstar S n θ).filter fun v => x ∈ farCube S n θ v).card := by
  by_cases h3 : 3 ≤ ownerCount S n θ x
  · rw [if_neg (by omega), if_neg (by omega)]
    have hZ : ∀ v ∈ owners S n θ x, v ∉ Z S n θ := fun v hv hvZ => by
      have := ownerCount_eq_one_of_mem_Z hn hvZ (mem_owners.mp hv).2
      omega
    have hsub : owners S n θ x ⊆ owners S n θ x ∩ Tplus S n θ ∪ owners S n θ x ∩ Tminus S n θ ∪
        (Rstar S n θ).filter fun v => x ∈ farCube S n θ v := by
      intro v hv
      obtain ⟨hvS, hxv⟩ := mem_owners.mp hv
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, mem_Tplus, mem_Tminus,
        mem_Rstar]
      by_cases hu : UpEvent S n θ v <;> by_cases hd : DownEvent S n θ v
      · exact Or.inr ⟨⟨mem_R.mpr ⟨hvS, hu, hd⟩, x, hxv, h3⟩, hxv⟩
      · tauto
      · tauto
      · exact absurd (mem_Z.mpr ⟨hvS, hu, hd⟩) (hZ v hv)
    have h := Finset.card_le_card hsub
    have := Finset.card_union_le (owners S n θ x ∩ Tplus S n θ ∪ owners S n θ x ∩ Tminus S n θ)
      ((Rstar S n θ).filter fun v => x ∈ farCube S n θ v)
    have := Finset.card_union_le (owners S n θ x ∩ Tplus S n θ) (owners S n θ x ∩ Tminus S n θ)
    have := card_owners_inter_Tplus_le hn S θ x
    have := card_owners_inter_Tminus_le hn S θ x
    unfold ownerCount at h3 ⊢
    omega
  · split_ifs <;> omega

/-- **Lemma T′** (Opus-2b, every direction): `N + k1 + 2 k0 ≤ 4 * 2 ^ (n - 3) + |R*|`. -/
theorem lemma_T_prime {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ) (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) : S.card + k1 S n θ + 2 * k0 S n θ ≤ 4 * 2 ^ (n - 3) + (Rstar S n θ).card := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => cell_charge hn S θ x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ← sum_card_farCube S (Rstar S n θ)] at hsum
  have hO : ∑ x, ownerCount S n θ x = ∑ v ∈ S, (farCube S n θ v).card :=
    (sum_card_farCube S S n θ).symm
  have hk0 : ∑ x, (if ownerCount S n θ x = 0 then 1 else 0) = k0 S n θ := by
    rw [k0, cellsWith, Finset.card_filter]
  have hk1 : ∑ x, (if ownerCount S n θ x = 1 then 1 else 0) = k1 S n θ := by
    rw [k1, cellsWith, Finset.card_filter]
  have hcells : Fintype.card (Fin (n - 2) → Bool) = 2 * 2 ^ (n - 3) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      show n - 2 = (n - 3) + 1 by omega, pow_succ']
  have hext : ∑ v ∈ Rstar S n θ, (farCube S n θ v).card + S.card ≤
      ∑ v ∈ S, (farCube S n θ v).card + (Rstar S n θ).card := by
    have hsub : Rstar S n θ ⊆ S := fun v hv => (mem_R.mp (mem_Rstar.mp hv).1).1
    rw [← Finset.sum_sdiff hsub, ← Finset.card_sdiff_add_card_eq_card hsub]
    have : (S \ Rstar S n θ).card ≤ ∑ v ∈ S \ Rstar S n θ, (farCube S n θ v).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun v hv =>
        Finset.card_pos.mpr (farCube_nonempty (by omega) hB θ (Finset.mem_sdiff.mp hv).1)
    omega
  rw [hO, hk0, hk1, hcells, smul_eq_mul] at hsum
  omega

/-- Each `Z` point owns its own one-owner cell, so `|Z| ≤ k1`. -/
theorem card_Z_le_k1 {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    (θ : ℝ) : (Z S n θ).card ≤ k1 S n θ := by
  refine Finset.card_le_card_of_forall_subsingleton (fun v x => x ∈ farCube S n θ v) ?_ ?_
  · intro v hv
    obtain ⟨x, hx⟩ := farCube_nonempty (by omega) hB θ (mem_Z.mp hv).1
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ownerCount_eq_one_of_mem_Z hn hv hx⟩, hx⟩
  · intro x _ a ha b hb
    exact (eq_of_mem_owners_of_mem_Z hn (mem_owners.mpr ⟨(mem_Z.mp ha.1).1, ha.2⟩) ha.1
      (mem_owners.mpr ⟨(mem_Z.mp hb.1).1, hb.2⟩)).symm

/-- **Lemma T′, `Z` form:** `N + |Z| ≤ 4 * 2 ^ (n - 3) + |R*|`, sharper than P6. -/
theorem card_add_card_Z_le_Rstar {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    S.card + (Z S n θ).card ≤ 4 * 2 ^ (n - 3) + (Rstar S n θ).card := by
  have := lemma_T_prime hn S hB θ
  have := card_Z_le_k1 hn hB θ
  omega

/-- `STAR` at direction `θ`: `|R*| ≤ 2 ^ (n - 3) + k1 + 2 k0`. -/
def STARAt (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Prop :=
  (Rstar S n θ).card ≤ 2 ^ (n - 3) + k1 S n θ + 2 * k0 S n θ

/-- `STARZ` at direction `θ`: `|R*| ≤ 2 ^ (n - 3) + |Z|`. -/
def STARZAt (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Prop :=
  (Rstar S n θ).card ≤ 2 ^ (n - 3) + (Z S n θ).card

/-- For a valid set, `STARZ` at `θ` gives `STAR` at `θ`. -/
theorem STARAt_of_STARZAt {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {θ : ℝ} (h : STARZAt n S θ) : STARAt n S θ := by
  have := card_Z_le_k1 hn hB θ
  unfold STARZAt at h
  unfold STARAt
  omega

/-- `STAR` at one direction bounds a valid set: `|S| ≤ 5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_STARAt {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {θ : ℝ} (h : STARAt n S θ) : S.card ≤ 5 * 2 ^ (n - 3) := by
  have := lemma_T_prime hn S hB θ
  unfold STARAt at h
  omega

/-- **Conditional Sendov bridge from `STAR`.** -/
theorem sendov_of_STAR {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hSTAR : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, STARAt n S θ) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_card_le hn h1 h2 fun S hB => by
    by_contra hlt
    obtain ⟨θ, hθ⟩ := hSTAR S hB (by omega)
    exact hlt (card_le_five_mul_of_STARAt hn hB hθ)

/-- `p <_3 q` at direction `θ`: `q ≠ p` and the bearing of `q - p` lies in the open cone
`(θ - 3u/2, θ + 3u/2)` modulo `2π`, `u = π / n`. -/
def Lt3 (n : ℕ) (θ : ℝ) (p q : ℂ) : Prop :=
  p ≠ q ∧ InArc n 1 (θ - π / n / 2) (q - p)

/-- `H3U` at direction `θ`: every `<_3`-chain of points of `S` has at most five points. -/
def H3At (n : ℕ) (S : Finset ℂ) (θ : ℝ) : Prop :=
  ∀ l : List ℂ, (∀ x ∈ l, x ∈ S) → l.IsChain (Lt3 n θ) → l.length ≤ 5

/-- **Mirsky with the width-`3u` antichain bound** (Opus-1b P2, P3). If every `<_3`-chain in
`T ⊆ S` has at most `m` points, then `|T| ≤ m * 2 ^ (n - 3)`: the `<_3`-minimal points form a
`<_3`-antichain, which avoids the open arc `(θ - 3u/2, θ + 3u/2)` and so has at most `2 ^ (n - 3)`
points by `card_le_of_arc_free`, and the rest has chains of at most `m - 1` points. -/
theorem card_le_mul_of_chain_le {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) (m : ℕ) :
    ∀ T ⊆ S, (∀ l : List ℂ, (∀ x ∈ l, x ∈ T) → l.IsChain (Lt3 n θ) → l.length ≤ m) →
      T.card ≤ m * 2 ^ (n - 3) := by
  classical
  induction m with
  | zero =>
    intro T _ hT
    rw [zero_mul, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have := hT [v] (by simpa using hv) (List.IsChain.singleton v)
    simp at this
  | succ m ih =>
    intro T hTS hT
    set M := T.filter fun v => ∀ w ∈ T, ¬ Lt3 n θ w v with hM
    have hMT : M ⊆ T := Finset.filter_subset _ _
    have hMc : M.card ≤ 2 ^ (n - 3) := by
      have h := card_le_of_arc_free (j := 1) (by omega) M
        (strictAngleBound_mono hB (hMT.trans hTS)) (θ - π / n / 2)
        (fun p hp q hq hpq harc => (Finset.mem_filter.mp hq).2 p (hMT hp) ⟨hpq, harc⟩)
      rwa [show n - 2 - 1 = n - 3 by omega] at h
    have hRc : (T \ M).card ≤ m * 2 ^ (n - 3) := by
      refine ih (T \ M) (Finset.sdiff_subset.trans hTS) fun l hl hc => ?_
      cases l with
      | nil => simp
      | cons c rest =>
        have hcT := Finset.mem_sdiff.mp (hl c (by simp))
        obtain ⟨w, hw, hwc⟩ : ∃ w ∈ T, Lt3 n θ w c := by
          by_contra hno
          exact hcT.2 (Finset.mem_filter.mpr ⟨hcT.1, fun w hw hwc => hno ⟨w, hw, hwc⟩⟩)
        have h := hT (w :: c :: rest) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hw
          · exact (Finset.mem_sdiff.mp (hl x hx)).1) (List.IsChain.cons_cons hwc hc)
        simp only [List.length_cons] at h ⊢
        omega
    rw [← Finset.card_sdiff_add_card_eq_card hMT, Nat.succ_mul]
    omega

/-- `H3U` at one direction bounds a valid set: `|S| ≤ 5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_H3U {n : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) {θ : ℝ} (h : H3At n S θ) : S.card ≤ 5 * 2 ^ (n - 3) :=
  card_le_mul_of_chain_le hn hB θ 5 S subset_rfl h

/-- **Conditional Sendov bridge from `H3U`.** -/
theorem sendov_of_H3U {n N : ℕ} (hn : 4 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hH3 : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, H3At n S θ) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_card_le (by omega) h1 h2 fun S hB => by
    by_contra hlt
    obtain ⟨θ, hθ⟩ := hH3 S hB (by omega)
    exact hlt (card_le_five_mul_of_H3U hn hB hθ)

/-- **All-`n` dispatcher.** Sendov's determination for every level `n ≥ 7` extends to every
`n ≥ 3`; levels `3` to `6` are the banked `sendov_n3` to `sendov_n6`. -/
theorem sendov_all_n_of_ge7
    (hGe7 : ∀ n N : ℕ, 7 ≤ n → 2 ^ (n - 1) < N → N ≤ 2 ^ n →
      minimaxAngle N =
        if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
        else (1 - 2 / (2 * (n : ℝ) - 1)) * π)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  by_cases h7 : 7 ≤ n
  · exact hGe7 n N h7 h1 h2
  · rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl | rfl
    · exact_mod_cast sendov_n3 h1 h2
    · exact_mod_cast sendov_n4 h1 h2
    · exact_mod_cast sendov_n5 h1 h2
    · exact_mod_cast sendov_n6 h1 h2

/-- **All-`n` Sendov from `LH1` at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_LH1_ge7
    (hLH1 : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, LH1At n S θ)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun m _ hm h1 h2 => sendov_of_LH1 (by omega) h1 h2 (hLH1 m hm)) hn h1 h2

/-- **All-`n` Sendov from window `k`-cores at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_window_core_ge7
    (hCore : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card →
      ∃ (k : ℕ) (φ : ℝ) (A B : Finset ℂ), 0 < k ∧ A ⊆ S ∧ B ⊆ S ∧ A.Nonempty ∧ B.Nonempty ∧
        (∀ p ∈ A, ∃ D : Finset ℂ, D ⊆ B ∧ k ≤ D.card ∧
          ∀ q ∈ D, q ≠ p ∧ InWindow n φ (q - p)) ∧
        (∀ q ∈ B, ∃ D : Finset ℂ, D ⊆ A ∧ k ≤ D.card ∧
          ∀ p ∈ D, p ≠ q ∧ InWindow n φ (q - p)) ∧
        S.card ≤ 3 * 2 ^ (n - 3) + k)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun m _ hm h1 h2 => sendov_of_window_core (by omega) h1 h2 (hCore m hm))
    hn h1 h2

/-- **All-`n` Sendov from butterflies at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_butterfly_ge7
    (hBF : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card →
      ∃ (k : ℕ) (φ : ℝ) (O : ℂ), 0 < k ∧ HasButterfly n k S φ O ∧ S.card ≤ 3 * 2 ^ (n - 3) + k)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun m _ hm h1 h2 => sendov_of_butterfly (by omega) h1 h2 (hBF m hm))
    hn h1 h2

/-- **All-`n` Sendov from route `RL` at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_RL_ge7
    (hRL : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, RouteRL n S θ)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun m _ hm h1 h2 => sendov_of_RL (by omega) h1 h2 (hRL m hm)) hn h1 h2

/-- **All-`n` Sendov from `STAR` at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_STAR_ge7
    (hSTAR : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, STARAt n S θ)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun m _ hm h1 h2 => sendov_of_STAR (by omega) h1 h2 (hSTAR m hm)) hn h1 h2

/-- **All-`n` Sendov from `H3U` at levels `n ≥ 7`.** -/
theorem sendov_all_n_of_H3U_ge7
    (hH3 : ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card → ∃ θ : ℝ, H3At n S θ)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_ge7 (fun m _ hm h1 h2 => sendov_of_H3U (by omega) h1 h2 (hH3 m hm)) hn h1 h2

end PlanarWindow

end Erdos504
