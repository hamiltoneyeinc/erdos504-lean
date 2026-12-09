import Erdos504.Main

/-!
# Planar open-window bound (P6) and the conditional any-direction Sendov bridge

Fix `n ≥ 3`, a direction `θ`, and the open window `J_θ = (θ - π / n, θ + π / n)` modulo `2π`.
For a finite planar set `S` whose angles are all `< π - π / n`:

* a point has an *up event* when some bearing from it lies in `J_θ`, and a *down event* when
  some ray into it has direction in `J_θ`;
* `Tplus`, `Tminus`, `Z`, `R` are the points with only an up event, only a down event, neither,
  and both;
* `card_Tplus_union_Z_le` and `card_Tminus_union_Z_le`: each flat side has at most
  `2 * 2 ^ (n - 3)` points;
* `planar_window_bound` (P6, additive): `S.card + (Z S n θ).card ≤ 4 * 2 ^ (n - 3) + (R S n θ).card`;
* `sendov_of_anydir`: Sendov's determination for `2 ^ (n - 1) < N ≤ 2 ^ n`, conditional on a
  direction with `(R S n θ).card ≤ 2 ^ (n - 3) + (Z S n θ).card` for every valid large set.
-/

open scoped Real EuclideanGeometry

namespace Erdos504

namespace PlanarWindow

open Crossing

/-- The direction of `z` lies in the open window `J_θ = (θ - π / n, θ + π / n)` modulo `2π`. -/
def InWindow (n : ℕ) (θ : ℝ) (z : ℂ) : Prop :=
  ∃ k : ℤ, θ - π / (n : ℝ) < Complex.arg z + (k : ℝ) * (2 * π) ∧
    Complex.arg z + (k : ℝ) * (2 * π) < θ + π / (n : ℝ)

/-- Up event at `v`: some bearing from `v` to another point of `S` lies in `J_θ`. -/
def UpEvent (S : Finset ℂ) (n : ℕ) (θ : ℝ) (v : ℂ) : Prop :=
  ∃ w ∈ S, w ≠ v ∧ InWindow n θ (w - v)

/-- Down event at `v`: some ray from another point of `S` into `v` has direction in `J_θ`. -/
def DownEvent (S : Finset ℂ) (n : ℕ) (θ : ℝ) (v : ℂ) : Prop :=
  ∃ w ∈ S, w ≠ v ∧ InWindow n θ (v - w)

/-- Points of `S` with an up event. -/
noncomputable def up (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => UpEvent S n θ v) (Classical.decPred _) S

/-- Points of `S` with a down event. -/
noncomputable def down (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => DownEvent S n θ v) (Classical.decPred _) S

/-- `T+`: an up event and no down event. -/
noncomputable def Tplus (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => UpEvent S n θ v ∧ ¬ DownEvent S n θ v) (Classical.decPred _) S

/-- `T-`: a down event and no up event. -/
noncomputable def Tminus (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => ¬ UpEvent S n θ v ∧ DownEvent S n θ v) (Classical.decPred _) S

/-- `Z`: neither an up event nor a down event. -/
noncomputable def Z (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => ¬ UpEvent S n θ v ∧ ¬ DownEvent S n θ v) (Classical.decPred _) S

/-- `R`: both an up event and a down event. -/
noncomputable def R (S : Finset ℂ) (n : ℕ) (θ : ℝ) : Finset ℂ :=
  @Finset.filter ℂ (fun v => UpEvent S n θ v ∧ DownEvent S n θ v) (Classical.decPred _) S

lemma mem_Tplus {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ Tplus S n θ ↔ v ∈ S ∧ UpEvent S n θ v ∧ ¬ DownEvent S n θ v := by
  simp only [Tplus, Finset.mem_filter]

lemma mem_Tminus {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ Tminus S n θ ↔ v ∈ S ∧ ¬ UpEvent S n θ v ∧ DownEvent S n θ v := by
  simp only [Tminus, Finset.mem_filter]

lemma mem_Z {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ Z S n θ ↔ v ∈ S ∧ ¬ UpEvent S n θ v ∧ ¬ DownEvent S n θ v := by
  simp only [Z, Finset.mem_filter]

lemma mem_R {S : Finset ℂ} {n : ℕ} {θ : ℝ} {v : ℂ} :
    v ∈ R S n θ ↔ v ∈ S ∧ UpEvent S n θ v ∧ DownEvent S n θ v := by
  simp only [R, Finset.mem_filter]

/-- **Flat-side bound.** A valid set none of whose ordered pair directions lies in the open
window `J_θ` has at most `2 ^ (n - 2) = 2 * 2 ^ (n - 3)` points: every unordered pair has a
direction in the closed arc `[θ + π / n, θ + π - π / n]`, which splits into `n - 2` closed arcs of
width `π / n`, and no closed arc carries a two-step path. -/
theorem card_le_of_window_free {n : ℕ} (hn : 3 ≤ n) (F : Finset ℂ)
    (hB : StrictAngleBound (π / n) F) (θ : ℝ)
    (hF : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬ InWindow n θ (q - p)) :
    F.card ≤ 2 * 2 ^ (n - 3) := by
  classical
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = π / (n : ℝ) := ⟨_, rfl⟩
  rw [← hu_def] at hB
  have hu : 0 < u := by rw [hu_def]; positivity
  have hnu : (n : ℝ) * u = π := by rw [hu_def]; field_simp
  have hu_lt : 2 * u < π := by nlinarith
  let dir : F → F → ℝ := fun p q =>
    toIcoMod Real.two_pi_pos θ (Complex.arg ((q : ℂ) - (p : ℂ)))
  have hdir_lo : ∀ p q : F, θ ≤ dir p q := fun p q =>
    (toIcoMod_mem_Ico Real.two_pi_pos θ _).1
  have hdir_hi : ∀ p q : F, dir p q < θ + 2 * π := fun p q =>
    (toIcoMod_mem_Ico Real.two_pi_pos θ _).2
  have hdir_polar : ∀ {p q : F}, p ≠ q →
      ∃ r : ℝ, 0 < r ∧ (q : ℂ) - (p : ℂ) = (r : ℂ) * Complex.exp ((dir p q : ℂ) * Complex.I) := by
    intro p q hpq
    have hne : (q : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
    refine ⟨‖(q : ℂ) - (p : ℂ)‖, norm_pos_iff.mpr hne, ?_⟩
    rw [cong2Pi_iff_exp_eq.mp (cong2Pi_toIcoMod θ (Complex.arg ((q : ℂ) - (p : ℂ))))]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hdir_rev : ∀ {p q : F}, p ≠ q →
      dir q p = if dir p q < θ + π then dir p q + π else dir p q - π := by
    intro p q hpq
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
    have hc := cong2Pi_iff_exp_eq.mpr hexp
    have hlo1 := hdir_lo p q; have hhi1 := hdir_hi p q
    have hlo2 := hdir_lo q p; have hhi2 := hdir_hi q p
    split_ifs with hlt
    · exact eq_of_cong2Pi_of_abs_lt hc (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
    · have hc' : Cong2Pi (dir q p) (dir p q - π) := cong2Pi_trans hc ⟨1, by ring⟩
      exact eq_of_cong2Pi_of_abs_lt hc' (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
  -- A window-free direction, normalized into `[θ, θ + 2π)`, lies in `[θ + u, θ + 2π - u]`.
  have hdir_out : ∀ {p q : F}, p ≠ q → θ + u ≤ dir p q ∧ dir p q ≤ θ + 2 * π - u := by
    intro p q hpq
    have hnw := hF p p.2 q q.2 (fun h => hpq (Subtype.ext h))
    obtain ⟨m, hm⟩ := cong2Pi_toIcoMod θ (Complex.arg ((q : ℂ) - (p : ℂ)))
    have hlo := hdir_lo p q
    have hhi := hdir_hi p q
    change dir p q - _ = _ at hm
    constructor
    · by_contra hlt
      exact hnw ⟨m, by rw [← hu_def]; linarith, by rw [← hu_def]; linarith [not_le.mp hlt]⟩
    · by_contra hgt
      exact hnw ⟨m - 1, by rw [← hu_def]; push_cast; linarith [not_le.mp hgt],
        by rw [← hu_def]; push_cast; linarith⟩
  -- Closed arcs `[θ + u + k u, θ + u + (k + 1) u]`, `k < n - 2`.
  let InFwd : Fin (n - 2) → F → F → Prop := fun k p q =>
    p ≠ q ∧ θ + u + (k.val : ℝ) * u ≤ dir p q ∧ dir p q ≤ θ + u + ((k.val : ℝ) + 1) * u
  have hno_path : ∀ (k : Fin (n - 2)) (p q r : F), InFwd k p q → InFwd k q r → False := by
    intro k p q r ⟨hpq, h1lo, h1hi⟩ ⟨hqr, h2lo, h2hi⟩
    have hk : (k.val : ℝ) + 1 ≤ (n : ℝ) - 2 := by
      have h := k.isLt
      have h' : k.val + 1 + 2 ≤ n := by omega
      have h'' : ((k.val + 1 + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h'
      push_cast at h''; linarith
    have hku : ((k.val : ℝ) + 1) * u ≤ π - 2 * u := by
      have := mul_le_mul_of_nonneg_right hk hu.le
      nlinarith
    have hlt_pi : dir p q < θ + π := by linarith
    have hrev : dir q p = dir p q + π := by rw [hdir_rev hpq, if_pos hlt_pi]
    have hpr : p ≠ r := by
      intro hpr
      subst hpr
      linarith
    obtain ⟨r1, hr1, hp1⟩ := hdir_polar hpq.symm
    obtain ⟨r2, hr2, hp2⟩ := hdir_polar hqr
    have hang_ge : π - u ≤ EuclideanGeometry.angle (p : ℂ) (q : ℂ) (r : ℂ) := by
      by_cases hcmp : dir p q ≤ dir q r
      · have hang := ErdosSzekeresStrict.angle_of_polar_le_pi hr2 hr1 hp2 hp1
          (by rw [hrev]; linarith) (by rw [hrev]; linarith)
        rw [EuclideanGeometry.angle_comm, hang, hrev]
        linarith
      · have hang := ErdosSzekeresStrict.angle_of_polar_ge_pi hr2 hr1 hp2 hp1
          (by rw [hrev]; linarith) (by rw [hrev]; linarith [Real.pi_pos])
        rw [EuclideanGeometry.angle_comm, hang, hrev]
        linarith
    have hlt := hB (p : ℂ) p.2 (q : ℂ) q.2 (r : ℂ) r.2
      (fun h => hpq (Subtype.ext h)) (fun h => hqr (Subtype.ext h.symm))
      (fun h => hpr (Subtype.ext h))
    linarith
  -- A direction in `[θ + u, θ + π - u]` lies in one of the `n - 2` closed arcs.
  have harc : ∀ {x y : F}, x ≠ y → dir x y ≤ θ + π - u → ∃ k : Fin (n - 2), InFwd k x y := by
    intro x y hxy hle
    have hlo := (hdir_out hxy).1
    have hnn : 0 ≤ (dir x y - θ - u) / u := div_nonneg (by linarith) hu.le
    by_cases hlt : (dir x y - θ - u) / u < ((n - 2 : ℕ) : ℝ)
    · refine ⟨⟨Nat.floor ((dir x y - θ - u) / u), (Nat.floor_lt hnn).mpr hlt⟩, hxy, ?_, ?_⟩
      · have h := (le_div_iff₀ hu).mp (Nat.floor_le hnn)
        change θ + u + ((Nat.floor ((dir x y - θ - u) / u) : ℕ) : ℝ) * u ≤ dir x y
        linarith
      · have h := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((dir x y - θ - u) / u))
        change dir x y ≤ θ + u + (((Nat.floor ((dir x y - θ - u) / u) : ℕ) : ℝ) + 1) * u
        linarith
    · have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hge := (le_div_iff₀ hu).mp (not_lt.mp hlt)
      rw [hcast2] at hge
      refine ⟨⟨n - 3, by omega⟩, hxy, ?_, ?_⟩
      · change θ + u + ((n - 3 : ℕ) : ℝ) * u ≤ dir x y
        rw [hcast3]; nlinarith
      · change dir x y ≤ θ + u + (((n - 3 : ℕ) : ℝ) + 1) * u
        rw [hcast3]; nlinarith
  have hpair_arc : ∀ {p q : F}, p ≠ q → ∃ k : Fin (n - 2), InFwd k p q ∨ InFwd k q p := by
    intro p q hpq
    by_cases hlt : dir p q < θ + π
    · have hrev : dir q p = dir p q + π := by rw [hdir_rev hpq, if_pos hlt]
      have hout := (hdir_out hpq.symm).2
      obtain ⟨k, hk⟩ := harc hpq (by linarith)
      exact ⟨k, Or.inl hk⟩
    · have hrev : dir q p = dir p q - π := by rw [hdir_rev hpq, if_neg hlt]
      have hout := (hdir_out hpq).2
      obtain ⟨k, hk⟩ := harc hpq.symm (by linarith)
      exact ⟨k, Or.inr hk⟩
  -- Binary code: `c p k` records whether some arc-`k` step ends at `p`.
  let c : F → (Fin (n - 2) → Bool) := fun p k => decide (∃ q : F, InFwd k q p)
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
  have hcard := Fintype.card_le_of_injective c hc_inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have h : n - 2 = (n - 3) + 1 := by omega
    rw [h, pow_succ']
  omega

lemma strictAngleBound_mono {α : ℝ} {S F : Finset ℂ} (hB : StrictAngleBound α S)
    (hFS : F ⊆ S) : StrictAngleBound α F :=
  fun x hx z hz y hy => hB x (hFS hx) z (hFS hz) y (hFS hy)

open Classical in
/-- **Flat side, no down event:** `|T+ ∪ Z| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_Tplus_union_Z_le {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ)
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    (Tplus S n θ ∪ Z S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hmem : ∀ v ∈ Tplus S n θ ∪ Z S n θ, v ∈ S ∧ ¬ DownEvent S n θ v := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact ⟨(mem_Tplus.mp h).1, (mem_Tplus.mp h).2.2⟩
    · exact ⟨(mem_Z.mp h).1, (mem_Z.mp h).2.2⟩
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB fun v hv => (hmem v hv).1) θ ?_
  intro p hp q hq hpq hw
  exact (hmem q hq).2 ⟨p, (hmem p hp).1, hpq, hw⟩

open Classical in
/-- **Flat side, no up event:** `|T- ∪ Z| ≤ 2 * 2 ^ (n - 3)`. -/
theorem card_Tminus_union_Z_le {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ)
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) :
    (Tminus S n θ ∪ Z S n θ).card ≤ 2 * 2 ^ (n - 3) := by
  have hmem : ∀ v ∈ Tminus S n θ ∪ Z S n θ, v ∈ S ∧ ¬ UpEvent S n θ v := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact ⟨(mem_Tminus.mp h).1, (mem_Tminus.mp h).2.1⟩
    · exact ⟨(mem_Z.mp h).1, (mem_Z.mp h).2.1⟩
  refine card_le_of_window_free hn _ (strictAngleBound_mono hB fun v hv => (hmem v hv).1) θ ?_
  intro p hp q hq hpq hw
  exact (hmem p hp).2 ⟨q, (hmem q hq).1, hpq.symm, hw⟩

/-- **P6, additive form:** `|S| + |Z| ≤ 4 * 2 ^ (n - 3) + |R|` for every direction `θ`. -/
theorem planar_window_bound {n : ℕ} (hn : 3 ≤ n) (S : Finset ℂ)
    (hB : Crossing.StrictAngleBound (π / n) S) (θ : ℝ) :
    S.card + (Z S n θ).card ≤ 4 * 2 ^ (n - 3) + (R S n θ).card := by
  classical
  have hA := card_Tplus_union_Z_le hn S hB θ
  have hD := card_Tminus_union_Z_le hn S hB θ
  have hS : S ⊆ ((Tplus S n θ ∪ Z S n θ) ∪ (Tminus S n θ ∪ Z S n θ)) ∪ R S n θ := by
    intro v hv
    simp only [Finset.mem_union, mem_Tplus, mem_Tminus, mem_Z, mem_R]
    tauto
  have hZ : Z S n θ ⊆ (Tplus S n θ ∪ Z S n θ) ∩ (Tminus S n θ ∪ Z S n θ) := by
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨Or.inr hv, Or.inr hv⟩
  have h1 := Finset.card_le_card hS
  have h2 := Finset.card_union_le
    ((Tplus S n θ ∪ Z S n θ) ∪ (Tminus S n θ ∪ Z S n θ)) (R S n θ)
  have h3 := Finset.card_le_card hZ
  have h4 := Finset.card_union_add_card_inter (Tplus S n θ ∪ Z S n θ) (Tminus S n θ ∪ Z S n θ)
  omega

/-- **Conditional Sendov bridge.** If every valid planar set with at least `5 * 2 ^ (n - 3) + 1`
points has a direction `θ` with `|R| ≤ 2 ^ (n - 3) + |Z|`, then Sendov's determination holds on
the whole range `2 ^ (n - 1) < N ≤ 2 ^ n`. -/
theorem sendov_of_anydir {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hAny : ∀ S : Finset ℂ, Crossing.StrictAngleBound (π / n) S →
      5 * 2 ^ (n - 3) + 1 ≤ S.card →
      ∃ θ : ℝ, (R S n θ).card ≤ 2 ^ (n - 3) + (Z S n θ).card) :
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
      obtain ⟨θ, hθ⟩ := hAny S hB (by omega)
      have hP6 := planar_window_bound hn S hB θ
      omega
    · intro ε hε
      obtain ⟨S, hcard, hS⟩ := Erdos504.szekeres_upper (by omega : 0 < n) hε
      exact ⟨S, by omega, fun x hx z hz y hy hxz hyz _ => hS x hx z hz y hy hxz hyz⟩
  · exact sendov_band_one hn h1 (by omega)

end PlanarWindow

end Erdos504
