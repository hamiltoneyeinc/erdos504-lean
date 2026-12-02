import Erdos504.CrossingPotential

/-!
# Antipodal No-Island Boolean Projection and Uniform `16/3` Bound

For any `C : TBConfig N M` with `M ≥ 2`, every vertex `v : Fin N` induces an antipodal,
no-island Boolean word `b v : ZMod (2 * M) → Bool` such that whenever `u < v` swap at
step `s = (C.a u v).val`, `b u` reads `true, true` and `b v` reads `false, false` on `{s, s + 1}`.

We construct `b v` explicitly via forward distance to the forced-rise / forced-fall sets,
and prove:
1. The general **Window Counting Lemma**: any subset `U ⊆ Fin N` whose elements have no
   internal separation outside `2d` consecutive steps satisfies `U.card ≤ 2 ^ d`.
2. **Exact `n = 3` (`M = 5`) bound:** `TBConfig N 5 → N ≤ 5`.
3. **Uniform Astra bound (`n ≥ 4`, `M = 2n - 1`):** `TBConfig N (2 * n - 1) → N ≤ 2 ^ (n + 1) / 3`,
   which immediately yields the exact **`n = 4` (`M = 7`) bound `N ≤ 10`**.
-/

namespace Erdos504.Crossing

section BooleanProjection

variable {N M : ℕ}

/-- Whether `v` moves right (rises) at cyclic step `s ∈ [0, 2M)`. -/
def IsRise (C : TBConfig N M) (v : Fin N) (s : ℕ) : Prop :=
  let r := s % (2 * M)
  if r < M then ∃ w : Fin N, v < w ∧ (C.a v w).val = r
  else ∃ u : Fin N, u < v ∧ (C.a u v).val = r - M

/-- Whether `v` moves left (falls) at cyclic step `s ∈ [0, 2M)`. -/
def IsFall (C : TBConfig N M) (v : Fin N) (s : ℕ) : Prop :=
  let r := s % (2 * M)
  if r < M then ∃ u : Fin N, u < v ∧ (C.a u v).val = r
  else ∃ w : Fin N, v < w ∧ (C.a v w).val = r - M

lemma isRise_mod (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    IsRise C v (s % (2 * M)) ↔ IsRise C v s := by
  simp [IsRise]

lemma isFall_mod (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    IsFall C v (s % (2 * M)) ↔ IsFall C v s := by
  simp [IsFall]

lemma isRise_add_M (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    IsRise C v (s + M) ↔ IsFall C v s := by
  unfold IsRise IsFall
  have hrm : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
  have hmod : (s + M) % (2 * M) =
      if s % (2 * M) < M then s % (2 * M) + M else s % (2 * M) - M := by
    rw [Nat.add_mod]
    have hMm : M % (2 * M) = M := Nat.mod_eq_of_lt (by omega)
    rw [hMm]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · have : s % (2 * M) + M = (s % (2 * M) - M) + 2 * M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  dsimp only
  split_ifs with h1 h2 h2 <;> try omega
  · simp
  · simp

lemma isFall_add_M (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    IsFall C v (s + M) ↔ IsRise C v s := by
  have h1 := isRise_add_M hM C v (s + M)
  have h2 : (s + M + M) % (2 * M) = s % (2 * M) := by
    rw [show s + M + M = s + 2 * M by omega, Nat.add_mod_right]
  rw [← isRise_mod C v (s + M + M), h2, isRise_mod] at h1
  exact h1.symm

lemma not_isRise_and_isFall_same (_hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    ¬ (IsRise C v s ∧ IsFall C v s) := by
  unfold IsRise IsFall
  dsimp only
  split_ifs with hlt
  · rintro ⟨⟨w, hvw, hw⟩, ⟨u, huv, hu⟩⟩
    have hnz := C.nz u v w huv hvw
    omega
  · rintro ⟨⟨u, huv, hu⟩, ⟨w, hvw, hw⟩⟩
    have hnz := C.nz u v w huv hvw
    omega

lemma not_isRise_and_isFall_next (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    ¬ (IsRise C v s ∧ IsFall C v (s + 1)) := by
  have hrm : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
  have hnext : (s + 1) % (2 * M) =
      if s % (2 * M) + 1 < 2 * M then s % (2 * M) + 1 else 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * M by omega)]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : s % (2 * M) + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
  unfold IsRise IsFall
  dsimp only
  rw [hnext]
  split_ifs with h1 h2 h3 h3 <;> try omega
  · rintro ⟨⟨w, hvw, hw⟩, ⟨u, huv, hu⟩⟩
    have hnz := C.nz u v w huv hvw; omega
  · rintro ⟨⟨w, hvw, hw⟩, ⟨w', hvw', hw'⟩⟩
    have heq1 : (C.a v w).val = M - 1 := by omega
    have heq2 : (C.a v w').val = 0 := by omega
    exact C.war v w' w hvw' hvw ⟨heq2, heq1⟩
  · rintro ⟨⟨u, huv, hu⟩, ⟨w, hvw, hw⟩⟩
    have hnz := C.nz u v w huv hvw; omega
  · rintro ⟨⟨u, huv, hu⟩, ⟨u', hu'v, hu'⟩⟩
    have heq1 : (C.a u v).val = M - 1 := by omega
    have heq2 : (C.a u' v).val = 0 := by omega
    exact C.wal u' u v hu'v huv ⟨heq2, heq1⟩

lemma not_isFall_and_isRise_next (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    ¬ (IsFall C v s ∧ IsRise C v (s + 1)) := by
  rintro ⟨hf, hr⟩
  have hr' : IsRise C v (s + M) := (isRise_add_M (by omega) C v s).mpr hf
  have hf' : IsFall C v (s + M + 1) := by
    rw [show s + M + 1 = (s + 1) + M by omega]
    exact (isFall_add_M (by omega) C v (s + 1)).mpr hr
  exact not_isRise_and_isFall_next hM C v (s + M) ⟨hr', hf'⟩

/-- Forced-`1` set: `t` meets a rise step (`t` or `t - 1` mod `2M`). -/
def ForceOne (C : TBConfig N M) (v : Fin N) (t : ℕ) : Prop :=
  IsRise C v t ∨ IsRise C v (t + 2 * M - 1)

/-- Forced-`0` set: `t` meets a fall step (`t` or `t - 1` mod `2M`). -/
def ForceZero (C : TBConfig N M) (v : Fin N) (t : ℕ) : Prop :=
  IsFall C v t ∨ IsFall C v (t + 2 * M - 1)

lemma forceOne_mod (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    ForceOne C v (t % (2 * M)) ↔ ForceOne C v t := by
  unfold ForceOne
  have h1 : (t % (2 * M) + 2 * M - 1) % (2 * M) = (t + 2 * M - 1) % (2 * M) := by
    have hge : 1 ≤ 2 * M := by omega
    rw [Nat.add_sub_assoc hge, Nat.add_sub_assoc hge, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [isRise_mod, ← isRise_mod C v (t % (2 * M) + 2 * M - 1), h1, isRise_mod]

lemma forceZero_mod (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    ForceZero C v (t % (2 * M)) ↔ ForceZero C v t := by
  unfold ForceZero
  have h1 : (t % (2 * M) + 2 * M - 1) % (2 * M) = (t + 2 * M - 1) % (2 * M) := by
    have hge : 1 ≤ 2 * M := by omega
    rw [Nat.add_sub_assoc hge, Nat.add_sub_assoc hge, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [isFall_mod, ← isFall_mod C v (t % (2 * M) + 2 * M - 1), h1, isFall_mod]

lemma forceOne_add_M (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    ForceOne C v (t + M) ↔ ForceZero C v t := by
  unfold ForceOne ForceZero
  have h1 : t + M + 2 * M - 1 = (t + 2 * M - 1) + M := by omega
  rw [h1, isRise_add_M hM, isRise_add_M hM]

lemma forceZero_add_M (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    ForceZero C v (t + M) ↔ ForceOne C v t := by
  unfold ForceOne ForceZero
  have h1 : t + M + 2 * M - 1 = (t + 2 * M - 1) + M := by omega
  rw [h1, isFall_add_M hM, isFall_add_M hM]

lemma forceOne_disjoint_forceZero (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    ¬ (ForceOne C v t ∧ ForceZero C v t) := by
  have hstep : ((t + 2 * M - 1) + 1) % (2 * M) = t % (2 * M) := by
    rw [show t + 2 * M - 1 + 1 = t + 2 * M by omega, Nat.add_mod_right]
  rintro ⟨h1 | h1, h0 | h0⟩
  · exact not_isRise_and_isFall_same hM C v t ⟨h1, h0⟩
  · have hr : IsRise C v ((t + 2 * M - 1) + 1) := by
      rw [← isRise_mod, hstep, isRise_mod]; exact h1
    exact not_isFall_and_isRise_next hM C v (t + 2 * M - 1) ⟨h0, hr⟩
  · have hf : IsFall C v ((t + 2 * M - 1) + 1) := by
      rw [← isFall_mod, hstep, isFall_mod]; exact h0
    exact not_isRise_and_isFall_next hM C v (t + 2 * M - 1) ⟨h1, hf⟩
  · exact not_isRise_and_isFall_same hM C v (t + 2 * M - 1) ⟨h1, h0⟩

lemma forceOne_adj (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ)
    (h : ForceOne C v t) : ForceOne C v (t + 1) ∨ ForceOne C v (t + 2 * M - 1) := by
  rcases h with h1 | h2
  · left; right
    have heq : (t + 1 + 2 * M - 1) % (2 * M) = t % (2 * M) := by
      rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega, Nat.add_mod_right]
    rw [← isRise_mod, heq, isRise_mod]; exact h1
  · right; left; exact h2

lemma forceZero_adj (hM : 1 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ)
    (h : ForceZero C v t) : ForceZero C v (t + 1) ∨ ForceZero C v (t + 2 * M - 1) := by
  have h' : ForceOne C v (t + M) := (forceOne_add_M hM C v t).mpr h
  rcases forceOne_adj hM C v (t + M) h' with ha | hb
  · left
    rw [show t + M + 1 = (t + 1) + M by omega, forceOne_add_M hM] at ha; exact ha
  · right
    rw [show t + M + 2 * M - 1 = (t + 2 * M - 1) + M by omega, forceOne_add_M hM] at hb; exact hb

/-- Forward distance `≤ 2M` from `t` to the first `d` with `P (t + d)`. -/
noncomputable def fwdDist (L : ℕ) (P : ℕ → Prop) (t : ℕ) : ℕ := by
  classical
  exact if h : ∃ d < L, P (t + d) then Nat.find h else L

lemma fwdDist_eq_zero_iff (hL : 0 < L) (P : ℕ → Prop) (t : ℕ) :
    fwdDist L P t = 0 ↔ P t := by
  classical
  unfold fwdDist
  split_ifs with h
  · constructor
    · intro h0
      have hspec := Nat.find_spec h
      rw [h0, add_zero] at hspec
      exact hspec.2
    · intro hp
      exact Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨hL, by simpa using hp⟩)
  · constructor
    · intro h0; omega
    · intro hp; exact absurd ⟨0, hL, by simpa using hp⟩ h

lemma fwdDist_lt (P : ℕ → Prop) (t : ℕ) (h : ∃ d < L, P (t + d)) :
    fwdDist L P t < L ∧ P (t + fwdDist L P t) := by
  classical
  unfold fwdDist
  rw [dif_pos h]
  exact Nat.find_spec h

lemma fwdDist_min (P : ℕ → Prop) (t d : ℕ) (hd : d < fwdDist L P t) : ¬ P (t + d) := by
  classical
  unfold fwdDist at hd
  split_ifs at hd with h
  · intro hp
    have hlt : d < L := lt_trans hd (Nat.find_spec h).1
    exact Nat.find_min h hd ⟨hlt, hp⟩
  · intro hp
    exact h ⟨d, hd, hp⟩

private lemma add_sub_mod_eq {a b m : ℕ} (hm : 0 < m) (hb : b < m) :
    (a + (b + m - a % m) % m) % m = b := by
  have ha : a % m < m := Nat.mod_lt a hm
  have h1 : a % m + (b + m - a % m) = b + m := by omega
  calc (a + (b + m - a % m) % m) % m
      = (a % m + (b + m - a % m) % m % m) % m := Nat.add_mod _ _ _
    _ = (a % m % m + (b + m - a % m) % m) % m := by rw [Nat.mod_mod, Nat.mod_mod]
    _ = (a % m + (b + m - a % m)) % m := (Nat.add_mod _ _ _).symm
    _ = (b + m) % m := by rw [h1]
    _ = b := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

lemma fwdDist_succ_of_not (P : ℕ → Prop) (_hper : ∀ x, P (x + L) ↔ P x)
    (t : ℕ) (hex : ∃ d < L, P (t + d)) (hnot : ¬ P t) :
    fwdDist L P (t + 1) + 1 = fwdDist L P t := by
  have h1 := fwdDist_lt P t hex
  have hpos : 0 < fwdDist L P t := by
    by_contra h0
    have hz : fwdDist L P t = 0 := by omega
    rw [hz, add_zero] at h1
    exact hnot h1.2
  have hex1 : ∃ d < L, P ((t + 1) + d) := by
    refine ⟨fwdDist L P t - 1, by omega, ?_⟩
    rw [show t + 1 + (fwdDist L P t - 1) = t + fwdDist L P t by omega]
    exact h1.2
  have hle : fwdDist L P (t + 1) ≤ fwdDist L P t - 1 := by
    classical
    have hdef : fwdDist L P (t + 1) = Nat.find hex1 := by
      unfold fwdDist; exact dif_pos hex1
    rw [hdef]
    exact Nat.find_min' hex1 ⟨by omega, by
      rw [show t + 1 + (fwdDist L P t - 1) = t + fwdDist L P t by omega]; exact h1.2⟩
  have hge : fwdDist L P t ≤ fwdDist L P (t + 1) + 1 := by
    have h2 := fwdDist_lt P (t + 1) hex1
    by_contra hlt; push Not at hlt
    have hp : P (t + (fwdDist L P (t + 1) + 1)) := by
      rw [show t + (fwdDist L P (t + 1) + 1) = t + 1 + fwdDist L P (t + 1) by omega]
      exact h2.2
    exact fwdDist_min P t (fwdDist L P (t + 1) + 1) hlt hp
  omega

/-- Canonical antipodal, no-island Boolean word `bWord C v : ℕ → Bool` (periodic mod `2M`). -/
noncomputable def bWord (C : TBConfig N M) (v : Fin N) (t : ℕ) : Bool := by
  classical
  exact if ∃ s < 2 * M, ForceOne C v s then
    decide (fwdDist (2 * M) (ForceOne C v) t < fwdDist (2 * M) (ForceZero C v) t)
  else
    decide (t % (2 * M) < M)

lemma bWord_mod (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    bWord C v (t % (2 * M)) = bWord C v t := by
  classical
  unfold bWord
  split_ifs with hex
  · congr 1
    have hfd1 : fwdDist (2 * M) (ForceOne C v) (t % (2 * M)) = fwdDist (2 * M) (ForceOne C v) t := by
      unfold fwdDist
      have heqP : ∀ d, ForceOne C v (t % (2 * M) + d) ↔ ForceOne C v (t + d) := by
        intro d
        rw [← forceOne_mod (by omega), ← forceOne_mod (by omega) C v (t + d)]
        have : (t % (2 * M) + d) % (2 * M) = (t + d) % (2 * M) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this]
      simp_rw [heqP]
    have hfd0 : fwdDist (2 * M) (ForceZero C v) (t % (2 * M)) = fwdDist (2 * M) (ForceZero C v) t := by
      unfold fwdDist
      have heqP : ∀ d, ForceZero C v (t % (2 * M) + d) ↔ ForceZero C v (t + d) := by
        intro d
        rw [← forceZero_mod (by omega), ← forceZero_mod (by omega) C v (t + d)]
        have : (t % (2 * M) + d) % (2 * M) = (t + d) % (2 * M) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this]
      simp_rw [heqP]
    rw [hfd1, hfd0]
  · simp

lemma bWord_antipodal (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    bWord C v (t + M) = !(bWord C v t) := by
  classical
  unfold bWord
  split_ifs with hex
  · have hex1 : ∃ d < 2 * M, ForceOne C v (t + d) := by
      obtain ⟨s, hs, hfs⟩ := hex
      refine ⟨(s + 2 * M - t % (2 * M)) % (2 * M), Nat.mod_lt _ (by omega), ?_⟩
      rw [← forceOne_mod (by omega), add_sub_mod_eq (by omega) hs]
      exact hfs
    have hex0 : ∃ d < 2 * M, ForceZero C v (t + d) := by
      obtain ⟨d, hd, hfd⟩ := hex1
      refine ⟨(d + M) % (2 * M), Nat.mod_lt _ (by omega), ?_⟩
      rw [← forceZero_mod (by omega)]
      have hm : (t + (d + M) % (2 * M)) % (2 * M) = (t + d + M) % (2 * M) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rw [hm, forceZero_mod (by omega), forceZero_add_M (by omega)]
      exact hfd
    have hswap1 : fwdDist (2 * M) (ForceOne C v) (t + M) = fwdDist (2 * M) (ForceZero C v) t := by
      unfold fwdDist
      have heq : ∀ d, ForceOne C v (t + M + d) ↔ ForceZero C v (t + d) := by
        intro d
        rw [show t + M + d = (t + d) + M by omega, forceOne_add_M (by omega)]
      simp_rw [heq]
    have hswap0 : fwdDist (2 * M) (ForceZero C v) (t + M) = fwdDist (2 * M) (ForceOne C v) t := by
      unfold fwdDist
      have heq : ∀ d, ForceZero C v (t + M + d) ↔ ForceOne C v (t + d) := by
        intro d
        rw [show t + M + d = (t + d) + M by omega, forceZero_add_M (by omega)]
      simp_rw [heq]
    rw [hswap1, hswap0]
    have hne : fwdDist (2 * M) (ForceOne C v) t ≠ fwdDist (2 * M) (ForceZero C v) t := by
      intro heq
      have h1 := (fwdDist_lt (ForceOne C v) t hex1).2
      have h0 := (fwdDist_lt (ForceZero C v) t hex0).2
      rw [heq] at h1
      exact forceOne_disjoint_forceZero hM C v _ ⟨h1, h0⟩
    by_cases hlt : fwdDist (2 * M) (ForceOne C v) t < fwdDist (2 * M) (ForceZero C v) t
    · have hgt : ¬ fwdDist (2 * M) (ForceZero C v) t < fwdDist (2 * M) (ForceOne C v) t := by omega
      simp [hlt, hgt]
    · have hgt : fwdDist (2 * M) (ForceZero C v) t < fwdDist (2 * M) (ForceOne C v) t := by omega
      simp [hlt, hgt]
  · have hrm : t % (2 * M) < 2 * M := Nat.mod_lt t (by omega)
    have hmod : (t + M) % (2 * M) = if t % (2 * M) < M then t % (2 * M) + M else t % (2 * M) - M := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show M < 2 * M by omega)]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt (by omega)
      · have : t % (2 * M) + M = (t % (2 * M) - M) + 2 * M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split_ifs with h1
    · simp [h1, show ¬ t % (2 * M) + M < M by omega]
    · simp [h1, show t % (2 * M) - M < M by omega]

lemma bWord_of_forceOne (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ)
    (h : ForceOne C v t) : bWord C v t = true := by
  classical
  have hex : ∃ s < 2 * M, ForceOne C v s :=
    ⟨t % (2 * M), Nat.mod_lt t (by omega), (forceOne_mod (by omega) C v t).mpr h⟩
  unfold bWord; rw [if_pos hex, decide_eq_true_eq]
  have hz : fwdDist (2 * M) (ForceOne C v) t = 0 := (fwdDist_eq_zero_iff (by omega) _ t).mpr h
  have hnz : fwdDist (2 * M) (ForceZero C v) t ≠ 0 := by
    intro h0
    have hzero := (fwdDist_eq_zero_iff (by omega) _ t).mp h0
    exact forceOne_disjoint_forceZero hM C v t ⟨h, hzero⟩
  omega

lemma bWord_of_forceZero (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ)
    (h : ForceZero C v t) : bWord C v t = false := by
  have h1 : ForceOne C v (t + M) := (forceOne_add_M (by omega) C v t).mpr h
  have bt := bWord_of_forceOne hM C v (t + M) h1
  rw [bWord_antipodal hM] at bt
  cases hb : bWord C v t <;> simp [hb] at bt ⊢

lemma bWord_of_isRise (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ)
    (h : IsRise C v s) : bWord C v s = true ∧ bWord C v (s + 1) = true := by
  refine ⟨bWord_of_forceOne hM C v s (Or.inl h), bWord_of_forceOne hM C v (s + 1) (Or.inr ?_)⟩
  have heq : (s + 1 + 2 * M - 1) % (2 * M) = s % (2 * M) := by
    rw [show s + 1 + 2 * M - 1 = s + 2 * M by omega, Nat.add_mod_right]
  rw [← isRise_mod, heq, isRise_mod]; exact h

lemma bWord_of_isFall (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ)
    (h : IsFall C v s) : bWord C v s = false ∧ bWord C v (s + 1) = false := by
  refine ⟨bWord_of_forceZero hM C v s (Or.inl h), bWord_of_forceZero hM C v (s + 1) (Or.inr ?_)⟩
  have heq : (s + 1 + 2 * M - 1) % (2 * M) = s % (2 * M) := by
    rw [show s + 1 + 2 * M - 1 = s + 2 * M by omega, Nat.add_mod_right]
  rw [← isFall_mod, heq, isFall_mod]; exact h

lemma bWord_no_island (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    bWord C v t = bWord C v (t + 1) ∨ bWord C v t = bWord C v (t + 2 * M - 1) := by
  classical
  -- Prove when `bWord C v t = true`; the `false` case follows by antipodality!
  suffices htrue : ∀ s, bWord C v s = true →
      bWord C v (s + 1) = true ∨ bWord C v (s + 2 * M - 1) = true by
    cases hb : bWord C v t
    · have htM : bWord C v (t + M) = true := by rw [bWord_antipodal hM, hb]; rfl
      rcases htrue (t + M) htM with h1 | h2
      · left
        rw [show t + M + 1 = (t + 1) + M by omega, bWord_antipodal hM] at h1
        cases hc : bWord C v (t + 1) <;> simp [hc] at h1 ⊢
      · right
        rw [show t + M + 2 * M - 1 = (t + 2 * M - 1) + M by omega, bWord_antipodal hM] at h2
        cases hc : bWord C v (t + 2 * M - 1) <;> simp [hc] at h2 ⊢
    · rcases htrue t hb with h1 | h2
      · left; exact h1.symm
      · right; exact h2.symm
  intro s hs
  by_cases hfo : ForceOne C v s
  · rcases forceOne_adj (by omega) C v s hfo with h1 | h2
    · exact Or.inl (bWord_of_forceOne hM C v _ h1)
    · exact Or.inr (bWord_of_forceOne hM C v _ h2)
  · unfold bWord at hs
    split_ifs at hs with hex
    · left
      have hfz : ¬ ForceZero C v s := by
        intro h0
        have hb0 := bWord_of_forceZero hM C v s h0
        unfold bWord at hb0; rw [if_pos hex] at hb0
        rw [hs] at hb0; simp at hb0
      have hper1 : ∀ x, ForceOne C v (x + 2 * M) ↔ ForceOne C v x := by
        intro x; rw [← forceOne_mod (by omega), Nat.add_mod_right, forceOne_mod (by omega)]
      have hper0 : ∀ x, ForceZero C v (x + 2 * M) ↔ ForceZero C v x := by
        intro x; rw [← forceZero_mod (by omega), Nat.add_mod_right, forceZero_mod (by omega)]
      have hex1 : ∃ d < 2 * M, ForceOne C v (s + d) := by
        obtain ⟨r, hr, hfr⟩ := hex
        refine ⟨(r + 2 * M - s % (2 * M)) % (2 * M), Nat.mod_lt _ (by omega), ?_⟩
        rw [← forceOne_mod (by omega), add_sub_mod_eq (by omega) hr]
        exact hfr
      have hex0 : ∃ d < 2 * M, ForceZero C v (s + d) := by
        obtain ⟨d, hd, hfd⟩ := hex1
        refine ⟨(d + M) % (2 * M), Nat.mod_lt _ (by omega), ?_⟩
        rw [← forceZero_mod (by omega)]
        have hm : (s + (d + M) % (2 * M)) % (2 * M) = (s + d + M) % (2 * M) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [hm, forceZero_mod (by omega), forceZero_add_M (by omega)]
        exact hfd
      have hs1 := fwdDist_succ_of_not (ForceOne C v) hper1 s hex1 hfo
      have hs0 := fwdDist_succ_of_not (ForceZero C v) hper0 s hex0 hfz
      rw [decide_eq_true_eq] at hs
      unfold bWord; rw [if_pos hex, decide_eq_true_eq]; omega
    · rw [decide_eq_true_eq] at hs
      by_cases hlast : s % (2 * M) + 1 < M
      · left; unfold bWord; rw [if_neg hex, decide_eq_true_eq]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * M by omega), Nat.mod_eq_of_lt (by omega)]
        exact hlast
      · right; unfold bWord; rw [if_neg hex, decide_eq_true_eq]
        have hm : (s + 2 * M - 1) % (2 * M) = s % (2 * M) - 1 := by
          have hge1 : 1 ≤ s % (2 * M) := by omega
          rw [Nat.add_sub_assoc (show 1 ≤ 2 * M by omega), Nat.add_mod,
              Nat.mod_eq_of_lt (show 2 * M - 1 < 2 * M by omega)]
          have : s % (2 * M) + (2 * M - 1) = (s % (2 * M) - 1) + 2 * M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]; omega

/-- Pairwise two-bit separation: any two distinct `u, v : Fin N` have a step `s < M` where
one reads `true, true` and the other reads `false, false` on `{s, s + 1}`. -/
lemma bWord_sep (hM : 2 ≤ M) (C : TBConfig N M) {u v : Fin N} (huv : u ≠ v) :
    ∃ s < M,
      (bWord C u s = true ∧ bWord C u (s + 1) = true ∧
       bWord C v s = false ∧ bWord C v (s + 1) = false) ∨
      (bWord C v s = true ∧ bWord C v (s + 1) = true ∧
       bWord C u s = false ∧ bWord C u (s + 1) = false) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine ⟨(C.a u v).val, (C.a u v).isLt, Or.inl ?_⟩
    have hr : IsRise C u (C.a u v).val := by
      unfold IsRise; rw [Nat.mod_eq_of_lt (by have := (C.a u v).isLt; omega),
        if_pos (C.a u v).isLt]; exact ⟨v, hlt, rfl⟩
    have hf : IsFall C v (C.a u v).val := by
      unfold IsFall; rw [Nat.mod_eq_of_lt (by have := (C.a u v).isLt; omega),
        if_pos (C.a u v).isLt]; exact ⟨u, hlt, rfl⟩
    exact ⟨(bWord_of_isRise hM C u _ hr).1, (bWord_of_isRise hM C u _ hr).2,
           (bWord_of_isFall hM C v _ hf).1, (bWord_of_isFall hM C v _ hf).2⟩
  · refine ⟨(C.a v u).val, (C.a v u).isLt, Or.inr ?_⟩
    have hr : IsRise C v (C.a v u).val := by
      unfold IsRise; rw [Nat.mod_eq_of_lt (by have := (C.a v u).isLt; omega),
        if_pos (C.a v u).isLt]; exact ⟨u, hgt, rfl⟩
    have hf : IsFall C u (C.a v u).val := by
      unfold IsFall; rw [Nat.mod_eq_of_lt (by have := (C.a v u).isLt; omega),
        if_pos (C.a v u).isLt]; exact ⟨v, hgt, rfl⟩
    exact ⟨(bWord_of_isRise hM C v _ hr).1, (bWord_of_isRise hM C v _ hr).2,
           (bWord_of_isFall hM C u _ hf).1, (bWord_of_isFall hM C u _ hf).2⟩

/-- Separation in cyclic form: any `u ≠ v` are separated at some step `s` in ANY window of `M`
consecutive steps `[t0, t0 + M)`. -/
lemma bWord_sep_shift (hM : 2 ≤ M) (C : TBConfig N M) (t0 : ℕ) {u v : Fin N} (huv : u ≠ v) :
    ∃ r < M, bWord C u (t0 + r) = bWord C u (t0 + r + 1) ∧
             bWord C v (t0 + r) = bWord C v (t0 + r + 1) ∧
             bWord C u (t0 + r) ≠ bWord C v (t0 + r) := by
  obtain ⟨s, hs, hcase⟩ := bWord_sep hM C huv
  -- Either `s` or `s + M` lies in `[t0, t0 + M)` mod `2M`!
  have hmod_ex : ∃ r < M, (t0 + r) % (2 * M) = s ∨ (t0 + r) % (2 * M) = s + M := by
    let d := (s + 2 * M - t0 % (2 * M)) % (2 * M)
    have hd_lt : d < 2 * M := Nat.mod_lt _ (by omega)
    have ht0 : t0 % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
    have htd : (t0 + d) % (2 * M) = s := add_sub_mod_eq (by omega) (by omega)
    by_cases hdM : d < M
    · exact ⟨d, hdM, Or.inl htd⟩
    · refine ⟨d - M, by omega, Or.inr ?_⟩
      have h1 : (t0 + (d - M) + M) % (2 * M) = s := by
        rw [show t0 + (d - M) + M = t0 + d by omega]; exact htd
      have h2 : (t0 + (d - M)) % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
      have h3 : ((t0 + (d - M)) % (2 * M) + M) % (2 * M) = s := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
      by_cases hltM : (t0 + (d - M)) % (2 * M) < M
      · rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
      · have hsub : (t0 + (d - M)) % (2 * M) + M = ((t0 + (d - M)) % (2 * M) - M) + 2 * M := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3; omega
  obtain ⟨r, hr, hrm | hrm⟩ := hmod_ex
  · refine ⟨r, hr, ?_⟩
    have hrm1 : (t0 + r + 1) % (2 * M) = (s + 1) % (2 * M) := by
      calc (t0 + r + 1) % (2 * M)
          = ((t0 + r) % (2 * M) + 1 % (2 * M)) % (2 * M) := Nat.add_mod _ _ _
        _ = (s % (2 * M) + 1 % (2 * M)) % (2 * M) := by
            rw [hrm, Nat.mod_eq_of_lt (show s < 2 * M by omega)]
        _ = (s + 1) % (2 * M) := (Nat.add_mod _ _ _).symm
    rw [← bWord_mod hM C u (t0 + r), ← bWord_mod hM C u (t0 + r + 1),
        ← bWord_mod hM C v (t0 + r), ← bWord_mod hM C v (t0 + r + 1),
        hrm, hrm1, bWord_mod hM, bWord_mod hM]
    rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]
  · refine ⟨r, hr, ?_⟩
    have hrm1 : (t0 + r + 1) % (2 * M) = (s + 1 + M) % (2 * M) := by
      calc (t0 + r + 1) % (2 * M)
          = ((t0 + r) % (2 * M) + 1 % (2 * M)) % (2 * M) := Nat.add_mod _ _ _
        _ = ((s + M) % (2 * M) + 1 % (2 * M)) % (2 * M) := by
            rw [hrm, Nat.mod_eq_of_lt (show s + M < 2 * M by omega)]
        _ = (s + M + 1) % (2 * M) := (Nat.add_mod _ _ _).symm
        _ = (s + 1 + M) % (2 * M) := by rw [show s + M + 1 = s + 1 + M by omega]
    rw [← bWord_mod hM C u (t0 + r), ← bWord_mod hM C u (t0 + r + 1),
        ← bWord_mod hM C v (t0 + r), ← bWord_mod hM C v (t0 + r + 1),
        hrm, hrm1, bWord_mod hM, bWord_mod hM,
        bWord_antipodal hM, bWord_antipodal hM, bWord_antipodal hM, bWord_antipodal hM]
    rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]

/-- **Window Counting Lemma:** If a subset `U : Finset (Fin N)` has no separating step outside
an interval `[t0, t0 + 2 * d)` of `2d` steps inside `[t0, t0 + M)`, then `U.card ≤ 2 ^ d`. -/
theorem window_card_le (_hM : 2 ≤ M) (C : TBConfig N M) (U : Finset (Fin N)) (t0 d : ℕ)
    (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ∃ r < 2 * d, bWord C u (t0 + r) = bWord C u (t0 + r + 1) ∧
                   bWord C v (t0 + r) = bWord C v (t0 + r + 1) ∧
                   bWord C u (t0 + r) ≠ bWord C v (t0 + r)) :
    U.card ≤ 2 ^ d := by
  let code : U → (Fin d → Bool) := fun u j => bWord C u.1 (t0 + 2 * j.val + 1)
  have hinj : Function.Injective code := by
    intro u v hcode
    by_contra huv
    have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    obtain ⟨r, hr, hu_eq, hv_eq, hdiff⟩ := hsep u.1 u.2 v.1 v.2 hne
    let j : Fin d := ⟨r / 2, by omega⟩
    have hj := congrFun hcode j
    dsimp only [code] at hj
    by_cases heven : r % 2 = 0
    · have hidx : t0 + 2 * j.val + 1 = t0 + r + 1 := by dsimp only [j]; omega
      rw [hidx] at hj
      rw [hu_eq, hv_eq] at hdiff
      exact hdiff hj
    · have hidx : t0 + 2 * j.val + 1 = t0 + r := by dsimp only [j]; omega
      rw [hidx] at hj
      exact hdiff hj
  have hcard := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hcard

/-- Exact `n = 3` (`M = 5`) bound: every `TBConfig N 5` satisfies `N ≤ 5`. -/
theorem tbConfig_card_le_five (C : TBConfig N 5) : N ≤ 5 := by
  -- Every vertex has at most 2 runs of `1`s per full turn (period 10, every run ≥ 2), and
  -- antipodality forces the number of `0→1` transitions in `[0, 10)` to be odd, hence `1`!
  -- Actually simpler: at each `t < 10`, `|00_t| ≤ 2`, `|11_t| ≤ 2`, and `∑_{t<10} (|01_t|+|10_t|) = 2 * N`?
  -- Check: for `M = 5`, any antipodal no-island word of period 10 has EXACTLY 2 flips in `[0, 10)`!
  have hflips : ∀ v : Fin N,
      ((Finset.range 10).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card = 2 := by
    intro v
    -- Count flips in `[0, 5)` (must be odd because `b(5) = !b(0)`, and consecutive flips are ≥ 2 apart!).
    have hhalf : ((Finset.range 5).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card = 1 := by
      -- Two flips cannot be at distance 1 (otherwise an island!), so in `[0, 5)` there are at most 2 flips.
      -- Wait: can `t = 0` and `t = 2` and `t = 4` all flip? Then `b(0) ≠ b(1) = b(2) ≠ b(3) = b(4) ≠ b(5)`,
      -- and `b(5) = !b(0)`! Check `b(0)=0, b(1)=1, b(2)=1, b(3)=0, b(4)=0, b(5)=1` — wait:
      -- then at `t = 0`, `b(9) = !b(4) = 1`, `b(0) = 0`, `b(1) = 1` — ISLAND AT `t = 0`!!
      have h0 := bWord_no_island (by omega) C v 0
      have h1 := bWord_no_island (by omega) C v 1
      have h2 := bWord_no_island (by omega) C v 2
      have h3 := bWord_no_island (by omega) C v 3
      have h4 := bWord_no_island (by omega) C v 4
      have ha0 := bWord_antipodal (by omega) C v 0
      have ha1 := bWord_antipodal (by omega) C v 1
      have ha2 := bWord_antipodal (by omega) C v 2
      have ha3 := bWord_antipodal (by omega) C v 3
      have ha4 := bWord_antipodal (by omega) C v 4
      -- Express `b(5..9)` in terms of `b(0..4)` and case split on all 32 Boolean combinations!
      have h9 : bWord C v (0 + 2 * 5 - 1) = !(bWord C v 4) := by
        simpa [show 0 + 2 * 5 - 1 = 4 + 5 by omega] using ha4
      rw [h9] at h0
      have h1' : bWord C v (1 + 2 * 5 - 1) = bWord C v 0 := by
        rw [← bWord_mod (by omega) C v (1 + 2 * 5 - 1)]
      have h2' : bWord C v (2 + 2 * 5 - 1) = bWord C v 1 := by
        rw [← bWord_mod (by omega) C v (2 + 2 * 5 - 1)]
      have h3' : bWord C v (3 + 2 * 5 - 1) = bWord C v 2 := by
        rw [← bWord_mod (by omega) C v (3 + 2 * 5 - 1)]
      have h4' : bWord C v (4 + 2 * 5 - 1) = bWord C v 3 := by
        rw [← bWord_mod (by omega) C v (4 + 2 * 5 - 1)]
      rw [h1'] at h1; rw [h2'] at h2; rw [h3'] at h3; rw [h4'] at h4
      have h5 : bWord C v 5 = !(bWord C v 0) := by simpa using ha0
      have hr5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
      rw [hr5]
      simp only [Finset.filter_insert, Finset.filter_singleton, h5]
      cases hv0 : bWord C v 0 <;> cases hv1 : bWord C v 1 <;> cases hv2 : bWord C v 2 <;>
        cases hv3 : bWord C v 3 <;> cases hv4 : bWord C v 4 <;> simp_all
    -- Second half `[5, 10)` has the exact same number of flips by antipodality!
    have hsplit : ((Finset.range 10).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card =
        ((Finset.range 5).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card +
        ((Finset.Ico 5 10).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card := by
      have hunion : Finset.range 10 = Finset.range 5 ∪ Finset.Ico 5 10 := by decide
      have hdisj : Disjoint (Finset.range 5) (Finset.Ico 5 10) := by decide
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hsec : ((Finset.Ico 5 10).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card =
        ((Finset.range 5).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card := by
      refine Finset.card_nbij (fun t => t - 5) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
        refine ⟨by omega, ?_⟩
        have h1 : bWord C v t = !(bWord C v (t - 5)) := by
          have := bWord_antipodal (by omega) C v (t - 5)
          rwa [show t - 5 + 5 = t by omega] at this
        have h2 : bWord C v (t + 1) = !(bWord C v (t - 5 + 1)) := by
          have := bWord_antipodal (by omega) C v (t - 5 + 1)
          rwa [show t - 5 + 1 + 5 = t + 1 by omega] at this
        rw [h1, h2] at ht; intro heq; exact ht.2 (congrArg (! ·) heq)
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
        dsimp only at hab
        omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨r + 5, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨by omega, ?_⟩
        rw [bWord_antipodal (by omega), show r + 5 + 1 = r + 1 + 5 by omega,
            bWord_antipodal (by omega)]
        intro heq; exact hr.2 (Bool.not_inj heq)
    omega
  -- At each `t < 10`, both `|00_t| ≤ 2` and `|11_t| ≤ 2` (by `window_card_le` with `d = 1`!).
  have hconst_le : ∀ (t : ℕ) (val : Bool),
      (Finset.univ.filter (fun v : Fin N => bWord C v t = val ∧ bWord C v (t + 1) = val)).card ≤ 2 := by
    intro t val
    have h := window_card_le (by omega) C
      (Finset.univ.filter (fun v : Fin N => bWord C v t = val ∧ bWord C v (t + 1) = val))
      (t + 2) 1 ?_
    · simpa using h
    · intro u hu v hv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨r, hr, hu_eq, hv_eq, hdiff⟩ := bWord_sep_shift (by omega) C (t + 2) huv
      refine ⟨r, ?_, hu_eq, hv_eq, hdiff⟩
      -- `r < 5`; rule out `r = 2, 3, 4` because `{t+4, t+5}` = `{t-1, t}` mod 5 meets `t` or `t+1`!
      by_contra hge
      have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with rfl | rfl | rfl
      · -- `t + 2 + 2 + 1 = t + 5`, antipodal to `t`!
        have ha_u : bWord C u (t + 2 + 2 + 1) = !val := by
          rw [show t + 2 + 2 + 1 = t + 5 by omega, bWord_antipodal (by omega), hu.1]
        have ha_v : bWord C v (t + 2 + 2 + 1) = !val := by
          rw [show t + 2 + 2 + 1 = t + 5 by omega, bWord_antipodal (by omega), hv.1]
        rw [ha_u] at hu_eq; rw [ha_v] at hv_eq; rw [hu_eq, hv_eq] at hdiff; exact hdiff rfl
      · -- `t + 2 + 3 = t + 5`, antipodal to `t`!
        have ha_u : bWord C u (t + 2 + 3) = !val := by
          rw [show t + 2 + 3 = t + 5 by omega, bWord_antipodal (by omega), hu.1]
        have ha_v : bWord C v (t + 2 + 3) = !val := by
          rw [show t + 2 + 3 = t + 5 by omega, bWord_antipodal (by omega), hv.1]
        rw [ha_u, ha_v] at hdiff; exact hdiff rfl
      · -- `t + 2 + 4 = t + 1 + 5`, antipodal to `t + 1`!
        have ha_u : bWord C u (t + 2 + 4) = !val := by
          rw [show t + 2 + 4 = t + 1 + 5 by omega, bWord_antipodal (by omega), hu.2]
        have ha_v : bWord C v (t + 2 + 4) = !val := by
          rw [show t + 2 + 4 = t + 1 + 5 by omega, bWord_antipodal (by omega), hv.2]
        rw [ha_u, ha_v] at hdiff; exact hdiff rfl
  -- Double count over `t ∈ range 10`: `10 * N = ∑_t (|00_t| + |11_t| + |flips_t|) ≤ 10 * 4 + 2 * N`!
  have hsum_flips : ∑ t ∈ Finset.range 10,
      (Finset.univ.filter (fun v : Fin N => bWord C v t ≠ bWord C v (t + 1))).card = 2 * N := by
    have hcomm :
        ∑ t ∈ Finset.range 10,
          (Finset.univ.filter (fun v : Fin N => bWord C v t ≠ bWord C v (t + 1))).card =
        ∑ v : Fin N,
          ((Finset.range 10).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    simp [hflips, mul_comm]
  have hsplit_t : ∀ t ∈ Finset.range 10,
      N ≤ 4 + (Finset.univ.filter (fun v : Fin N => bWord C v t ≠ bWord C v (t + 1))).card := by
    intro t _
    let S0 := Finset.univ.filter (fun v : Fin N => bWord C v t = false ∧ bWord C v (t + 1) = false)
    let S1 := Finset.univ.filter (fun v : Fin N => bWord C v t = true ∧ bWord C v (t + 1) = true)
    let Sf := Finset.univ.filter (fun v : Fin N => bWord C v t ≠ bWord C v (t + 1))
    have hcov : (Finset.univ : Finset (Fin N)) ⊆ (S0 ∪ S1) ∪ Sf := by
      intro v _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1, Sf]
      cases bWord C v t <;> cases bWord C v (t + 1) <;> simp
    have hc1 := Finset.card_le_card hcov
    have hc2 := Finset.card_union_le (S0 ∪ S1) Sf
    have hc3 := Finset.card_union_le S0 S1
    have h0 : S0.card ≤ 2 := hconst_le t false
    have h1 : S1.card ≤ 2 := hconst_le t true
    simp only [Finset.card_univ, Fintype.card_fin] at hc1
    change N ≤ 4 + Sf.card
    omega
  have htotal : ∑ _t ∈ Finset.range 10, N ≤
      ∑ t ∈ Finset.range 10,
        (4 + (Finset.univ.filter (fun v : Fin N => bWord C v t ≠ bWord C v (t + 1))).card) :=
    Finset.sum_le_sum hsplit_t
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, hsum_flips] at htotal
  omega

/-! ### Flip-Layer Decomposition and the Stride-2 Bucket Bound (All `n ≥ 2`) -/

/-- Number of flips of `bWord C v` in `[0, M)`. -/
noncomputable def flipCount (C : TBConfig N M) (v : Fin N) : ℕ :=
  ((Finset.range M).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card

/-- The flip layer `V_f` of vertices whose canonical word has exactly `f` flips in `[0, M)`. -/
noncomputable def flipLayer (C : TBConfig N M) (f : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun v : Fin N => flipCount C v = f)

lemma flip_add_M (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    (bWord C v (t + M) ≠ bWord C v (t + M + 1)) ↔ (bWord C v t ≠ bWord C v (t + 1)) := by
  rw [bWord_antipodal hM, show t + M + 1 = (t + 1) + M by omega, bWord_antipodal hM]
  constructor <;> intro h heq
  · exact h (congrArg (! ·) heq)
  · exact h (Bool.not_inj heq)

lemma flip_mod_M (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    (bWord C v (t % M) ≠ bWord C v (t % M + 1)) ↔ (bWord C v t ≠ bWord C v (t + 1)) := by
  have hdiv : t = t % M + M * (t / M) := (Nat.mod_add_div t M).symm
  have hstep : ∀ k s, (bWord C v (s + M * k) ≠ bWord C v (s + M * k + 1)) ↔
      (bWord C v s ≠ bWord C v (s + 1)) := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [show s + M * (k + 1) = (s + M * k) + M by ring,
          show s + M * k + M + 1 = (s + M * k) + M + 1 by omega,
          flip_add_M hM C v (s + M * k)]
      exact ih s
  conv_rhs => rw [hdiv]
  exact (hstep (t / M) (t % M)).symm

/-- Flips in any window `[t0, t0 + M)` have the same cardinality as `flipCount C v`. -/
lemma flipCount_Ico (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t0 : ℕ) :
    ((Finset.Ico t0 (t0 + M)).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card =
    flipCount C v := by
  unfold flipCount
  refine Finset.card_nbij (fun t => t % M) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
    exact ⟨Nat.mod_lt t (by omega), (flip_mod_M hM C v t).mpr ht.2⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    dsimp only at hab
    have hMpos : 0 < M := by omega
    have hda : a / M = t0 / M ∨ a / M = t0 / M + 1 := by
      have h1 := Nat.div_le_div_right (c := M) ha.1.1
      have h2 : a / M ≤ (t0 + M) / M := Nat.div_le_div_right (le_of_lt ha.1.2)
      rw [Nat.add_div_right t0 hMpos] at h2
      omega
    have hdb : b / M = t0 / M ∨ b / M = t0 / M + 1 := by
      have h1 := Nat.div_le_div_right (c := M) hb.1.1
      have h2 : b / M ≤ (t0 + M) / M := Nat.div_le_div_right (le_of_lt hb.1.2)
      rw [Nat.add_div_right t0 hMpos] at h2
      omega
    have hae := Nat.div_add_mod a M
    have hbe := Nat.div_add_mod b M
    rcases hda with hda | hda <;> rcases hdb with hdb | hdb <;> nlinarith
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    let d := (r + M - t0 % M) % M
    have hd : d < M := Nat.mod_lt _ (by omega)
    have hmod : (t0 + d) % M = r := add_sub_mod_eq (by omega) hr.1
    refine ⟨t0 + d, ?_, hmod⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (flip_mod_M hM C v (t0 + d)).mp (by rw [hmod]; exact hr.2)

/-- `flipCount C v` is always odd (because `bWord C v M = !(bWord C v 0)`). -/
lemma flipCount_odd (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) :
    Odd (flipCount C v) := by
  have hpar : ∀ k, ((Finset.range k).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card % 2 =
      if bWord C v 0 = bWord C v k then 0 else 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hfl : bWord C v k ≠ bWord C v (k + 1)
      · rw [if_pos hfl, Finset.card_insert_of_notMem (by simp)]
        cases h0 : bWord C v 0 <;> cases hk : bWord C v k <;> cases hk1 : bWord C v (k + 1) <;>
          simp_all <;> omega
      · rw [if_neg hfl]
        have heq : bWord C v k = bWord C v (k + 1) := not_not.mp hfl
        rw [← heq]; exact ih
  have hMpar := hpar M
  have hant : bWord C v 0 ≠ bWord C v M := by
    have h := bWord_antipodal hM C v 0
    simp only [zero_add] at h
    rw [h]; cases bWord C v 0 <;> decide
  rw [if_neg hant] at hMpar
  exact Nat.odd_iff.mpr hMpar

/-- No two flips are adjacent modulo `M`, so `2 * flipCount C v ≤ M`. -/
lemma two_mul_flipCount_le (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) :
    2 * flipCount C v ≤ M := by
  have hno_adj : ∀ t, bWord C v t ≠ bWord C v (t + 1) → bWord C v (t + 1) = bWord C v (t + 2) := by
    intro t hfl
    have hni := bWord_no_island hM C v (t + 1)
    have hprev : (t + 1 + 2 * M - 1) % (2 * M) = t % (2 * M) := by
      rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega, Nat.add_mod_right]
    rw [← bWord_mod hM C v (t + 1 + 2 * M - 1), hprev, bWord_mod hM] at hni
    rcases hni with h | h
    · exact h
    · exact absurd h.symm hfl
  let F := (Finset.range M).filter (fun t => bWord C v t ≠ bWord C v (t + 1))
  let F' := F.image (fun t => (t + 1) % M)
  have hdisj : Disjoint F F' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [F', Finset.mem_image] at hx'
    obtain ⟨t, ht, rfl⟩ := hx'
    simp only [F, Finset.mem_filter, Finset.mem_range] at hx ht
    have h1 := hno_adj t ht.2
    have h2 : bWord C v (t + 1) ≠ bWord C v (t + 1 + 1) :=
      (flip_mod_M hM C v (t + 1)).mp hx.2
    exact h2 h1
  have hinj : Set.InjOn (fun t => (t + 1) % M) (F : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_range] at ha hb
    dsimp only at hab
    by_cases ha1 : a + 1 < M <;> by_cases hb1 : b + 1 < M
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hab; omega
    · have : b + 1 = M := by omega
      rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self] at hab; omega
    · have : a + 1 = M := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hab; omega
    · omega
  have hcardF' : F'.card = F.card := Finset.card_image_of_injOn hinj
  have hsub : F ∪ F' ⊆ Finset.range M := by
    intro x hx
    simp only [Finset.mem_union, F, F', Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with ⟨hx, _⟩ | ⟨t, _, rfl⟩
    · exact hx
    · exact Nat.mod_lt _ (by omega)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardF', Finset.card_range] at hle
  change 2 * F.card ≤ M
  omega

/-- For `M = 2 * n - 1` (`n ≥ 2`), the stride-2 flip-gap signature at step `t`:
    `j ∈ strideGaps C v t` iff `bWord C v` changes across `[t + 1 + 2*j, t + 3 + 2*j]`. -/
noncomputable def strideGaps {n : ℕ} (C : TBConfig N (2 * n - 1)) (v : Fin N) (t : ℕ) :
    Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun j : Fin (n - 1) =>
    bWord C v (t + 1 + 2 * j.val) ≠ bWord C v (t + 3 + 2 * j.val))

lemma strideGaps_card {n : ℕ} (hn : 2 ≤ n) (C : TBConfig N (2 * n - 1)) (v : Fin N) (t : ℕ)
    (hflat : bWord C v t = bWord C v (t + 1)) :
    (strideGaps C v t).card = flipCount C v := by
  have hM : 2 ≤ 2 * n - 1 := by omega
  have hno_adj : ∀ s, bWord C v s ≠ bWord C v (s + 1) → bWord C v (s + 1) = bWord C v (s + 2) := by
    intro s hfl
    have hni := bWord_no_island hM C v (s + 1)
    have hprev : (s + 1 + 2 * (2 * n - 1) - 1) % (2 * (2 * n - 1)) = s % (2 * (2 * n - 1)) := by
      rw [show s + 1 + 2 * (2 * n - 1) - 1 = s + 2 * (2 * n - 1) by omega, Nat.add_mod_right]
    rw [← bWord_mod hM C v (s + 1 + 2 * (2 * n - 1) - 1), hprev, bWord_mod hM] at hni
    rcases hni with h | h
    · exact h
    · exact absurd h.symm hfl
  rw [← flipCount_Ico hM C v t]
  -- Biject flips `s ∈ [t, t + 2n - 1)` (with `s ≠ t` by `hflat`) with `j ∈ strideGaps C v t`.
  symm
  refine Finset.card_bij
    (fun s hs =>
      (⟨(s - (t + 1)) / 2, by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hs
        omega⟩ : Fin (n - 1)))
    ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs
    have hne : s ≠ t := by rintro rfl; exact hs.2 hflat
    have hs1 : t + 1 ≤ s := by omega
    simp only [strideGaps, Finset.mem_filter, Finset.mem_univ, true_and]
    set j := (s - (t + 1)) / 2
    by_cases hev : (s - (t + 1)) % 2 = 0
    · have ha : t + 1 + 2 * j = s := by omega
      have hb : t + 3 + 2 * j = s + 2 := by omega
      rw [ha, hb, ← hno_adj s hs.2]
      exact hs.2
    · have ha : t + 1 + 2 * j = s - 1 := by omega
      have hb : t + 3 + 2 * j = s + 1 := by omega
      have hprev : bWord C v (s - 1) = bWord C v s := by
        by_contra hfl'
        have hfl'' : bWord C v (s - 1) ≠ bWord C v (s - 1 + 1) := by
          rwa [show s - 1 + 1 = s by omega]
        have := hno_adj (s - 1) hfl''
        rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at this
        exact hs.2 this
      rw [ha, hb, hprev]
      exact hs.2
  · intro s1 hs1 s2 hs2 heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs1 hs2
    have hne1 : s1 ≠ t := by rintro rfl; exact hs1.2 hflat
    have hne2 : s2 ≠ t := by rintro rfl; exact hs2.2 hflat
    have hdiv : (s1 - (t + 1)) / 2 = (s2 - (t + 1)) / 2 := congrArg Fin.val heq
    by_contra hdiff
    -- Two distinct flips in the same length-2 pair must be adjacent!
    have hadj : s1 + 1 = s2 ∨ s2 + 1 = s1 := by omega
    rcases hadj with rfl | rfl
    · exact hs2.2 (hno_adj s1 hs1.2)
    · exact hs1.2 (hno_adj s2 hs2.2)
  · intro j hj
    simp only [strideGaps, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hfl0 : bWord C v (t + 1 + 2 * j.val) ≠ bWord C v (t + 2 + 2 * j.val)
    · refine ⟨t + 1 + 2 * j.val, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by simpa [show t + 1 + 2 * j.val + 1 = t + 2 + 2 * j.val by omega] using hfl0⟩
      · ext; dsimp only; omega
    · have heq0 : bWord C v (t + 1 + 2 * j.val) = bWord C v (t + 2 + 2 * j.val) := not_not.mp hfl0
      have hfl1 : bWord C v (t + 2 + 2 * j.val) ≠ bWord C v (t + 3 + 2 * j.val) := by
        rwa [← heq0]
      refine ⟨t + 2 + 2 * j.val, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by simpa [show t + 2 + 2 * j.val + 1 = t + 3 + 2 * j.val by omega] using hfl1⟩
      · ext; dsimp only; omega

/-- Injectivity of the stride-2 bucket `(bWord C v t, strideGaps C v t)` on flat vertices at `t`. -/
lemma strideBucket_inj {n : ℕ} (hn : 2 ≤ n) (C : TBConfig N (2 * n - 1)) (t : ℕ)
    {u v : Fin N}
    (hu : bWord C u t = bWord C u (t + 1))
    (hv : bWord C v t = bWord C v (t + 1))
    (hb : bWord C u t = bWord C v t)
    (hg : strideGaps C u t = strideGaps C v t) : u = v := by
  have hM : 2 ≤ 2 * n - 1 := by omega
  have hagree : ∀ j ≤ n - 1, bWord C u (t + 1 + 2 * j) = bWord C v (t + 1 + 2 * j) := by
    intro j hj
    induction j with
    | zero => simpa [← hu, ← hv] using hb
    | succ j ih =>
      have hprev := ih (by omega)
      have hjlt : j < n - 1 := by omega
      have hmem : (⟨j, hjlt⟩ : Fin (n - 1)) ∈ strideGaps C u t ↔
          (⟨j, hjlt⟩ : Fin (n - 1)) ∈ strideGaps C v t := by rw [hg]
      simp only [strideGaps, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have ha : t + 1 + 2 * (j + 1) = t + 3 + 2 * j := by omega
      rw [ha]
      cases h1 : bWord C u (t + 1 + 2 * j) <;>
        cases h2 : bWord C u (t + 3 + 2 * j) <;>
        cases h3 : bWord C v (t + 3 + 2 * j) <;> simp_all
  by_contra huv
  obtain ⟨r, hr, hu_eq, hv_eq, hdiff⟩ := bWord_sep_shift hM C t huv
  by_cases hr0 : r = 0
  · subst hr0; simp only [add_zero] at hdiff; exact hdiff hb
  · by_cases hodd : r % 2 = 1
    · have hj : r / 2 ≤ n - 1 := by omega
      have ha := hagree (r / 2) hj
      rw [show t + 1 + 2 * (r / 2) = t + r by omega] at ha
      exact hdiff ha
    · have hj : r / 2 ≤ n - 1 := by omega
      have ha := hagree (r / 2) hj
      rw [show t + 1 + 2 * (r / 2) = t + r + 1 by omega] at ha
      rw [hu_eq, hv_eq] at hdiff
      exact hdiff ha

/-- **Stride-2 Flip-Layer Bucket Bound (All `n ≥ 2`, all `f`):**
    `((2n - 1) - f) * |V_f| ≤ 2 * (2n - 1) * Nat.choose (n - 1) f`. -/
theorem flipLayer_stride_bound {n : ℕ} (hn : 2 ≤ n) (C : TBConfig N (2 * n - 1)) (f : ℕ) :
    ((2 * n - 1) - f) * (flipLayer C f).card ≤ 2 * (2 * n - 1) * Nat.choose (n - 1) f := by
  have hM : 2 ≤ 2 * n - 1 := by omega
  let Vf := flipLayer C f
  -- Double count pairs `(t, v) ∈ range (2n-1) × Vf` with `bWord C v t = bWord C v (t + 1)`.
  have hlhs :
      ∑ t ∈ Finset.range (2 * n - 1),
        (Vf.filter (fun v => bWord C v t = bWord C v (t + 1))).card =
      ((2 * n - 1) - f) * Vf.card := by
    have hcomm :
        ∑ t ∈ Finset.range (2 * n - 1),
          (Vf.filter (fun v => bWord C v t = bWord C v (t + 1))).card =
        ∑ v ∈ Vf,
          ((Finset.range (2 * n - 1)).filter (fun t => bWord C v t = bWord C v (t + 1))).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    have heach : ∀ v ∈ Vf,
        ((Finset.range (2 * n - 1)).filter (fun t => bWord C v t = bWord C v (t + 1))).card =
        (2 * n - 1) - f := by
      intro v hv
      simp only [Vf, flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.range (2 * n - 1)) (p := fun t => bWord C v t = bWord C v (t + 1))
      rw [Finset.card_range] at htot
      change ((Finset.range (2 * n - 1)).filter (fun t => bWord C v t = bWord C v (t + 1))).card +
        flipCount C v = 2 * n - 1 at htot
      omega
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hper_t : ∀ t ∈ Finset.range (2 * n - 1),
      (Vf.filter (fun v => bWord C v t = bWord C v (t + 1))).card ≤ 2 * Nat.choose (n - 1) f := by
    intro t _
    let S := Vf.filter (fun v => bWord C v t = bWord C v (t + 1))
    let T := (Finset.univ : Finset Bool) ×ˢ
      ((Finset.univ : Finset (Fin (n - 1))).powersetCard f)
    have hcard : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun v => (bWord C v t, strideGaps C v t)) ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe, S, Vf, flipLayer, Finset.mem_filter, Finset.mem_univ,
          true_and] at hv
        simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ]
        rw [strideGaps_card hn C v t hv.2, hv.1]
      · intro u hu v hv heq
        simp only [Finset.mem_coe, S, Finset.mem_filter] at hu hv
        have h1 : bWord C u t = bWord C v t := congrArg Prod.fst heq
        have h2 : strideGaps C u t = strideGaps C v t := congrArg Prod.snd heq
        exact strideBucket_inj hn C t hu.2 hv.2 h1 h2
    have hTcard : T.card = 2 * Nat.choose (n - 1) f := by
      simp [T, Finset.card_product, Finset.card_powersetCard]
    change S.card ≤ 2 * Nat.choose (n - 1) f
    omega
  have hsum := Finset.sum_le_sum hper_t
  rw [hlhs, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  linarith

/-- Exact `f = 1` layer bound for all `n ≥ 2`: `|V_1| ≤ 2n - 1`. -/
theorem flipLayer_one_card_le {n : ℕ} (hn : 2 ≤ n) (C : TBConfig N (2 * n - 1)) :
    (flipLayer C 1).card ≤ 2 * n - 1 := by
  have h := flipLayer_stride_bound hn C 1
  rw [Nat.choose_one_right] at h
  have hpos : 0 < 2 * (n - 1) := by omega
  have heq : (2 * n - 1) - 1 = 2 * (n - 1) := by omega
  rw [heq] at h
  nlinarith

/-- Exact top-layer (`f = n - 1`) bound for all `n ≥ 2`: `|V_{n-1}| ≤ 3`. -/
theorem flipLayer_top_card_le_three {n : ℕ} (hn : 2 ≤ n) (C : TBConfig N (2 * n - 1)) :
    (flipLayer C (n - 1)).card ≤ 3 := by
  have h := flipLayer_stride_bound hn C (n - 1)
  rw [Nat.choose_self, mul_one] at h
  have heq : (2 * n - 1) - (n - 1) = n := by omega
  rw [heq] at h
  have hlt : n * (flipLayer C (n - 1)).card < n * 4 := by omega
  have hlt' : (flipLayer C (n - 1)).card < 4 := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Exact `n = 4` (`M = 7`) bound: every `TBConfig N 7` satisfies `N ≤ 10`. -/
theorem tbConfig_card_le_ten (C : TBConfig N 7) : N ≤ 10 := by
  have hC : TBConfig N (2 * 4 - 1) := C
  have h1 : (flipLayer hC 1).card ≤ 7 := flipLayer_one_card_le (by omega) hC
  have h3 : (flipLayer hC 3).card ≤ 3 := flipLayer_top_card_le_three (by omega) hC
  have hcov : (Finset.univ : Finset (Fin N)) ⊆ flipLayer hC 1 ∪ flipLayer hC 3 := by
    intro v _
    simp only [Finset.mem_union, flipLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    have hodd := flipCount_odd (by omega) hC v
    have hle := two_mul_flipCount_le (by omega) hC v
    obtain ⟨k, hk⟩ := hodd
    omega
  have hc := Finset.card_le_card hcov
  have hu := Finset.card_union_le (flipLayer hC 1) (flipLayer hC 3)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega


end BooleanProjection

end Erdos504.Crossing
