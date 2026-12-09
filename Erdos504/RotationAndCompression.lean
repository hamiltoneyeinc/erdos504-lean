import Erdos504.BooleanProjection
import Erdos504.TransversalReduction

/-!
# Cyclic `TBConfig` Rotation, `bWord` Equivariance, and `C1` (`B_s` Gap-2 Compression) (`B3`)

This module proves two foundational structural theorems for all `N` and `M`:

1. **Cyclic Rotation & `bWord` Equivariance** (`TBConfig.rotateOne`, `TBConfig.rotate`):
   - For every `M ≥ 2` and `C : TBConfig N M`, reversing label-`0` pairs and subtracting `1`
     modulo `M` produces a valid `TBConfig N M` (`C.rotateOne hM`) together with a vertex
     reindexing `rotEquiv C : Fin N ≃ Fin N` such that for all `N ≥ 2` (and all `t : ℕ`),
     `bWord (C.rotateOne hM) (rotEquiv C v) t = bWord C v (t + 1)`.
   - Iterating `c` times yields `C.rotate hM c : TBConfig N M` and `rotEquivIter hM C c : Fin N ≃ Fin N`
     with `bWord (C.rotate hM c) (rotEquivIter hM C c v) t = bWord C v (t + c)`.
   - Corollary (`TBConfig.card_le_two_pow_add_rotated_transversal`): combining rotation with
     `TransversalReduction.lean:32` (`card_le_two_pow_add_transversal`), a 3-chain transversal at
     *any* rotated cut `c` gives `N ≤ 2 ^ (n - 1) + T.card`.

2. **`C1` (`B_s` Gap-2 Compression, all `M ≥ 7`, all `s : ℕ`):**
   - Define `bWindow C s := Finset.univ.filter (fun v => bWord C v s ≠ bWord C v (s + 2))`.
   - At window `s = 2`, the explicit shift `y(e) = if a(e) ≤ 2 then a(e) else a(e) - 2` maps
     `bWindow C 2` into a valid `TBConfig (bWindow C 2).card (M - 2)`.
   - Rotating window `s` to `2` via `C.rotate` gives `tbConfig_bWindow_compress`:
     for every `M ≥ 7`, every `C : TBConfig N M`, and every `s : ℕ`,
     `Nonempty (TBConfig (bWindow C s).card (M - 2))`.

All proofs are pure-kernel Lean 4 using only standard axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace Erdos504.Crossing

section CyclicRotation

variable {N M : ℕ}

/-- Strict order on `Fin N` for the one-step cyclic rotation `c = 1`:
pairs with label `0` reverse order, and all other pairs keep their order. -/
def rotLt (C : TBConfig N M) (u v : Fin N) : Prop :=
  (u < v ∧ 0 < (C.a u v).val) ∨ (v < u ∧ (C.a v u).val = 0)

instance instDecidableRelRotLt (C : TBConfig N M) : DecidableRel (rotLt C) := fun u v => by
  unfold rotLt; infer_instance

lemma rotLt_irrefl (C : TBConfig N M) (u : Fin N) : ¬ rotLt C u u := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl u h

lemma rotLt_asymm (C : TBConfig N M) {u v : Fin N} (h : rotLt C u v) : ¬ rotLt C v u := by
  rcases h with ⟨huv, hpos⟩ | ⟨hvu, hzero⟩
  · rintro (⟨hvu, _⟩ | ⟨_, hzero⟩)
    · exact lt_asymm huv hvu
    · omega
  · rintro (⟨_, hpos⟩ | ⟨huv, _⟩)
    · omega
    · exact lt_asymm hvu huv

lemma rotLt_trich (C : TBConfig N M) {u v : Fin N} (hne : u ≠ v) :
    rotLt C u v ∨ rotLt C v u := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · by_cases h0 : (C.a u v).val = 0
    · exact Or.inr (Or.inr ⟨huv, h0⟩)
    · exact Or.inl (Or.inl ⟨huv, by omega⟩)
  · by_cases h0 : (C.a v u).val = 0
    · exact Or.inl (Or.inr ⟨hvu, h0⟩)
    · exact Or.inr (Or.inl ⟨hvu, by omega⟩)

lemma rotLt_trans (C : TBConfig N M) {u v w : Fin N}
    (h1 : rotLt C u v) (h2 : rotLt C v w) : rotLt C u w := by
  rcases h1 with ⟨huv, huv_pos⟩ | ⟨hvu, hvu_zero⟩
  · rcases h2 with ⟨hvw, hvw_pos⟩ | ⟨hwv, hwv_zero⟩
    · have htb := C.tb u v w huv hvw
      exact Or.inl ⟨lt_trans huv hvw, by omega⟩
    · rcases lt_trichotomy u w with huw | rfl | hwu
      · have hnz := C.nz u w v huw hwv
        exact Or.inl ⟨huw, by omega⟩
      · omega
      · have htb := C.tb w u v hwu huv
        exact Or.inr ⟨hwu, by omega⟩
  · rcases h2 with ⟨hvw, hvw_pos⟩ | ⟨hwv, hwv_zero⟩
    · rcases lt_trichotomy u w with huw | rfl | hwu
      · have hnz := C.nz v u w hvu huw
        exact Or.inl ⟨huw, by omega⟩
      · omega
      · have htb := C.tb v w u hvw hwu
        exact Or.inr ⟨hwu, by omega⟩
    · have hnz := C.nz w v u hwv hvu
      omega

/-- Rank of vertex `v` in the one-step rotated order `rotLt C`. -/
def rotRank (C : TBConfig N M) (v : Fin N) : Fin N :=
  ⟨(Finset.univ.filter (fun u : Fin N => rotLt C u v)).card, by
    have hlt : Finset.univ.filter (fun u : Fin N => rotLt C u v) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hv : v ∈ Finset.univ.filter (fun u : Fin N => rotLt C u v) := by
        rw [heq]; exact Finset.mem_univ v
      simp only [Finset.mem_filter] at hv
      exact rotLt_irrefl C v hv.2
    have hc := Finset.card_lt_card hlt
    simpa [Fintype.card_fin] using hc⟩

lemma rotRank_lt_of_rotLt (C : TBConfig N M) {u v : Fin N} (h : rotLt C u v) :
    rotRank C u < rotRank C v := by
  change (Finset.univ.filter (fun x => rotLt C x u)).card <
         (Finset.univ.filter (fun x => rotLt C x v)).card
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact rotLt_irrefl C u
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact rotLt_trans C hx h

lemma rotRank_injective (C : TBConfig N M) : Function.Injective (rotRank C) := by
  intro u v heq
  by_contra hne
  rcases rotLt_trich C hne with h | h
  · exact ne_of_lt (rotRank_lt_of_rotLt C h) heq
  · exact ne_of_gt (rotRank_lt_of_rotLt C h) heq

/-- Reindexing bijection sending each vertex of `C` to its position in the one-step rotated chart. -/
noncomputable def rotEquiv (C : TBConfig N M) : Fin N ≃ Fin N :=
  Equiv.ofBijective (rotRank C) (Finite.injective_iff_bijective.mp (rotRank_injective C))

lemma rotEquiv_apply (C : TBConfig N M) (v : Fin N) : rotEquiv C v = rotRank C v := rfl

lemma rotEquiv_lt_iff (C : TBConfig N M) (u v : Fin N) :
    rotEquiv C u < rotEquiv C v ↔ rotLt C u v := by
  constructor
  · intro hlt
    have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
    rcases rotLt_trich C hne with h | h
    · exact h
    · exact absurd hlt (lt_asymm (rotRank_lt_of_rotLt C h))
  · exact rotRank_lt_of_rotLt C

lemma rotLt_of_symm_lt (C : TBConfig N M) {i j : Fin N} (hij : i < j) :
    rotLt C ((rotEquiv C).symm i) ((rotEquiv C).symm j) := by
  rw [← rotEquiv_lt_iff C]
  simpa using hij

/-- Edge label in the one-step rotated chart. -/
def rotLabel (hM : 2 ≤ M) (C : TBConfig N M) (u v : Fin N) : Fin M :=
  if u < v then ⟨(C.a u v).val - 1, by have := (C.a u v).isLt; omega⟩
  else ⟨M - 1, by omega⟩

lemma rotLabel_val_of_rotLt (hM : 2 ≤ M) (C : TBConfig N M) {u v : Fin N}
    (h : rotLt C u v) :
    (u < v ∧ 0 < (C.a u v).val ∧ (rotLabel hM C u v).val = (C.a u v).val - 1) ∨
    (v < u ∧ (C.a v u).val = 0 ∧ (rotLabel hM C u v).val = M - 1) := by
  rcases h with ⟨huv, hpos⟩ | ⟨hvu, hzero⟩
  · exact Or.inl ⟨huv, hpos, by simp [rotLabel, huv]⟩
  · have hnot : ¬ u < v := lt_asymm hvu
    exact Or.inr ⟨hvu, hzero, by simp [rotLabel, hnot]⟩

/-- **One-step cyclic rotation of `TBConfig N M` (`M ≥ 2`):**
reverses label-`0` pairs, re-sorts vertices via `rotEquiv C`, and subtracts `1` modulo `M`. -/
noncomputable def TBConfig.rotateOne (hM : 2 ≤ M) (C : TBConfig N M) : TBConfig N M where
  a i j := rotLabel hM C ((rotEquiv C).symm i) ((rotEquiv C).symm j)
  tb := by
    intro i j k hij hjk
    set u := (rotEquiv C).symm i
    set v := (rotEquiv C).symm j
    set w := (rotEquiv C).symm k
    have huv_r : rotLt C u v := rotLt_of_symm_lt C hij
    have hvw_r : rotLt C v w := rotLt_of_symm_lt C hjk
    have huw_r : rotLt C u w := rotLt_trans C huv_r hvw_r
    rcases rotLabel_val_of_rotLt hM C huv_r with ⟨huv, hp1, hl1⟩ | ⟨hvu, hz1, hl1⟩ <;>
    rcases rotLabel_val_of_rotLt hM C hvw_r with ⟨hvw, hp2, hl2⟩ | ⟨hwv, hz2, hl2⟩ <;>
    rcases rotLabel_val_of_rotLt hM C huw_r with ⟨huw, hp3, hl3⟩ | ⟨hwu, hz3, hl3⟩
    · have htb := C.tb u v w huv hvw; omega
    · exact absurd (lt_trans huv hvw) (lt_asymm hwu)
    · have htb := C.tb u w v huw hwv
      have hlt3 := (C.a u w).isLt
      omega
    · have hlt1 := (C.a u v).isLt; omega
    · have htb := C.tb v u w hvu huw
      have hlt3 := (C.a u w).isLt
      omega
    · have hlt2 := (C.a v w).isLt; omega
    · have hnz := C.nz w v u hwv hvu; omega
    · have hnz := C.nz w v u hwv hvu; omega
  nz := by
    intro i j k hij hjk
    set u := (rotEquiv C).symm i
    set v := (rotEquiv C).symm j
    set w := (rotEquiv C).symm k
    have huv_r : rotLt C u v := rotLt_of_symm_lt C hij
    have hvw_r : rotLt C v w := rotLt_of_symm_lt C hjk
    rcases rotLabel_val_of_rotLt hM C huv_r with ⟨huv, hp1, hl1⟩ | ⟨hvu, hz1, hl1⟩ <;>
    rcases rotLabel_val_of_rotLt hM C hvw_r with ⟨hvw, hp2, hl2⟩ | ⟨hwv, hz2, hl2⟩
    · have hnz := C.nz u v w huv hvw; omega
    · have hwal := C.wal w u v hwv huv
      have hlt1 := (C.a u v).isLt
      omega
    · have hwar := C.war v u w hvu hvw
      have hlt2 := (C.a v w).isLt
      omega
    · have hnz := C.nz w v u hwv hvu; omega
  war := by
    intro j k₁ k₂ hjk1 hjk2
    rintro ⟨h0, htop⟩
    set v := (rotEquiv C).symm j
    set w₁ := (rotEquiv C).symm k₁
    set w₂ := (rotEquiv C).symm k₂
    have hr1 : rotLt C v w₁ := rotLt_of_symm_lt C hjk1
    have hr2 : rotLt C v w₂ := rotLt_of_symm_lt C hjk2
    rcases rotLabel_val_of_rotLt hM C hr1 with ⟨hvw1, hp1, hl1⟩ | ⟨hw1v, hz1, hl1⟩
    · rcases rotLabel_val_of_rotLt hM C hr2 with ⟨hvw2, hp2, hl2⟩ | ⟨hw2v, hz2, hl2⟩
      · have hlt := (C.a v w₂).isLt; omega
      · have hnz := C.nz w₂ v w₁ hw2v hvw1; omega
    · omega
  wal := by
    intro i₁ i₂ j hi1j hi2j
    rintro ⟨h0, htop⟩
    set u₁ := (rotEquiv C).symm i₁
    set u₂ := (rotEquiv C).symm i₂
    set v := (rotEquiv C).symm j
    have hr1 : rotLt C u₁ v := rotLt_of_symm_lt C hi1j
    have hr2 : rotLt C u₂ v := rotLt_of_symm_lt C hi2j
    rcases rotLabel_val_of_rotLt hM C hr1 with ⟨hu1v, hp1, hl1⟩ | ⟨hvu1, hz1, hl1⟩
    · rcases rotLabel_val_of_rotLt hM C hr2 with ⟨hu2v, hp2, hl2⟩ | ⟨hvu2, hz2, hl2⟩
      · have hlt := (C.a u₂ v).isLt; omega
      · have hnz := C.nz u₁ v u₂ hu1v hvu2; omega
    · omega

lemma isRise_rotateOne (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    IsRise (C.rotateOne hM) (rotEquiv C v) s ↔ IsRise C v (s + 1) := by
  have hrm : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
  have hmod1 : (s + 1) % (2 * M) =
      if s % (2 * M) + 1 < 2 * M then s % (2 * M) + 1 else 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * M by omega)]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : s % (2 * M) + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
  unfold IsRise
  dsimp only
  rw [hmod1]
  by_cases hltM : s % (2 * M) < M
  · by_cases hlast : s % (2 * M) = M - 1
    · have h1 : s % (2 * M) + 1 < 2 * M := by omega
      have h2 : ¬ s % (2 * M) + 1 < M := by omega
      simp only [hltM, h1, h2, ↓reduceIte]
      constructor
      · rintro ⟨w', hlt', ha⟩
        set w := (rotEquiv C).symm w'
        have hr : rotLt C v w := by
          rw [← rotEquiv_lt_iff C]; simpa [w] using hlt'
        have ha' : (rotLabel hM C v w).val = s % (2 * M) := by
          simpa [TBConfig.rotateOne, w] using ha
        rcases rotLabel_val_of_rotLt hM C hr with ⟨hvw, _, hlv⟩ | ⟨hwv, hzero, _⟩
        · have := (C.a v w).isLt; omega
        · exact ⟨w, hwv, by omega⟩
      · rintro ⟨u, huv, ha⟩
        refine ⟨rotEquiv C u, ?_, ?_⟩
        · rw [rotEquiv_lt_iff C]; exact Or.inr ⟨huv, by omega⟩
        · simp [TBConfig.rotateOne, rotLabel, lt_asymm huv, hlast]
    · have h1 : s % (2 * M) + 1 < 2 * M := by omega
      have h2 : s % (2 * M) + 1 < M := by omega
      simp only [hltM, h1, h2, ↓reduceIte]
      constructor
      · rintro ⟨w', hlt', ha⟩
        set w := (rotEquiv C).symm w'
        have hr : rotLt C v w := by
          rw [← rotEquiv_lt_iff C]; simpa [w] using hlt'
        have ha' : (rotLabel hM C v w).val = s % (2 * M) := by
          simpa [TBConfig.rotateOne, w] using ha
        rcases rotLabel_val_of_rotLt hM C hr with ⟨hvw, hp, hlv⟩ | ⟨hwv, _, hlv⟩
        · exact ⟨w, hvw, by omega⟩
        · omega
      · rintro ⟨w, hvw, ha⟩
        refine ⟨rotEquiv C w, ?_, ?_⟩
        · rw [rotEquiv_lt_iff C]; exact Or.inl ⟨hvw, by omega⟩
        · simp [TBConfig.rotateOne, rotLabel, hvw, ha]
  · by_cases htop : s % (2 * M) = 2 * M - 1
    · have h1 : ¬ s % (2 * M) + 1 < 2 * M := by omega
      have h2 : (0 : ℕ) < M := by omega
      simp only [hltM, h1, h2, ↓reduceIte]
      constructor
      · rintro ⟨u', hlt', ha⟩
        set u := (rotEquiv C).symm u'
        have hr : rotLt C u v := by
          rw [← rotEquiv_lt_iff C]; simpa [u] using hlt'
        have ha' : (rotLabel hM C u v).val = s % (2 * M) - M := by
          simpa [TBConfig.rotateOne, u] using ha
        rcases rotLabel_val_of_rotLt hM C hr with ⟨huv, _, hlv⟩ | ⟨hvu, hzero, _⟩
        · have := (C.a u v).isLt; omega
        · exact ⟨u, hvu, hzero⟩
      · rintro ⟨w, hvw, ha⟩
        refine ⟨rotEquiv C w, ?_, ?_⟩
        · rw [rotEquiv_lt_iff C]; exact Or.inr ⟨hvw, ha⟩
        · simp only [TBConfig.rotateOne, Equiv.symm_apply_apply, rotLabel, lt_asymm hvw, ↓reduceIte]
          omega
    · have h1 : s % (2 * M) + 1 < 2 * M := by omega
      have h2 : ¬ s % (2 * M) + 1 < M := by omega
      simp only [hltM, h1, h2, ↓reduceIte]
      constructor
      · rintro ⟨u', hlt', ha⟩
        set u := (rotEquiv C).symm u'
        have hr : rotLt C u v := by
          rw [← rotEquiv_lt_iff C]; simpa [u] using hlt'
        have ha' : (rotLabel hM C u v).val = s % (2 * M) - M := by
          simpa [TBConfig.rotateOne, u] using ha
        rcases rotLabel_val_of_rotLt hM C hr with ⟨huv, hp, hlv⟩ | ⟨hvu, _, hlv⟩
        · exact ⟨u, huv, by omega⟩
        · omega
      · rintro ⟨u, huv, ha⟩
        refine ⟨rotEquiv C u, ?_, ?_⟩
        · rw [rotEquiv_lt_iff C]; exact Or.inl ⟨huv, by omega⟩
        · simp only [TBConfig.rotateOne, Equiv.symm_apply_apply, rotLabel, huv, ↓reduceIte]
          omega

lemma isFall_rotateOne (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (s : ℕ) :
    IsFall (C.rotateOne hM) (rotEquiv C v) s ↔ IsFall C v (s + 1) := by
  rw [← isRise_add_M (by omega), isRise_rotateOne hM,
      show s + M + 1 = (s + 1) + M by omega, isRise_add_M (by omega)]

lemma forceOne_rotateOne (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    ForceOne (C.rotateOne hM) (rotEquiv C v) t ↔ ForceOne C v (t + 1) := by
  unfold ForceOne
  rw [isRise_rotateOne hM, isRise_rotateOne hM]
  have hmod : (t + 2 * M - 1 + 1) % (2 * M) = (t + 1 + 2 * M - 1) % (2 * M) := by
    rw [show t + 2 * M - 1 + 1 = t + 2 * M by omega,
        show t + 1 + 2 * M - 1 = t + 2 * M by omega]
  rw [← isRise_mod C v (t + 2 * M - 1 + 1), hmod, isRise_mod]

lemma forceZero_rotateOne (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    ForceZero (C.rotateOne hM) (rotEquiv C v) t ↔ ForceZero C v (t + 1) := by
  rw [← forceOne_add_M (by omega), forceOne_rotateOne hM,
      show t + M + 1 = (t + 1) + M by omega, forceOne_add_M (by omega)]

/-- For any `TBConfig N M` with `N ≥ 2` and `M ≥ 2`, every vertex has a forced-`1` step. -/
lemma exists_forceOne_of_two_le (hM : 2 ≤ M) (hN : 2 ≤ N) (C : TBConfig N M) (v : Fin N) :
    ∃ s < 2 * M, ForceOne C v s := by
  have hex : ∃ w : Fin N, w ≠ v := by
    by_cases hv : v.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · refine ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨w, hw⟩ := hex
  rcases lt_or_gt_of_ne hw with hwv | hvw
  · refine ⟨(C.a w v).val + M, by have := (C.a w v).isLt; omega, Or.inl ?_⟩
    unfold IsRise
    have hlt := (C.a w v).isLt
    have hmod : ((C.a w v).val + M) % (2 * M) = (C.a w v).val + M := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp only [show ¬ (C.a w v).val + M < M by omega, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨w, hwv, rfl⟩
  · refine ⟨(C.a v w).val, by have := (C.a v w).isLt; omega, Or.inl ?_⟩
    unfold IsRise
    have hlt := (C.a v w).isLt
    have hmod : (C.a v w).val % (2 * M) = (C.a v w).val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp only [hlt, ↓reduceIte]
    exact ⟨w, hvw, rfl⟩

/-- **`bWord` Equivariance under One-Step Rotation (`N ≥ 2, M ≥ 2`):**
`bWord (C.rotateOne hM) (rotEquiv C v) t = bWord C v (t + 1)`. -/
theorem bWord_rotateOne (hM : 2 ≤ M) (hN : 2 ≤ N) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    bWord (C.rotateOne hM) (rotEquiv C v) t = bWord C v (t + 1) := by
  classical
  have hex1 : ∃ s < 2 * M, ForceOne (C.rotateOne hM) (rotEquiv C v) s :=
    exists_forceOne_of_two_le hM hN (C.rotateOne hM) (rotEquiv C v)
  have hex2 : ∃ s < 2 * M, ForceOne C v s := exists_forceOne_of_two_le hM hN C v
  unfold bWord
  rw [if_pos hex1, if_pos hex2]
  congr 1
  have hf1 : fwdDist (2 * M) (ForceOne (C.rotateOne hM) (rotEquiv C v)) t =
      fwdDist (2 * M) (ForceOne C v) (t + 1) := by
    unfold fwdDist
    have heq : ∀ d, ForceOne (C.rotateOne hM) (rotEquiv C v) (t + d) ↔ ForceOne C v (t + 1 + d) := by
      intro d
      rw [forceOne_rotateOne hM, show t + d + 1 = t + 1 + d by omega]
    simp_rw [heq]
  have hf0 : fwdDist (2 * M) (ForceZero (C.rotateOne hM) (rotEquiv C v)) t =
      fwdDist (2 * M) (ForceZero C v) (t + 1) := by
    unfold fwdDist
    have heq : ∀ d, ForceZero (C.rotateOne hM) (rotEquiv C v) (t + d) ↔ ForceZero C v (t + 1 + d) := by
      intro d
      rw [forceZero_rotateOne hM, show t + d + 1 = t + 1 + d by omega]
    simp_rw [heq]
  rw [hf1, hf0]

/-- Iterated `c`-step cyclic rotation of `TBConfig N M` together with its vertex bijection. -/
noncomputable def TBConfig.rotatePair (hM : 2 ≤ M) :
    ℕ → TBConfig N M → TBConfig N M × (Fin N ≃ Fin N)
  | 0, C => (C, Equiv.refl (Fin N))
  | c + 1, C =>
    let p := TBConfig.rotatePair hM c C
    (p.1.rotateOne hM, p.2.trans (rotEquiv p.1))

/-- The `c`-step cyclically rotated `TBConfig N M`. -/
noncomputable def TBConfig.rotate (hM : 2 ≤ M) (C : TBConfig N M) (c : ℕ) : TBConfig N M :=
  (TBConfig.rotatePair hM c C).1

/-- Vertex bijection from `C` to `C.rotate hM c`. -/
noncomputable def TBConfig.rotateEquiv (hM : 2 ≤ M) (C : TBConfig N M) (c : ℕ) : Fin N ≃ Fin N :=
  (TBConfig.rotatePair hM c C).2

/-- **`bWord` Equivariance under Arbitrary `c`-Step Rotation (`N ≥ 2, M ≥ 2`).** -/
theorem bWord_rotate (hM : 2 ≤ M) (hN : 2 ≤ N) (C : TBConfig N M) (c : ℕ) (v : Fin N) (t : ℕ) :
    bWord (C.rotate hM c) (C.rotateEquiv hM c v) t = bWord C v (t + c) := by
  induction c generalizing t with
  | zero =>
    simp [TBConfig.rotate, TBConfig.rotateEquiv, TBConfig.rotatePair]
  | succ c ih =>
    change bWord ((C.rotate hM c).rotateOne hM)
      (rotEquiv (C.rotate hM c) (C.rotateEquiv hM c v)) t = bWord C v (t + (c + 1))
    rw [bWord_rotateOne hM hN, ih (t + 1), show t + 1 + c = t + (c + 1) by omega]

/-- **Rotated 3-label triangle-transversal corollary (matches `TransversalReduction.lean:32`):**
a 3-chain transversal `T` in *any* rotated chart `C.rotate hM c` yields `N ≤ 2 ^ (n - 1) + T.card`. -/
theorem TBConfig.card_le_two_pow_add_rotated_transversal {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) (c : ℕ) (T : Finset (Fin N))
    (hT : IsWindow3Transversal (C.rotate (by omega) c) T) :
    N ≤ 2 ^ (n - 1) + T.card :=
  (C.rotate (by omega) c).card_le_two_pow_add_transversal hn T hT

end CyclicRotation

section GapTwoCompression

variable {N M : ℕ}

/-- The two-step flip window `B_s = {v : bWord C v s ≠ bWord C v (s + 2)} = Flip_s ⊔ Flip_{s+1}`. -/
noncomputable def bWindow (C : TBConfig N M) (s : ℕ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v : Fin N => bWord C v s ≠ bWord C v (s + 2))

private lemma bWord_no_single_island (hM : 2 ≤ M) (C : TBConfig N M) (v : Fin N) (t : ℕ) :
    bWord C v (t + 1) = bWord C v (t + 2) ∨ bWord C v (t + 1) = bWord C v t := by
  have hni := bWord_no_island hM C v (t + 1)
  have hprev : (t + 1 + 2 * M - 1) % (2 * M) = t % (2 * M) := by
    rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega, Nat.add_mod_right]
  rw [← bWord_mod hM C v (t + 1 + 2 * M - 1), hprev, bWord_mod hM] at hni
  exact hni

private lemma bWord_of_edge_rise (hM : 2 ≤ M) (C : TBConfig N M) {u v : Fin N}
    (huv : u < v) :
    bWord C u (C.a u v).val = true ∧ bWord C u ((C.a u v).val + 1) = true := by
  refine bWord_of_isRise hM C u (C.a u v).val ?_
  unfold IsRise
  have hlt := (C.a u v).isLt
  have hmod : (C.a u v).val % (2 * M) = (C.a u v).val := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp only [hlt, ↓reduceIte]
  exact ⟨v, huv, rfl⟩

private lemma bWord_of_edge_fall (hM : 2 ≤ M) (C : TBConfig N M) {u v : Fin N}
    (huv : u < v) :
    bWord C v (C.a u v).val = false ∧ bWord C v ((C.a u v).val + 1) = false := by
  refine bWord_of_isFall hM C v (C.a u v).val ?_
  unfold IsFall
  have hlt := (C.a u v).isLt
  have hmod : (C.a u v).val % (2 * M) = (C.a u v).val := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp only [hlt, ↓reduceIte]
  exact ⟨u, huv, rfl⟩

/-- Key polarity-separation lemma on `bWindow C 2` (`b(2) ≠ b(4)`):
every label in `{1, 2}` forces `b(2)=true, b(4)=false` at its tail and opposite at its head;
every label in `{3, 4}` forces the reverse! -/
private lemma bWindow2_edge_signs (hM : 7 ≤ M) (C : TBConfig N M) {u v : Fin N}
    (hu : u ∈ bWindow C 2) (hv : v ∈ bWindow C 2) (huv : u < v) :
    ((C.a u v).val = 1 ∨ (C.a u v).val = 2 →
      bWord C u 2 = true ∧ bWord C u 4 = false ∧ bWord C v 2 = false ∧ bWord C v 4 = true) ∧
    ((C.a u v).val = 3 ∨ (C.a u v).val = 4 →
      bWord C u 2 = false ∧ bWord C u 4 = true ∧ bWord C v 2 = true ∧ bWord C v 4 = false) := by
  simp only [bWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hru := bWord_of_edge_rise (by omega) C huv
  have hfv := bWord_of_edge_fall (by omega) C huv
  constructor
  · intro h12
    have hu2 : bWord C u 2 = true := by
      rcases h12 with h | h <;> rw [h] at hru <;> [exact hru.2; exact hru.1]
    have hv2 : bWord C v 2 = false := by
      rcases h12 with h | h <;> rw [h] at hfv <;> [exact hfv.2; exact hfv.1]
    refine ⟨hu2, ?_, hv2, ?_⟩
    · cases h4 : bWord C u 4 <;> simp_all
    · cases h4 : bWord C v 4 <;> simp_all
  · intro h34
    have hu4 : bWord C u 4 = true := by
      rcases h34 with h | h <;> rw [h] at hru <;> [exact hru.2; exact hru.1]
    have hv4 : bWord C v 4 = false := by
      rcases h34 with h | h <;> rw [h] at hfv <;> [exact hfv.2; exact hfv.1]
    refine ⟨?_, hu4, ?_, hv4⟩
    · cases h2 : bWord C u 2 <;> simp_all
    · cases h2 : bWord C v 2 <;> simp_all

/-- Core gap-4 exclusion on `bWindow C 2`: no increasing triple in `bWindow C 2` has short
labels straddling `{2, 3}` with difference `< 4`. -/
private lemma bWindow2_gap_four (hM : 7 ≤ M) (C : TBConfig N M) {i j k : Fin N}
    (hi : i ∈ bWindow C 2) (hj : j ∈ bWindow C 2) (hk : k ∈ bWindow C 2)
    (hij : i < j) (hjk : j < k) :
    ((C.a i j).val ≤ 2 → 3 ≤ (C.a j k).val → (C.a i j).val + 4 ≤ (C.a j k).val) ∧
    ((C.a j k).val ≤ 2 → 3 ≤ (C.a i j).val → (C.a j k).val + 4 ≤ (C.a i j).val) := by
  have hik : i < k := lt_trans hij hjk
  have htb := C.tb i j k hij hjk
  have hnz := C.nz i j k hij hjk
  have hi_ne : bWord C i 2 ≠ bWord C i 4 := by
    simp only [bWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  have hk_ne : bWord C k 2 ≠ bWord C k 4 := by
    simp only [bWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk
  have s_ij := bWindow2_edge_signs hM C hi hj hij
  have s_jk := bWindow2_edge_signs hM C hj hk hjk
  have s_ik := bWindow2_edge_signs hM C hi hk hik
  have r_ij := bWord_of_edge_rise (by omega) C hij
  have f_ij := bWord_of_edge_fall (by omega) C hij
  have r_jk := bWord_of_edge_rise (by omega) C hjk
  have f_jk := bWord_of_edge_fall (by omega) C hjk
  have r_ik := bWord_of_edge_rise (by omega) C hik
  have f_ik := bWord_of_edge_fall (by omega) C hik
  constructor
  · intro hp hq
    by_contra hlt; push Not at hlt
    -- Only 5 pairs `(p, q)`: `(1,3), (1,4), (2,4), (0,3), (2,5)`.
    have hcases : ((C.a i j).val = 1 ∨ (C.a i j).val = 2) ∧ ((C.a j k).val = 3 ∨ (C.a j k).val = 4) ∨
        ((C.a i j).val = 0 ∧ (C.a j k).val = 3) ∨ ((C.a i j).val = 2 ∧ (C.a j k).val = 5) := by omega
    rcases hcases with ⟨h12, h34⟩ | ⟨hp0, hq3⟩ | ⟨hp2, hq5⟩
    · have hij_s := s_ij.1 h12
      have hjk_s := s_jk.2 h34
      have hr : (C.a i k).val = 1 ∨ (C.a i k).val = 2 ∨ (C.a i k).val = 3 ∨ (C.a i k).val = 4 := by omega
      rcases hr with h | h | h | h
      · have hs := s_ik.1 (Or.inl h); simp_all
      · have hs := s_ik.1 (Or.inr h); simp_all
      · have hs := s_ik.2 (Or.inl h); simp_all
      · have hs := s_ik.2 (Or.inr h); simp_all
    · -- `(p, q) = (0, 3)`: `i` has `b(1)=true`, `k` has `b(3)=b(4)=false`, hence `b(2)=true`, hence `b(1)=true`.
      rw [hp0] at r_ij
      rw [hq3] at f_jk
      have hk2 : bWord C k 2 = true := by cases h2 : bWord C k 2 <;> simp_all
      have hk1 : bWord C k 1 = true := by
        have hni := bWord_no_single_island (by omega) C k 1
        simp_all
      have hr : (C.a i k).val = 0 ∨ (C.a i k).val = 1 ∨ (C.a i k).val = 2 ∨ (C.a i k).val = 3 := by omega
      rcases hr with h | h | h | h
      · rw [h] at f_ik; simp_all
      · rw [h] at f_ik; simp_all
      · rw [h] at f_ik; simp_all
      · rw [h] at r_ik
        have hi2 : bWord C i 2 = false := by cases h2 : bWord C i 2 <;> simp_all
        have hni := bWord_no_single_island (by omega) C i 1
        simp_all
    · -- `(p, q) = (2, 5)`: `i` has `b(2)=b(3)=true`, hence `b(4)=false`, hence `b(5)=false`; `k` has `b(5)=false`.
      rw [hp2] at r_ij
      rw [hq5] at f_jk
      have hi4 : bWord C i 4 = false := by cases h4 : bWord C i 4 <;> simp_all
      have hi5 : bWord C i 5 = false := by
        have hni := bWord_no_single_island (by omega) C i 3
        simp_all
      have hr : (C.a i k).val = 2 ∨ (C.a i k).val = 3 ∨ (C.a i k).val = 4 ∨ (C.a i k).val = 5 := by omega
      rcases hr with h | h | h | h
      · rw [h] at f_ik
        have hk4 : bWord C k 4 = true := by cases h4 : bWord C k 4 <;> simp_all
        have hni := bWord_no_single_island (by omega) C k 3
        simp_all
      · rw [h] at r_ik; simp_all
      · rw [h] at r_ik; simp_all
      · rw [h] at r_ik; simp_all
  · intro hq hp
    by_contra hlt; push Not at hlt
    have hcases : ((C.a j k).val = 1 ∨ (C.a j k).val = 2) ∧ ((C.a i j).val = 3 ∨ (C.a i j).val = 4) ∨
        ((C.a j k).val = 0 ∧ (C.a i j).val = 3) ∨ ((C.a j k).val = 2 ∧ (C.a i j).val = 5) := by omega
    rcases hcases with ⟨h12, h34⟩ | ⟨hq0, hp3⟩ | ⟨hq2, hp5⟩
    · have hij_s := s_ij.2 h34
      have hjk_s := s_jk.1 h12
      have hr : (C.a i k).val = 1 ∨ (C.a i k).val = 2 ∨ (C.a i k).val = 3 ∨ (C.a i k).val = 4 := by omega
      rcases hr with h | h | h | h
      · have hs := s_ik.1 (Or.inl h); simp_all
      · have hs := s_ik.1 (Or.inr h); simp_all
      · have hs := s_ik.2 (Or.inl h); simp_all
      · have hs := s_ik.2 (Or.inr h); simp_all
    · -- `(p, q) = (3, 0)`: `i` has `b(3)=b(4)=true`, hence `b(2)=false`, hence `b(1)=false`; `k` has `b(1)=false`.
      rw [hp3] at r_ij
      rw [hq0] at f_jk
      have hi2 : bWord C i 2 = false := by cases h2 : bWord C i 2 <;> simp_all
      have hi1 : bWord C i 1 = false := by
        have hni := bWord_no_single_island (by omega) C i 1
        simp_all
      have hr : (C.a i k).val = 0 ∨ (C.a i k).val = 1 ∨ (C.a i k).val = 2 ∨ (C.a i k).val = 3 := by omega
      rcases hr with h | h | h | h
      · rw [h] at r_ik; simp_all
      · rw [h] at r_ik; simp_all
      · rw [h] at r_ik; simp_all
      · rw [h] at f_ik
        have hk2 : bWord C k 2 = true := by cases h2 : bWord C k 2 <;> simp_all
        have hni := bWord_no_single_island (by omega) C k 1
        simp_all
    · -- `(p, q) = (5, 2)`: `i` has `b(5)=true`; `k` has `b(2)=b(3)=false`, hence `b(4)=true`, hence `b(5)=true`.
      rw [hp5] at r_ij
      rw [hq2] at f_jk
      have hk4 : bWord C k 4 = true := by cases h4 : bWord C k 4 <;> simp_all
      have hk5 : bWord C k 5 = true := by
        have hni := bWord_no_single_island (by omega) C k 3
        simp_all
      have hr : (C.a i k).val = 2 ∨ (C.a i k).val = 3 ∨ (C.a i k).val = 4 ∨ (C.a i k).val = 5 := by omega
      rcases hr with h | h | h | h
      · rw [h] at r_ik
        have hi4 : bWord C i 4 = false := by cases h4 : bWord C i 4 <;> simp_all
        have hni := bWord_no_single_island (by omega) C i 3
        simp_all
      · rw [h] at f_ik; simp_all
      · rw [h] at f_ik; simp_all
      · rw [h] at f_ik; simp_all

private lemma shift2_tb_aux {a b c : ℕ}
    (htb : min a b ≤ c ∧ c ≤ max a b)
    (hgap : (a ≤ 2 → 3 ≤ b → a + 4 ≤ b) ∧ (b ≤ 2 → 3 ≤ a → b + 4 ≤ a))
    (h1 : ¬ ((a = 1 ∨ a = 2) ∧ (c = 3 ∨ c = 4)))
    (h2 : ¬ ((a = 3 ∨ a = 4) ∧ (c = 1 ∨ c = 2)))
    (h3 : ¬ ((b = 1 ∨ b = 2) ∧ (c = 3 ∨ c = 4)))
    (h4 : ¬ ((b = 3 ∨ b = 4) ∧ (c = 1 ∨ c = 2))) :
    min (if a ≤ 2 then a else a - 2) (if b ≤ 2 then b else b - 2) ≤ (if c ≤ 2 then c else c - 2) ∧
    (if c ≤ 2 then c else c - 2) ≤ max (if a ≤ 2 then a else a - 2) (if b ≤ 2 then b else b - 2) := by
  by_cases ha : a ≤ 2 <;> by_cases hb : b ≤ 2 <;> by_cases hc : c ≤ 2 <;>
    simp only [ha, hb, hc, ↓reduceIte] <;> omega

private lemma shift2_nz_aux {a b : ℕ}
    (hnz : a + 2 ≤ b ∨ b + 2 ≤ a)
    (hgap : (a ≤ 2 → 3 ≤ b → a + 4 ≤ b) ∧ (b ≤ 2 → 3 ≤ a → b + 4 ≤ a)) :
    (if a ≤ 2 then a else a - 2) + 2 ≤ (if b ≤ 2 then b else b - 2) ∨
    (if b ≤ 2 then b else b - 2) + 2 ≤ (if a ≤ 2 then a else a - 2) := by
  by_cases ha : a ≤ 2 <;> by_cases hb : b ≤ 2 <;>
    simp only [ha, hb, ↓reduceIte] <;> omega

/-- **`C1` Fixed-Window Compression (`s = 2`, all `M ≥ 7`):**
`bWindow C 2` compresses into `TBConfig (bWindow C 2).card (M - 2)` via
`y(e) = if a(e) ≤ 2 then a(e) else a(e) - 2`. -/
noncomputable def tbConfig_bWindow2_compress (hM : 7 ≤ M) (C : TBConfig N M) :
    TBConfig (bWindow C 2).card (M - 2) := by
  let e : Fin (bWindow C 2).card ↪o Fin N := (bWindow C 2).orderEmbOfFin rfl
  let sh : Fin M → Fin (M - 2) := fun x =>
    ⟨if x.val ≤ 2 then x.val else x.val - 2, by have := x.isLt; split_ifs <;> omega⟩
  refine
    { a := fun i j => sh (C.a (e i) (e j))
      tb := ?_
      nz := ?_
      war := ?_
      wal := ?_ }
  · intro i j k hij hjk
    have heij : e i < e j := e.strictMono hij
    have hejk : e j < e k := e.strictMono hjk
    have heik : e i < e k := lt_trans heij hejk
    have hi : e i ∈ bWindow C 2 := (bWindow C 2).orderEmbOfFin_mem rfl i
    have hj : e j ∈ bWindow C 2 := (bWindow C 2).orderEmbOfFin_mem rfl j
    have hk : e k ∈ bWindow C 2 := (bWindow C 2).orderEmbOfFin_mem rfl k
    have htb := C.tb (e i) (e j) (e k) heij hejk
    have hgap := bWindow2_gap_four hM C hi hj hk heij hejk
    have s_ij := bWindow2_edge_signs hM C hi hj heij
    have s_jk := bWindow2_edge_signs hM C hj hk hejk
    have s_ik := bWindow2_edge_signs hM C hi hk heik
    have hno_i12_34 : ¬ (((C.a (e i) (e j)).val = 1 ∨ (C.a (e i) (e j)).val = 2) ∧
        ((C.a (e i) (e k)).val = 3 ∨ (C.a (e i) (e k)).val = 4)) := by
      rintro ⟨h1, h2⟩; have a1 := s_ij.1 h1; have a2 := s_ik.2 h2; simp_all
    have hno_i34_12 : ¬ (((C.a (e i) (e j)).val = 3 ∨ (C.a (e i) (e j)).val = 4) ∧
        ((C.a (e i) (e k)).val = 1 ∨ (C.a (e i) (e k)).val = 2)) := by
      rintro ⟨h1, h2⟩; have a1 := s_ij.2 h1; have a2 := s_ik.1 h2; simp_all
    have hno_k12_34 : ¬ (((C.a (e j) (e k)).val = 1 ∨ (C.a (e j) (e k)).val = 2) ∧
        ((C.a (e i) (e k)).val = 3 ∨ (C.a (e i) (e k)).val = 4)) := by
      rintro ⟨h1, h2⟩; have a1 := s_jk.1 h1; have a2 := s_ik.2 h2; simp_all
    have hno_k34_12 : ¬ (((C.a (e j) (e k)).val = 3 ∨ (C.a (e j) (e k)).val = 4) ∧
        ((C.a (e i) (e k)).val = 1 ∨ (C.a (e i) (e k)).val = 2)) := by
      rintro ⟨h1, h2⟩; have a1 := s_jk.2 h1; have a2 := s_ik.1 h2; simp_all
    exact shift2_tb_aux htb hgap hno_i12_34 hno_i34_12 hno_k12_34 hno_k34_12
  · intro i j k hij hjk
    have heij : e i < e j := e.strictMono hij
    have hejk : e j < e k := e.strictMono hjk
    have hi : e i ∈ bWindow C 2 := (bWindow C 2).orderEmbOfFin_mem rfl i
    have hj : e j ∈ bWindow C 2 := (bWindow C 2).orderEmbOfFin_mem rfl j
    have hk : e k ∈ bWindow C 2 := (bWindow C 2).orderEmbOfFin_mem rfl k
    have hnz := C.nz (e i) (e j) (e k) heij hejk
    have hgap := bWindow2_gap_four hM C hi hj hk heij hejk
    exact shift2_nz_aux hnz hgap
  · intro j k₁ k₂ hjk1 hjk2
    rintro ⟨h0, htop⟩
    have he1 : e j < e k₁ := e.strictMono hjk1
    have he2 : e j < e k₂ := e.strictMono hjk2
    have hlt1 := (C.a (e j) (e k₁)).isLt
    have hlt2 := (C.a (e j) (e k₂)).isLt
    dsimp only [sh] at h0 htop
    split_ifs at h0 htop
    all_goals
      first
      | omega
      | exact C.war (e j) (e k₁) (e k₂) he1 he2 ⟨by omega, by omega⟩
  · intro i₁ i₂ j hi1j hi2j
    rintro ⟨h0, htop⟩
    have he1 : e i₁ < e j := e.strictMono hi1j
    have he2 : e i₂ < e j := e.strictMono hi2j
    have hlt1 := (C.a (e i₁) (e j)).isLt
    have hlt2 := (C.a (e i₂) (e j)).isLt
    dsimp only [sh] at h0 htop
    split_ifs at h0 htop
    all_goals
      first
      | omega
      | exact C.wal (e i₁) (e i₂) (e j) he1 he2 ⟨by omega, by omega⟩

/-- **`C1` (`B_s` Gap-2 Compression, all `M ≥ 7`, all `s : ℕ`):**
for every `TBConfig N M` (`M ≥ 7`) and every cut `s`, the flip-window subset
`bWindow C s = {v : bWord C v s ≠ bWord C v (s + 2)}` embeds into
`TBConfig (bWindow C s).card (M - 2)`. -/
theorem tbConfig_bWindow_compress (hM : 7 ≤ M) (C : TBConfig N M) (s : ℕ) :
    Nonempty (TBConfig (bWindow C s).card (M - 2)) := by
  by_cases hN : 2 ≤ N
  · let c : ℕ := (s + 2 * M - 2 % (2 * M)) % (2 * M)
    let C' := C.rotate (by omega) c
    let eqv := C.rotateEquiv (by omega) c
    have hshift : (2 + c) % (2 * M) = s % (2 * M) := by
      have h2 : 2 % (2 * M) = 2 := Nat.mod_eq_of_lt (by omega)
      dsimp only [c]
      rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show 2 + (s + 2 * M - 2) = s + 2 * M by omega, Nat.add_mod_right]
    have hshift4 : (4 + c) % (2 * M) = (s + 2) % (2 * M) := by
      have h2 : 2 % (2 * M) = 2 := Nat.mod_eq_of_lt (by omega)
      dsimp only [c]
      rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show 4 + (s + 2 * M - 2) = (s + 2) + 2 * M by omega, Nat.add_mod_right]
    have hcard : (bWindow C s).card = (bWindow C' 2).card := by
      refine Finset.card_bij (fun v _ => eqv v) ?_ ?_ ?_
      · intro v hv
        simp only [bWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [bWord_rotate (by omega) hN C c v 2, bWord_rotate (by omega) hN C c v 4,
            ← bWord_mod (by omega) C v (2 + c), hshift, bWord_mod (by omega),
            ← bWord_mod (by omega) C v (4 + c), hshift4, bWord_mod (by omega)]
        exact hv
      · intro u _ v _ heq; exact eqv.injective heq
      · intro w hw
        refine ⟨eqv.symm w, ?_, eqv.apply_symm_apply w⟩
        simp only [bWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hb2 := bWord_rotate (by omega) hN C c (eqv.symm w) 2
        have hb4 := bWord_rotate (by omega) hN C c (eqv.symm w) 4
        rw [show C.rotateEquiv (by omega) c (eqv.symm w) = w from eqv.apply_symm_apply w] at hb2 hb4
        rw [hb2, ← bWord_mod (by omega) C _ (2 + c), hshift, bWord_mod (by omega)] at hw
        rw [hb4, ← bWord_mod (by omega) C _ (4 + c), hshift4, bWord_mod (by omega)] at hw
        exact hw
    rw [hcard]
    exact ⟨tbConfig_bWindow2_compress hM C'⟩
  · -- `N ≤ 1`: `(bWindow C s).card ≤ 1`, so any constant labeling is vacuously a `TBConfig`.
    have hle1 : (bWindow C s).card ≤ 1 := by
      have h := Finset.card_le_univ (bWindow C s)
      rw [Fintype.card_fin] at h
      omega
    exact ⟨{
      a := fun _ _ => ⟨0, by omega⟩
      tb := fun i j _ hij _ => by omega
      nz := fun i j _ hij _ => by omega
      war := fun j k₁ _ hjk1 _ => by omega
      wal := fun i₁ _ j hi1j _ => by omega
    }⟩

/-- **Inductive `B_s` Cardinality Bound (all `M ≥ 7`):**
if every `TBConfig K (M - 2)` has `K ≤ B`, then `(bWindow C s).card ≤ B` for every `s`. -/
theorem bWindow_card_le_of_bound (hM : 7 ≤ M) (C : TBConfig N M) (s : ℕ) {B : ℕ}
    (hB : ∀ {K : ℕ}, TBConfig K (M - 2) → K ≤ B) :
    (bWindow C s).card ≤ B := by
  obtain ⟨C'⟩ := tbConfig_bWindow_compress hM C s
  exact hB C'

end GapTwoCompression

end Erdos504.Crossing
