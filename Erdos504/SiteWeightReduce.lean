import Erdos504.SiteWeightPolar

/-!
# Reductions of the six-site and one-sharp seven-site caps to two geometric statements

Write `U = 2 ^ (n - 3)`. Two angle statements stay open here:

* `SixFiveHighExclusion n` (banked definition, `SiteWeightSix`): the angle-sum step of Sol-2c §3;
* `PolarEndpointHighProp n` (below): statement `A2_POLAR_ENDPOINT_HIGH` of Astra-2b: a sharp
  site `p` and a polar endpoint `x` with slot count at least `n - 3` leave weight at most `2U`
  on the other sites.

From them, with the banked unconditional results of `SiteWeightPolar` and `SiteWeightSharp`:

* `isSharp_erase_of_isSharp`: deleting another site keeps a sharp site sharp;
* `card_high_le_four_of_exclusion`: given `SixFiveHighExclusion n`, a valid set with at least six
  points has at most four sites with slot count at least `n - 3` (sharp sites included);
* `siteWeight_le_of_sharp_and_high_of_endpoint`: given `PolarEndpointHighProp n`, a sharp site
  and any other site with slot count at least `n - 3` force `W(Q) ≤ 5U`;
* `siteWeight_card_le_seven_of_sharp_of_endpoint`: given `PolarEndpointHighProp n`, a valid set
  with at most seven points and a sharp site has `W(Q) ≤ 5U`;
* `siteWeight_card_six_of_props`: given both statements, every valid six-point set has
  `W(Q) ≤ 5U`.
-/

open scoped Real

namespace Erdos504

namespace SiteWeight

/-- Deleting a site other than a sharp site keeps it sharp: deletion never lowers its slot
count, and `n - 2` is the cap. -/
theorem isSharp_erase_of_isSharp {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ} (h3 : 3 ≤ Q.card)
    {v y : ℂ} (hv : isSharp n Q v) (hyv : y ≠ v) : isSharp n (Q.erase y) v :=
  ⟨Finset.mem_erase.mpr ⟨hyv.symm, hv.1⟩,
    le_antisymm (siteSlotCount_le_sub_two hn _ v) (hv.2 ▸ siteSlotCount_le_erase hn h3 y v)⟩

/-- **Hereditary high-count bound, conditional on the angle-sum step.** For `n ≥ 4`, given
`SixFiveHighExclusion n`, a valid set with at least six points has at most four sites with slot
count at least `n - 3`. Five such sites and one more point form a six-point set where they stay
high; Lemma 2 rules out sharp sites after any deletion, hence also before it. -/
theorem card_high_le_four_of_exclusion {n : ℕ} (hn : 4 ≤ n) (hX : SixFiveHighExclusion n)
    {Q : Finset ℂ} (hQ : 6 ≤ Q.card) (hB : Crossing.StrictAngleBound (π / n) Q) :
    (Q.filter fun v => n - 3 ≤ siteSlotCount n Q v).card ≤ 4 := by
  have hn3 : 3 ≤ n := by omega
  by_contra h5
  obtain ⟨H, hHF, hH⟩ := Finset.exists_subset_card_eq (show 5 ≤
    (Q.filter fun v => n - 3 ≤ siteSlotCount n Q v).card by omega)
  have hHQ : H ⊆ Q := hHF.trans (Finset.filter_subset _ _)
  obtain ⟨w, hwQ, hwH⟩ : ∃ w ∈ Q, w ∉ H := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (show Q ⊆ H from hc)
    omega
  have hQ'Q : insert w H ⊆ Q := Finset.insert_subset hwQ hHQ
  have hQ' : (insert w H).card = 6 := by rw [Finset.card_insert_of_notMem hwH, hH]
  have hB' := PlanarWindow.strictAngleBound_mono hB hQ'Q
  have hHQ' : H ⊆ insert w H := Finset.subset_insert w H
  have hhigh : ∀ v ∈ H, n - 3 ≤ siteSlotCount n (insert w H) v := fun v hv =>
    (Finset.mem_filter.mp (hHF hv)).2.trans
      (siteSlotCount_le_of_subset hn3 hQ'Q (by omega) v)
  have hdel := fun y (hy : y ∈ insert w H) =>
    not_isSharp_erase_of_five_high_uncond hn hQ' hB' hHQ' hH hhigh hy
  have h0 : ∀ v, ¬ isSharp n (insert w H) v := by
    intro v hv
    obtain ⟨y, hy, hyv⟩ := Finset.exists_mem_ne (show 1 < (insert w H).card by omega) v
    exact hdel y hy v (isSharp_erase_of_isSharp hn3 (by omega) hv hyv)
  obtain ⟨v, hv, hlt⟩ := hX _ hQ' hB' h0 hdel H hHQ' hH
  exact absurd (hhigh v hv) (not_le.mpr hlt)

/-- **Statement `A2_POLAR_ENDPOINT_HIGH` at level `n`.** A sharp site `p` and a site `x` that is
not internal in the polar order around `p`, with slot count at least `n - 3`, leave weight at
most `2 * 2 ^ (n - 3)` on the other sites. -/
def PolarEndpointHighProp (n : ℕ) : Prop :=
  ∀ Q : Finset ℂ, Crossing.StrictAngleBound (π / n) Q → ∀ p x : ℂ, isSharp n Q p → x ∈ Q →
    x ≠ p → ¬ PolarInternal Q p x → n - 3 ≤ siteSlotCount n Q x →
    ∑ v ∈ (Q.erase p).erase x, 2 ^ siteSlotCount n Q v ≤ 2 * 2 ^ (n - 3)

/-- **Sharp plus high, conditional on the endpoint statement.** For `n ≥ 4`, given
`PolarEndpointHighProp n`, a sharp site and any other site with slot count at least `n - 3`
force `W(Q) ≤ 5 * 2 ^ (n - 3)`: an internal site uses `A2_POLAR_INTERNAL_HIGH`, a second sharp
site the two-sharp cap, and a non-sharp endpoint adds `2U + U` to the endpoint bound. -/
theorem siteWeight_le_of_sharp_and_high_of_endpoint {n : ℕ} (hn : 4 ≤ n)
    (hE : PolarEndpointHighProp n) {Q : Finset ℂ} (hB : Crossing.StrictAngleBound (π / n) Q)
    {p y : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q) (hyp : y ≠ p)
    (hyh : n - 3 ≤ siteSlotCount n Q y) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  by_cases hint : PolarInternal Q p y
  · exact polarInternalHighProp n hn Q hB p y hp hy hint hyh
  by_cases hys : isSharp n Q y
  · exact two_sharp_cap hn Q hB hp hys (Ne.symm hyp)
  have hrest := hE Q hB p y hp hy hyp hint hyh
  have hyw : 2 ^ siteSlotCount n Q y ≤ 2 ^ (n - 3) :=
    Nat.pow_le_pow_right (by norm_num) (siteSlotCount_le_sub_three_of_not_isSharp (by omega) hy hys)
  have hy' : y ∈ Q.erase p := Finset.mem_erase.mpr ⟨hyp, hy⟩
  have hsplit : siteWeight n Q = 2 ^ siteSlotCount n Q p + (2 ^ siteSlotCount n Q y +
      ∑ v ∈ (Q.erase p).erase y, 2 ^ siteSlotCount n Q v) := by
    unfold siteWeight
    rw [← Finset.add_sum_erase Q _ hp.1, ← Finset.add_sum_erase (Q.erase p) _ hy']
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  rw [hsplit, hp.2]
  omega

/-- **One-sharp cap up to seven points, conditional on the endpoint statement.** For `n ≥ 4`,
given `PolarEndpointHighProp n`, a valid set with at most seven points and a sharp site has
`W(Q) ≤ 5 * 2 ^ (n - 3)`: either another site has slot count at least `n - 3`, or the at most
six other sites weigh at most `U / 2` each, `2U + 6 (U / 2) = 5U`. -/
theorem siteWeight_card_le_seven_of_sharp_of_endpoint {n : ℕ} (hn : 4 ≤ n)
    (hE : PolarEndpointHighProp n) {Q : Finset ℂ} (hQ : Q.card ≤ 7)
    (hB : Crossing.StrictAngleBound (π / n) Q) {p : ℂ} (hp : isSharp n Q p) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  by_cases hy : ∃ y ∈ Q, y ≠ p ∧ n - 3 ≤ siteSlotCount n Q y
  · obtain ⟨y, hy, hyp, hyh⟩ := hy
    exact siteWeight_le_of_sharp_and_high_of_endpoint hn hE hB hp hy hyp hyh
  push Not at hy
  have hc : (Q.erase p).card ≤ 6 := by rw [Finset.card_erase_of_mem hp.1]; omega
  have hs : ∑ v ∈ Q.erase p, 2 ^ siteSlotCount n Q v ≤ (Q.erase p).card * 2 ^ (n - 4) := by
    have h := Finset.sum_le_card_nsmul (Q.erase p) (fun v => 2 ^ siteSlotCount n Q v)
      (2 ^ (n - 4)) (fun v hv => by
        obtain ⟨hvp, hvQ⟩ := Finset.mem_erase.mp hv
        have := hy v hvQ hvp
        exact Nat.pow_le_pow_right (by norm_num) (by omega))
    rwa [smul_eq_mul] at h
  have hsplit : siteWeight n Q =
      2 ^ siteSlotCount n Q p + ∑ v ∈ Q.erase p, 2 ^ siteSlotCount n Q v := by
    unfold siteWeight
    rw [← Finset.add_sum_erase Q _ hp.1]
  have hU : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
  have hpow : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
    ring
  have h6 : (Q.erase p).card * 2 ^ (n - 4) ≤ 6 * 2 ^ (n - 4) := Nat.mul_le_mul_right _ hc
  rw [hsplit, hp.2, hpow, hU]
  omega

/-- **Six-site cap, conditional on both open statements.** For `n ≥ 4`, given
`SixFiveHighExclusion n` and `PolarEndpointHighProp n`, every valid six-point set has
`W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
theorem siteWeight_card_six_of_props {n : ℕ} (hn : 4 ≤ n) (hX : SixFiveHighExclusion n)
    (hE : PolarEndpointHighProp n) {Q : Finset ℂ} (hQ : Q.card = 6)
    (hB : Crossing.StrictAngleBound (π / n) Q) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  by_cases h0 : ∃ p, isSharp n Q p
  · obtain ⟨p, hp⟩ := h0
    exact siteWeight_card_le_seven_of_sharp_of_endpoint hn hE (by omega) hB hp
  push Not at h0
  exact siteWeight_card_six_zero_sharp_of_exclusion_uncond hn hQ hB h0 hX

end SiteWeight

end Erdos504
