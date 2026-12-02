import Erdos504.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Semantic Bridge: `ℂ` vs `EuclideanSpace ℝ (Fin 2)`

`FormalConjectures/ErdosProblems/504.lean` states Blumenthal's minimax angle problem
for finite subsets `S : Finset ℂ`. This module constructs an explicit real linear isometry
equivalence `complexEquivEuclidean2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` and proves that
`EuclideanGeometry.angle` and `minimaxAngle` are identically preserved across `ℂ` and
`EuclideanSpace ℝ (Fin 2)`.
-/

open scoped Real EuclideanGeometry

namespace Erdos504

/-- Explicit real linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def complexEquivEuclidean2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun z => WithLp.toLp 2 ![z.re, z.im]
    invFun := fun v => ⟨v 0, v 1⟩
    map_add' := fun z w => by
      ext i; fin_cases i <;> simp
    map_smul' := fun r z => by
      ext i; fin_cases i <;> simp
    left_inv := fun z => by
      apply Complex.ext <;> simp
    right_inv := fun v => by
      ext i; fin_cases i <;> simp
    norm_map' := fun z => by
      change ‖WithLp.toLp 2 ![z.re, z.im]‖ = ‖z‖
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      rw [Complex.norm_def, Complex.normSq_apply]
      ring_nf }

/-- The linear isometry `complexEquivEuclidean2` preserves Euclidean angles verbatim. -/
theorem angle_complexEquivEuclidean2 (x z y : ℂ) :
    EuclideanGeometry.angle (complexEquivEuclidean2 x) (complexEquivEuclidean2 z)
      (complexEquivEuclidean2 y) = EuclideanGeometry.angle x z y := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub, ← map_sub, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map]

/-- Minimax angle defined directly on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def minimaxAngleR2 (N : ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc 0 π ∧
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        α ≤ EuclideanGeometry.angle x z y}

/-- Exact equivalence between the `ℂ` and `EuclideanSpace ℝ (Fin 2)` definitions of `α_N`. -/
theorem minimaxAngle_eq_minimaxAngleR2 (N : ℕ) : minimaxAngle N = minimaxAngleR2 N := by
  classical
  unfold minimaxAngle minimaxAngleR2
  congr 1
  ext α
  constructor
  · rintro ⟨hIcc, hC⟩
    refine ⟨hIcc, fun S hS => ?_⟩
    let SC : Finset ℂ := S.image complexEquivEuclidean2.symm
    have hSC : SC.card = N := by
      rw [Finset.card_image_of_injective _ complexEquivEuclidean2.symm.injective, hS]
    obtain ⟨x, hx, z, hz, y, hy, hxz, hyz, hxy, hang⟩ := hC SC hSC
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    refine ⟨x', hx', z', hz', y', hy',
      fun h => hxz (congrArg _ h), fun h => hyz (congrArg _ h), fun h => hxy (congrArg _ h), ?_⟩
    have hmap := angle_complexEquivEuclidean2 (complexEquivEuclidean2.symm x')
      (complexEquivEuclidean2.symm z') (complexEquivEuclidean2.symm y')
    simp only [LinearIsometryEquiv.apply_symm_apply] at hmap
    rwa [hmap]
  · rintro ⟨hIcc, hR2⟩
    refine ⟨hIcc, fun S hS => ?_⟩
    let SR : Finset (EuclideanSpace ℝ (Fin 2)) := S.image complexEquivEuclidean2
    have hSR : SR.card = N := by
      rw [Finset.card_image_of_injective _ complexEquivEuclidean2.injective, hS]
    obtain ⟨x, hx, z, hz, y, hy, hxz, hyz, hxy, hang⟩ := hR2 SR hSR
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    refine ⟨x', hx', z', hz', y', hy',
      fun h => hxz (congrArg _ h), fun h => hyz (congrArg _ h), fun h => hxy (congrArg _ h), ?_⟩
    rwa [angle_complexEquivEuclidean2] at hang

end Erdos504
