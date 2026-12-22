module

public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHom
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Internal Hom between finite-dimensional modules is finite-dimensional -/

@[expose] public noncomputable section

open DifferentialGradedModule

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {A B : DifferentialGradedAlgebra.{u, u} k}
  {N P : DifferentialGradedModule.{u, u, u} B} {L : BimoduleStructure A B N}

/-- **A presentation of `Hom^•_B(N, P)` is finite-dimensional** when `N` and `P` are. -/
theorem HomModuleData.finiteDimensional (H : HomModuleData A B N P L)
    [FiniteDimensional k N.M] [FiniteDimensional k P.M] : FiniteDimensional k H.module.M := by
  classical
  let φ : ∀ n : ℤ, H.module.grading n →ₗ[k] (N.M →ₗ[k] P.M) := fun n ↦
    (homogeneousMapSubmodule B N P n).subtype ∘ₗ (H.homogeneousEquiv n).toLinearMap
  let Φ : H.module.M →ₗ[k] (N.M →ₗ[k] P.M) :=
    DirectSum.toModule k ℤ _ φ ∘ₗ (DirectSum.decomposeLinearEquiv H.module.grading).toLinearMap
  refine Module.Finite.of_injective Φ ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  set S := (DirectSum.decompose H.module.grading f).support
  have hΦ : Φ f = ∑ m ∈ S, φ m (DirectSum.decompose H.module.grading f m) := by
    change DirectSum.toModule k ℤ _ φ (DirectSum.decompose H.module.grading f) = _
    conv_lhs => rw [← DirectSum.sum_support_of (DirectSum.decompose H.module.grading f)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact DirectSum.toModule_lof k m _
  -- every homogeneous component vanishes
  have hcomp : ∀ n, φ n (DirectSum.decompose H.module.grading f n) = 0 := by
    intro n
    refine LinearMap.ext fun x ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn N.grading with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.zero_apply, add_zero]
    | @homogeneous p x =>
      have hmem : ∀ m, φ m (DirectSum.decompose H.module.grading f m) (x : N.M) ∈
          P.grading (p + m) := fun m ↦
        ((H.homogeneousEquiv m) (DirectSum.decompose H.module.grading f m)).property.1 p _ x.2
      have h0 : (∑ m ∈ S, φ m (DirectSum.decompose H.module.grading f m)) (x : N.M) = 0 := by
        rw [← hΦ, hf, LinearMap.zero_apply]
      rw [LinearMap.sum_apply] at h0
      let pr : P.M →ₗ[k] P.M := (P.grading (p + n)).subtype ∘ₗ
        DirectSum.component k ℤ (fun i ↦ P.grading i) (p + n) ∘ₗ
          (DirectSum.decomposeLinearEquiv P.grading).toLinearMap
      have hpr : ∀ z, pr z = (DirectSum.decompose P.grading z (p + n) : P.M) := fun _ ↦ rfl
      have h1 := congrArg pr h0
      rw [map_sum, map_zero] at h1
      rw [Finset.sum_eq_single n] at h1
      · rwa [hpr, DirectSum.decompose_of_mem_same _ (hmem n)] at h1
      · intro m _ hmn
        rw [hpr, DirectSum.decompose_of_mem_ne _ (hmem m) (fun h ↦ hmn (by omega))]
      · intro hn
        rw [DFinsupp.notMem_support_iff.mp hn, map_zero, LinearMap.zero_apply, map_zero]
  have hz : ∀ n, DirectSum.decompose H.module.grading f n = 0 := by
    intro n
    have h := hcomp n
    have : (H.homogeneousEquiv n) (DirectSum.decompose H.module.grading f n) = 0 :=
      Subtype.ext h
    simpa using this
  have : DirectSum.decompose H.module.grading f = 0 := DFinsupp.ext hz
  rw [← (DirectSum.decompose H.module.grading).symm_apply_apply f, this]
  exact DirectSum.decompose_symm_zero (ℳ := H.module.grading)

end GorensteinSymmetry.Part4
