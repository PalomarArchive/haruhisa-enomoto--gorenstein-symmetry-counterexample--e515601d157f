module

public import GorensteinSymmetry.Part23.MatrixSubstitution
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Objects omitted by the differential graded matrix substitution

The representation of a substituted cohomology group as a product of vertex
spaces rules out objects with one-dimensional cohomology in any degree. -/

@[expose] public section

open CategoryTheory DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

/-- When each input label occurs at each output vertex and there are at least
two output vertices, the substituted space cannot have dimension one. The
input spaces can have arbitrary dimension. -/
private theorem isEmpty_linearEquiv_field_of_repeated_spaces
    {k ι ν : Type*} [Field k] [Nontrivial ν] {C : ν → Type*}
    (label : ∀ v, C v → ι) (hlabel : ∀ v, Function.Surjective (label v))
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] :
    IsEmpty (((v : ν) → (c : C v) → W (label v c)) ≃ₗ[k] k) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let M := (v : ν) → (c : C v) → W (label v c)
  let : Module.Finite k M := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let z : M := e.symm 1
  have hz : z ≠ 0 := by simp [z]
  obtain ⟨v, c, hvc⟩ : ∃ v c, z v c ≠ 0 := by
    by_contra! h
    exact hz (funext fun v ↦ funext (h v))
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨d, hd⟩ := hlabel w (label v c)
  let transport : W (label w d) ≃ₗ[k] W (label v c) := LinearEquiv.cast hd
  let q₁ : M →ₗ[k] W (label v c) :=
    (LinearMap.proj (φ := fun c ↦ W (label v c)) c).comp (LinearMap.proj v)
  let q₂ : M →ₗ[k] W (label v c) :=
    transport.toLinearMap.comp
      ((LinearMap.proj (φ := fun d ↦ W (label w d)) d).comp (LinearMap.proj w))
  let q := q₁.prod q₂
  have hq : Function.Surjective q := by
    intro ⟨a, b⟩
    let fv : (c : C v) → W (label v c) := Function.update 0 c a
    let fw : (d : C w) → W (label w d) := Function.update 0 d (transport.symm b)
    let x : M := Function.update (Function.update (0 : M) v fv) w fw
    refine ⟨x, ?_⟩
    have h₁ : q₁ x = a := by
      change x v c = a
      dsimp only [x, fv]
      rw [Function.update_of_ne hw.symm, Function.update_self, Function.update_self]
    have h₂ : q₂ x = b := by
      change transport (x w d) = b
      dsimp only [x, fw]
      rw [Function.update_self, Function.update_self, LinearEquiv.apply_symm_apply]
    exact Prod.ext h₁ h₂
  let : Module.Finite k (W (label v c)) :=
    Module.Finite.of_surjective q₁ (fun a ↦ by
      obtain ⟨x, hx⟩ := hq (a, 0)
      exact ⟨x, congrArg Prod.fst hx⟩)
  let : Nontrivial (W (label v c)) := ⟨⟨z v c, 0, hvc⟩⟩
  have hpos := (Module.finrank_pos_iff_of_free k (W (label v c))).mpr (inferInstance : Nontrivial (W (label v c)))
  have hr := LinearMap.finrank_le_finrank_of_surjective hq
  have he : Module.finrank k M = 1 := e.finrank_eq.trans (Module.finrank_self k)
  change Module.finrank k (W (label v c) × W (label v c)) ≤ Module.finrank k M at hr
  rw [Module.finrank_prod, he] at hr
  omega

universe u

/-- Positive vertex multiplicities force the image of the derived substitution
to miss every object with one-dimensional cohomology in degree `n`.
The source object can be unbounded. -/
theorem DGMatrixSubst.isEmpty_iso_of_oneDimensionalCohomology
    {k : Type u} [Field k] {T : FreeGradedQuiverDGA k} [Nontrivial T.V]
    (S : DGMatrixSubst T) (hpos : ∀ v i, 0 < S.mult v i)
    (X Y : derivedCategory' T.toDGA) (n : ℤ)
    (hY : (cohomologyFunctor T.toDGA n).obj Y ≅ ModuleCat.of k k) :
    IsEmpty ((DifferentialGraded.Bimodule.derivedTensorFunctor S.P_T).obj X ≅ Y) := by
  refine ⟨fun h ↦ ?_⟩
  let Q := (quasiIsomorphisms' T.toDGA).Q
  let M := (Q.objPreimage X).as
  let eX : (toDerivedCategory T.toDGA).obj M ≅ X := Q.objObjPreimageIso X
  let f := DifferentialGraded.Bimodule.derivedTensorFunctor S.P_T
  let e₁ := (cohomologyFunctor T.toDGA n).mapIso (f.mapIso eX ≪≫ h)
  let e₂ := (S.cohomology_derivedTensor_P_T_iso M n).symm ≪≫ e₁ ≪≫ hY
  let e₃ := (S.matrixSubstGradedCohomologyEquiv M n).symm.trans e₂.toLinearEquiv
  exact (isEmpty_linearEquiv_field_of_repeated_spaces
    (fun v (c : CopyIdx T S.mult v) ↦ c.1)
    (fun v i ↦ ⟨⟨i, ⟨0, hpos v i⟩⟩, rfl⟩)
    (fun i ↦ ↥(DGMatrixSubst.cohomologyVertexSubmodule M n i))).false e₃

end GorensteinSymmetry.Part23
