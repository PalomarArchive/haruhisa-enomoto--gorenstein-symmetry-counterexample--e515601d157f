module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Surjectivity on kernels from dual comparison -/

public noncomputable section

namespace GorensteinSymmetry.Part23

universe u

variable {k U V X Y : Type u} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
variable [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- Restriction of a linear comparison to the kernels of the differentials. -/
@[expose] def restrictComparisonToKernels (d₁ : U →ₗ[k] X) (d₂ : V →ₗ[k] Y) (c : U →ₗ[k] V)
    (hc : ∀ x ∈ LinearMap.ker d₁, c x ∈ LinearMap.ker d₂) : LinearMap.ker d₁ →ₗ[k] LinearMap.ker d₂ :=
  (c.comp (LinearMap.ker d₁).subtype).codRestrict _ (fun x ↦ hc x.1 x.2)

/-- If pulling back a cocycle to a coboundary forces it to be a coboundary,
then the original linear map is surjective on the kernels. -/
theorem restrictComparisonToKernels_surjective
    (d₁ : U →ₗ[k] X) (d₂ : V →ₗ[k] Y) (c : U →ₗ[k] V)
    (hc : ∀ x ∈ LinearMap.ker d₁, c x ∈ LinearMap.ker d₂)
    (h : ∀ f : Module.Dual k V, c.dualMap f ∈ LinearMap.range d₁.dualMap →
      f ∈ LinearMap.range d₂.dualMap) :
    Function.Surjective (restrictComparisonToKernels d₁ d₂ c hc) := by
  let C := restrictComparisonToKernels d₁ d₂ c hc
  apply LinearMap.dualMap_injective_iff.mp
  change Function.Injective C.dualMap
  apply (injective_iff_map_eq_zero C.dualMap).mpr
  intro f hf
  let F := Subspace.dualLift (LinearMap.ker d₂) f
  have hF : c.dualMap F ∈ LinearMap.range d₁.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    have hz := LinearMap.congr_fun hf ⟨x, hx⟩
    change f (C ⟨x, hx⟩) = 0 at hz
    change F (c x) = 0
    exact (Subspace.dualLift_of_subtype (C ⟨x, hx⟩)).trans hz
  have hzero := h F hF
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator] at hzero
  apply LinearMap.ext
  intro x
  rw [← Subspace.dualLift_of_subtype (φ := f) x]
  exact hzero x.1 x.2

end GorensteinSymmetry.Part23
