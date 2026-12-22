module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Prod

/-! # Splitting a finite projective complex from the bottom -/

public noncomputable section

namespace GorensteinSymmetry.Part23

universe u

variable {R P Q : Type u} [Ring R]
variable [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- A surjection onto a projective module identifies its source with the
product of its kernel and target. -/
def splitProjectiveSurjection [Module.Projective R Q] (f : P →ₗ[R] Q) (hf : Function.Surjective f) :
    P ≃ₗ[R] LinearMap.ker f × Q := by
  let s := (Module.projective_lifting_property f LinearMap.id hf).choose
  have hs (x : Q) : f (s x) = x :=
    LinearMap.congr_fun (Module.projective_lifting_property f LinearMap.id hf).choose_spec x
  let p : P →ₗ[R] LinearMap.ker f := (LinearMap.id - s.comp f).codRestrict _ (fun x ↦ by
    change f (x - s (f x)) = 0
    rw [map_sub, hs, sub_self])
  refine { (p.prod f) with
    invFun := fun x ↦ x.1.1 + s x.2
    left_inv := fun x ↦ by change x - s (f x) + s (f x) = x; exact sub_add_cancel _ _
    right_inv := ?_ }
  intro x
  have h : f (x.1.1 + s x.2) = x.2 := by rw [map_add, LinearMap.mem_ker.mp x.1.2, hs, zero_add]
  apply Prod.ext
  · apply Subtype.ext
    change x.1.1 + s x.2 - s (f (x.1.1 + s x.2)) = x.1.1
    rw [h, add_sub_cancel_right]
  · exact h

/-- The retraction of the kernel of a surjection onto a projective module. -/
def splitProjectiveSurjectionKer [Module.Projective R Q] (f : P →ₗ[R] Q) (hf : Function.Surjective f) :
    P →ₗ[R] LinearMap.ker f :=
  (LinearMap.fst R _ Q).comp (splitProjectiveSurjection f hf).toLinearMap

theorem splitProjectiveSurjectionKer_retract [Module.Projective R Q] (f : P →ₗ[R] Q)
    (hf : Function.Surjective f) (x : LinearMap.ker f) : splitProjectiveSurjectionKer f hf x.1 = x := by
  apply Subtype.ext
  change x.1 - (Module.projective_lifting_property f LinearMap.id hf).choose (f x.1) = x.1
  rw [LinearMap.mem_ker.mp x.2, map_zero, sub_zero]

/-- The kernel of a surjection between projectives is projective. -/
theorem projective_ker_of_surjective [Module.Projective R P] [Module.Projective R Q]
    (f : P →ₗ[R] Q) (hf : Function.Surjective f) : Module.Projective R (LinearMap.ker f) :=
  Module.Projective.of_split (LinearMap.ker f).subtype (splitProjectiveSurjectionKer f hf)
    (LinearMap.ext (splitProjectiveSurjectionKer_retract f hf))

variable {P₀ P₁ P₂ P₃ : Type u}
variable [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
variable [AddCommGroup P₂] [Module R P₂] [AddCommGroup P₃] [Module R P₃]

private def corestrictExact (f : P₂ →ₗ[R] P₁) (g : P₁ →ₗ[R] P₀) (h : Function.Exact f g) :
    P₂ →ₗ[R] LinearMap.ker g :=
  f.codRestrict _ (fun x ↦ LinearMap.mem_ker.mpr ((h (f x)).mpr ⟨x, rfl⟩))

private theorem corestrictExact_surjective (f : P₂ →ₗ[R] P₁) (g : P₁ →ₗ[R] P₀) (h : Function.Exact f g) :
    Function.Surjective (corestrictExact f g h) := fun x ↦ by
  obtain ⟨y, hy⟩ := (h x.1).mp (LinearMap.mem_ker.mp x.2)
  exact ⟨y, Subtype.ext hy⟩

private def corestrictExactKerEquiv (f : P₂ →ₗ[R] P₁) (g : P₁ →ₗ[R] P₀) (h : Function.Exact f g) :
    LinearMap.ker (corestrictExact f g h) ≃ₗ[R] LinearMap.ker f where
  toFun x := ⟨x.1, LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.2))⟩
  invFun x := ⟨x.1, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exactness below the top gives a retraction onto the top cycles of a
projective complex and an alternating-sum equivalence of its terms. -/
theorem splitTopOfProjectiveComplex
    [Module.Projective R P₀] [Module.Projective R P₁] [Module.Projective R P₂]
    (d₁ : P₁ →ₗ[R] P₀) (d₂ : P₂ →ₗ[R] P₁) (d₃ : P₃ →ₗ[R] P₂)
    (h₁ : Function.Surjective d₁) (h₂ : Function.Exact d₂ d₁) (h₃ : Function.Exact d₃ d₂) :
    (∃ p : P₃ →ₗ[R] LinearMap.ker d₃, ∀ x : LinearMap.ker d₃, p x.1 = x) ∧
      Nonempty ((P₃ × P₁) ≃ₗ[R] ((LinearMap.ker d₃ × P₂) × P₀)) := by
  let : Module.Projective R (LinearMap.ker d₁) := projective_ker_of_surjective d₁ h₁
  let b := corestrictExact d₂ d₁ h₂
  have hb := corestrictExact_surjective d₂ d₁ h₂
  let : Module.Projective R (LinearMap.ker b) := projective_ker_of_surjective b hb
  let e := corestrictExactKerEquiv d₂ d₁ h₂
  let : Module.Projective R (LinearMap.ker d₂) := Module.Projective.of_equiv' e
  let c := corestrictExact d₃ d₂ h₃
  have hc := corestrictExact_surjective d₃ d₂ h₃
  let e' := corestrictExactKerEquiv d₃ d₂ h₃
  refine ⟨⟨e'.toLinearMap.comp (splitProjectiveSurjectionKer c hc), fun x ↦ ?_⟩, ?_⟩
  · change e' (splitProjectiveSurjectionKer c hc (e'.symm x).1) = x
    rw [splitProjectiveSurjectionKer_retract, LinearEquiv.apply_symm_apply]
  · let E₁ := splitProjectiveSurjection d₁ h₁
    let E₂ : P₂ ≃ₗ[R] LinearMap.ker d₂ × LinearMap.ker d₁ :=
      (splitProjectiveSurjection b hb).trans (e.prodCongr (LinearEquiv.refl R (LinearMap.ker d₁)))
    let E₃ : P₃ ≃ₗ[R] LinearMap.ker d₃ × LinearMap.ker d₂ :=
      (splitProjectiveSurjection c hc).trans (e'.prodCongr (LinearEquiv.refl R (LinearMap.ker d₂)))
    let middle : ((LinearMap.ker d₃ × LinearMap.ker d₂) × (LinearMap.ker d₁ × P₀)) ≃ₗ[R]
        ((LinearMap.ker d₃ × P₂) × P₀) := {
      toFun x := ((x.1.1, E₂.symm (x.1.2, x.2.1)), x.2.2)
      invFun x := ((x.1.1, (E₂ x.1.2).1), (E₂ x.1.2).2, x.2)
      left_inv x := by simp
      right_inv x := by simp
      map_add' x y := Prod.ext (Prod.ext rfl (map_add E₂.symm (x.1.2, x.2.1) (y.1.2, y.2.1))) rfl
      map_smul' a x := Prod.ext (Prod.ext rfl (map_smul E₂.symm a (x.1.2, x.2.1))) rfl }
    exact ⟨(E₃.prodCongr E₁).trans middle⟩

end GorensteinSymmetry.Part23
