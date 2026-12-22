module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Prod

/-! # The cone of a comparison of three-term complexes -/

public noncomputable section

namespace GorensteinSymmetry.Part23

universe u

variable {R P₀ P₁ P₂ Q₀ Q₁ Q₂ : Type u} [Ring R]
variable [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
variable [AddCommGroup P₂] [Module R P₂] [AddCommGroup Q₀] [Module R Q₀]
variable [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂] [Module R Q₂]

variable (d₁ : P₁ →ₗ[R] P₀) (d₂ : P₂ →ₗ[R] P₁)
variable (e₁ : Q₁ →ₗ[R] Q₀) (e₂ : Q₂ →ₗ[R] Q₁)
variable (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁) (f₂ : P₂ →ₗ[R] Q₂)

/-- The cone differential onto its bottom term. -/
@[expose] def comparisonConeD₁ : Q₁ × P₀ →ₗ[R] Q₀ :=
  e₁.comp (LinearMap.fst R Q₁ P₀) + f₀.comp (LinearMap.snd R Q₁ P₀)

/-- The middle cone differential. -/
@[expose] def comparisonConeD₂ : Q₂ × P₁ →ₗ[R] Q₁ × P₀ :=
  (e₂.comp (LinearMap.fst R Q₂ P₁) + f₁.comp (LinearMap.snd R Q₂ P₁)).prod
    (- d₁.comp (LinearMap.snd R Q₂ P₁))

/-- The cone differential from the top term. -/
@[expose] def comparisonConeD₃ : P₂ →ₗ[R] Q₂ × P₁ := f₂.prod (-d₂)

/-- Surjectivity in degree zero makes the cone differential onto the bottom term surjective. -/
theorem comparisonConeD₁_surjective
    (h₀ : ∀ y : Q₀, ∃ x : P₀, ∃ z : Q₁, e₁ z + f₀ x = y) :
    Function.Surjective (comparisonConeD₁ e₁ f₀) := fun y ↦ by
  obtain ⟨x, z, h⟩ := h₀ y
  exact ⟨(z, x), h⟩

/-- Injectivity in degree zero and surjectivity in degree one give exactness
at the first positive degree of the cone. -/
theorem comparisonCone_exact₁
    (hQ : ∀ y, e₁ (e₂ y) = 0) (h₁ : ∀ x, e₁ (f₁ x) = f₀ (d₁ x))
    (h₀inj : ∀ x, f₀ x ∈ LinearMap.range e₁ → x ∈ LinearMap.range d₁)
    (h₁surj : ∀ y, e₁ y = 0 → ∃ x, d₁ x = 0 ∧ ∃ z, e₂ z + f₁ x = y) :
    Function.Exact (comparisonConeD₂ d₁ e₂ f₁) (comparisonConeD₁ e₁ f₀) := by
  rintro ⟨y, p⟩
  change e₁ y + f₀ p = 0 ↔ ∃ x : Q₂ × P₁, (e₂ x.1 + f₁ x.2, -d₁ x.2) = (y, p)
  constructor
  · intro h
    have hp : f₀ p = e₁ (-y) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right h
    obtain ⟨x, hx⟩ := h₀inj p ⟨-y, hp.symm⟩
    have hs : e₁ (y + f₁ x) = 0 := by rw [map_add, h₁, hx, h]
    obtain ⟨q, hq, z, hz⟩ := h₁surj (y + f₁ x) hs
    refine ⟨(z, q - x), Prod.ext ?_ ?_⟩
    · change e₂ z + f₁ (q - x) = y
      rw [map_sub, ← add_sub_assoc, hz, add_sub_cancel_right]
    · change -d₁ (q - x) = p
      rw [map_sub, hq, hx, zero_sub, neg_neg]
  · rintro ⟨⟨z, x⟩, h⟩
    have hleft : e₂ z + f₁ x = y := congrArg Prod.fst h
    have hright : -d₁ x = p := congrArg Prod.snd h
    rw [← hleft, ← hright, map_add, map_neg, hQ, zero_add, h₁, add_neg_cancel]

/-- Injectivity in degree one and surjectivity in degree two give exactness
at the degree-two term of the cone. -/
theorem comparisonCone_exact₂
    (hP : ∀ x, d₁ (d₂ x) = 0) (h₂ : ∀ x, e₂ (f₂ x) = f₁ (d₂ x))
    (h₁inj : ∀ x, d₁ x = 0 → f₁ x ∈ LinearMap.range e₂ → x ∈ LinearMap.range d₂)
    (h₂surj : ∀ y, e₂ y = 0 → ∃ x, d₂ x = 0 ∧ f₂ x = y) :
    Function.Exact (comparisonConeD₃ d₂ f₂) (comparisonConeD₂ d₁ e₂ f₁) := by
  rintro ⟨y, p⟩
  change (e₂ y + f₁ p, -d₁ p) = (0, 0) ↔ ∃ x : P₂, (f₂ x, -d₂ x) = (y, p)
  constructor
  · intro h
    have hleft : e₂ y + f₁ p = 0 := congrArg Prod.fst h
    have hright : -d₁ p = 0 := congrArg Prod.snd h
    have hp : f₁ p = e₂ (-y) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right hleft
    obtain ⟨x, hx⟩ := h₁inj p (neg_eq_zero.mp hright) ⟨-y, hp.symm⟩
    have hs : e₂ (y + f₂ x) = 0 := by rw [map_add, h₂, hx, hleft]
    obtain ⟨q, hq, hz⟩ := h₂surj (y + f₂ x) hs
    refine ⟨q - x, Prod.ext ?_ ?_⟩
    · change f₂ (q - x) = y
      rw [map_sub, hz, add_sub_cancel_right]
    · change -d₂ (q - x) = p
      rw [map_sub, hq, hx, zero_sub, neg_neg]
  · rintro ⟨x, h⟩
    have hleft : f₂ x = y := congrArg Prod.fst h
    have hright : -d₂ x = p := congrArg Prod.snd h
    rw [← hleft, ← hright, map_neg, map_neg, hP, neg_zero, neg_zero, h₂, add_neg_cancel]

end GorensteinSymmetry.Part23
