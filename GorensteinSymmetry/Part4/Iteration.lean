module

public import GorensteinSymmetry.Part4.RoofsAndRetracts

/-! # The correction iteration

Let `E` assign an object to each state, and suppose every map `u : A ⟶ E s` from a factor `A`
can be realised as the first map of a distinguished triangle `A ⟶ E s ⟶ E s' ⟶ A⟦1⟧` for a new
state `s'`. If the fibre of a map `α : E s ⟶ Ω` is a finite successive extension of factors, then
finitely many such steps give a state whose map to `Ω` is invertible. Each step peels off the
first factor of the filtration by the octahedral axiom. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}

/-- **The correction iteration.** -/
theorem exists_isIso_of_successiveExtN {σ : Type*} (E : σ → derivedCategory' C)
    {F : derivedCategory' C → Prop} {Ω : derivedCategory' C}
    (step : ∀ (s : σ) (A : derivedCategory' C), F A → ∀ u : A ⟶ E s,
      ∃ (s' : σ) (v : E s ⟶ E s') (w : E s' ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk u v w ∈ distTriang (derivedCategory' C))
    (n : ℕ) : ∀ (s : σ) (N : derivedCategory' C) (ι : N ⟶ E s) (α : E s ⟶ Ω)
      (δ : Ω ⟶ N⟦(1 : ℤ)⟧), Triangle.mk ι α δ ∈ distTriang (derivedCategory' C) →
      SuccessiveExtN k F n N → ∃ (s' : σ) (α' : E s' ⟶ Ω), IsIso α' := by
  induction n with
  | zero =>
    intro s N ι α δ hT hN
    cases hN with
    | zero h0 => exact ⟨s, α, (Triangle.isZero₁_iff_isIso₂ _ hT).1 h0⟩
  | succ n ih =>
    intro s N ι α δ hT hN
    cases hN with
    | ext f g h hTf hA hN' =>
      obtain ⟨s', v, w, hTu⟩ := step s _ hA (f ≫ ι)
      let oct := Triangulated.someOctahedron rfl hTf hT hTu
      exact ih s' _ oct.m₁ oct.m₃ _ oct.mem hN'

end GorensteinSymmetry.Part4
