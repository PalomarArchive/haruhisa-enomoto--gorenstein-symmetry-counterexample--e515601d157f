module

public import GorensteinSymmetry.Part4.ErrorThick
public import GorensteinSymmetry.Part4.Iteration
public import GorensteinSymmetry.Part4.FinalAssembly

/-! # The Part 4 output from a correction system

A *correction system* consists of states `s`, each with a `(B, B)`-bimodule `X s` satisfying the
compactness and intertwining hypotheses of `nonempty_part4Output`, and an object `E s` of
`D(Lᵒᵖ ⊗ B)` whose restriction to `B` is `G_s (j f L)`. A step realizes every map
`u : A ⟶ E s` from a shift of an indecomposable summand of `Q = Lᵒᵖ ⊠ P` as the first map of a
distinguished triangle `A ⟶ E s ⟶ E s' ⟶ A⟦1⟧`. A base state comes with a map `α₀ : E s₀ ⟶ Ω`
between compact objects, inverted by `π ∘ res`, into an object whose restriction lies in the
image of `j`.

Then the fibre of `α₀` lies in `thick(Q)` (`thickObj_extLeft_of_isZero`), it is a finite
successive extension of such factors (retract removal), and the iteration gives a state with
`E s ≅ Ω`. So `G_s (j f L)` lies in the image of `j`, and `nonempty_part4Output` applies. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

/-- The test object `Q = Lᵒᵖ ⊠ P` of the final algebra. -/
abbrev Qobj (D : RelationBlockData k) : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA)) :=
  (extLeft D.L.toDGA (dga D.L.toDGA)).obj (kernP D.L.toDGA)

/-- The factors of the filtrations: shifts of indecomposable summands of `Q`. -/
def QFactor (D : RelationBlockData k)
    (A : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))) : Prop :=
  ∃ (P' : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))) (n : ℤ),
    IndecSummand (Qobj D) P' ∧ Nonempty (A ≅ P'⟦n⟧)

/-- **A correction system.** -/
structure CorrSystem (D : RelationBlockData k) where
  /-- The states. -/
  σ : Type (u + 1)
  /-- The bimodule of a state. -/
  X : σ → Bimodule (dga D.L.toDGA) (dga D.L.toDGA)
  hG : ∀ s, IsCompactObject.{u} ((derivedTensorFunctor (X s)).obj
    ((toDerivedCategory' (dga D.L.toDGA)).obj (regularModule _)))
  hF : ∀ s, IsCompactObject.{u}
    ((derivedHomData (dga D.L.toDGA) (dga D.L.toDGA) (X s).rightModule
      (X s).leftAction).functor.obj ((toDerivedCategory' (dga D.L.toDGA)).obj (regularModule _)))
  θ : ∀ s, derivedTensorFunctor (X s) ⋙ derivedTensorFunctor (colsB D.L.toDGA) ≅
      derivedTensorFunctor (colsB D.L.toDGA) ⋙ substG D
  /-- The error object of a state. -/
  E : σ → derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))
  hE : ∀ s, (resB_LB D.L.toDGA (dga D.L.toDGA)).obj (E s) ≅
    (derivedTensorFunctor (X s)).obj ((jf D).obj ((toDerivedCategory' D.L.toDGA).obj
      (regularModule _)))
  step : ∀ (s : σ) (A : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))),
    QFactor D A → ∀ u : A ⟶ E s,
      ∃ (s' : σ) (v : E s ⟶ E s') (w : E s' ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk u v w ∈ distTriang _
  hQpos : ∀ i : ℤ, 0 < i → Subsingleton (Qobj D ⟶ (Qobj D)⟦i⟧)
  hQfin : FiniteDimensional k (Qobj D ⟶ Qobj D)
  s₀ : σ
  Ω : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))
  hΩ : kernOrth D.L.toDGA ((resB_LB D.L.toDGA (dga D.L.toDGA)).obj Ω)
  α₀ : E s₀ ⟶ Ω
  hα₀ : IsIso ((derivedTensorFunctor (colsB D.L.toDGA)).map
    ((resB_LB D.L.toDGA (dga D.L.toDGA)).map α₀))
  hE₀ : IsCompactObject.{u} (E s₀)
  hΩc : IsCompactObject.{u} Ω

variable {D : RelationBlockData k}

/-- **A correction system gives the Part 4 output.** -/
theorem nonempty_part4Output_of_corrSystem (C : CorrSystem D) :
    Nonempty (Part5.Part4Output k) := by
  let L := D.L.toDGA
  let B := dga L
  let res := resB_LB L B
  let π := derivedTensorFunctor (colsB L)
  -- The fibre of `α₀`.
  obtain ⟨Cα, g, h, hT⟩ := distinguished_cocone_triangle C.α₀
  let N₀ := Cα⟦(-1 : ℤ)⟧
  have hT' := inv_rot_of_distTriang _ hT
  have hN₀c : IsCompactObject.{u} N₀ :=
    isCompactObject_shift (isCompactObject_obj₃ _ hT C.hE₀ C.hΩc) (-1)
  have hN₀π : IsZero (π.obj (res.obj N₀)) :=
    (Triangle.isZero₁_iff_isIso₂ _ (π.map_distinguished _ (res.map_distinguished _ hT'))).2
      C.hα₀
  have hthick : Part5.thickObj k (Qobj D) N₀ :=
    thickObj_extLeft_of_isZero (colsB L) (kernP L) (isCompactObject_kernP (L := L))
      (fun Z hZ hπZ ↦ isZero_of_kernP_orth_of_π Z hZ hπZ) (isZero_π_kernP (L := L)) hN₀c hN₀π
  obtain ⟨n, hn⟩ := exists_successiveExtN_of_mem_thickObj C.hQpos C.hQfin hthick
  obtain ⟨s, α, hα⟩ := exists_isIso_of_successiveExtN C.E (F := QFactor D)
    (fun s A hA u ↦ C.step s A hA u) n C.s₀ N₀ _ C.α₀ _ hT' hn
  refine nonempty_part4Output D (C.X s) (C.hG s) (C.hF s) (C.θ s) ?_
  exact (kernOrth L).prop_of_iso ((C.hE s).symm ≪≫ res.mapIso (asIso α)).symm C.hΩ

end GorensteinSymmetry.Part4
