module

public import GorensteinSymmetry.Part4.CorrectionAssembly
public import GorensteinSymmetry.Part4.QFactorStrict
public import GorensteinSymmetry.Part4.StepTarget
public import GorensteinSymmetry.Part4.ThetaStep
public import GorensteinSymmetry.Part4.BaseMap
public import GorensteinSymmetry.Part4.QObjHom

/-! # The correction system

A state together with its intertwining isomorphism `θ` is a step state (`TState`). A correction
step (`exists_step`) takes `u : A → E` with `A` a `Q`-factor, makes `u` strict
(`exists_strict_of_qFactor`), solves `w ≫ β = γ` strictly (`exists_strict_target`), and passes
to the kernel of `Z ⊕ C → R^* ⊠ K` (`cylState`), whose error object completes `u` to a
distinguished triangle (`exists_distTriang_of_strict`) and which carries `θ` along
(`thetaStep`). The base state and the correction step give a system for any relation block data. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

variable (D : RelationBlockData k) in
/-- A state with its intertwining isomorphism. -/
structure TState where
  /-- The state. -/
  s : State D
  /-- `G_X ⋙ π ≅ π ⋙ G`. -/
  θ : derivedTensorFunctor s.X ⋙ derivedTensorFunctor (colsB D.L.toDGA) ≅
    derivedTensorFunctor (colsB D.L.toDGA) ⋙ substG D

variable {D : RelationBlockData k}

/-- **The correction step.** -/
theorem exists_step (t : TState D)
    (A : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))) (hA : QFactor D A)
    (u : A ⟶ t.s.E) :
    ∃ (t' : TState D) (v : t.s.E ⟶ t'.s.E) (w : t'.s.E ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang _ := by
  obtain ⟨_, R, hRc, hRπ, φ, ũ, hu⟩ := exists_strict_of_qFactor
    (N := (tensorFunctor _ _).obj (HZ (Vb D) t.s.Z)) hA u
  obtain ⟨K, b, w, hK, hKc, hb, hw⟩ := exists_strict_target t.s hRc ũ
  have : FiniteDimensional k R.M := hRc.finiteDimensional
  obtain ⟨E⟩ := nonempty_kBasis R
  obtain ⟨w₀, hT⟩ := exists_distTriang_of_strict E φ ũ b hK hb w hw
  subst hu
  exact ⟨⟨cylState t.s hK hKc (rhoW E t.s.Z w),
    thetaStep t.s hK hKc (rhoW E t.s.Z w) hRc.kProj hRπ t.θ⟩, _, w₀, hT⟩

variable (D) in
/-- **The correction system.** -/
def corrSystem : CorrSystem D where
  σ := TState D
  X t := t.s.X
  hG t := t.s.hG
  hF t := t.s.hF
  θ t := t.θ
  E t := t.s.E
  hE t := t.s.hEIso
  step := exists_step
  hQpos := qobj_pos D
  hQfin := qobj_fin D
  s₀ := ⟨state₀ D, theta₀ D⟩
  Ω := Ω₀ D
  hΩ := hΩ₀ D
  α₀ := alpha₀ D
  hα₀ := hα₀ D
  hE₀ := hE₀ D
  hΩc := hΩc₀ D

end GorensteinSymmetry.Part4
