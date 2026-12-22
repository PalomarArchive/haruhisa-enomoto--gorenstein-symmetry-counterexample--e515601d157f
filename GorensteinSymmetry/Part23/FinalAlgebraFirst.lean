module

public import GorensteinSymmetry.Part23.GeneratorExtensionSubst
public import GorensteinSymmetry.Part23.ReducedProjMaps
public import GorensteinSymmetry.Part23.ReducedBoundary
public import GorensteinSymmetry.Part23.RelationBlockInput

/-! # The first generator attachment

The block elimination gives projective bimodules `H` and `W`. Adjoining the
summands of `H` to the relation algebra in degree minus one, with zero
differential, gives an algebra `L₁` whose reduced diagonal in degree minus two
is the relation term together with `H`. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra

universe u

variable (k : Type u) [Field k]

instance instFiniteRelationV : Finite (relationDGA k).V := inferInstanceAs (Finite Vertex)

instance instFiniteRelationG : Finite (relationDGA k).G := inferInstanceAs (Finite RelationGenerator)

/-- The data chosen for the block elimination of the relation algebra. -/
structure RelationBlockData where
  J : Submodule (relationEnv k) (relationProjectiveCycles k)
  hJ : J.comap (relationProjectiveCycleMap k) = relationGammaCycleSubmodule k J
  U : ProjSpec
  S : ProjSpec
  e : relationProjectiveDiscrepancy k ≃ₗ[relationEnv k] ProjBimod (relationVertexIdempotents k) U
  q : relationProjectiveGammaCycles k ≃ₗ[relationEnv k]
    relationProjectiveDiscrepancy k × relationProjectiveCycles k
  hq : ∀ x, (q x).2 = relationProjectiveCycleMap k x
  p : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] J
  hp : Function.Surjective p
  /-- A block elimination of the resulting input, kept abstract. -/
  res : BlockElimResult (relationBlockElimInputOfClosure k J hJ U S e q hq p hp)

namespace GenExt

variable {k} {T : FreeGradedQuiverDGA k} (E : GenExt k T) {A : Type u} [Ring A] [Algebra k A]

lemma extHom_e (π : T.toDGA.Hom (degreeZero k A)) (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0) (v : T.V) :
    (E.extHom π hπ).toAlgebraHom (PathAlg.e (k := k) (Q := E.quiver) v) =
      π.toAlgebraHom (PathAlg.e (k := k) v) := by
  rw [extHom_apply, E.retr_e]

end GenExt

namespace RelationBlockData

variable {k} (D : RelationBlockData k)

abbrev input : BlockElimInput k :=
  relationBlockElimInputOfClosure k D.J D.hJ D.U D.S D.e D.q D.hq D.p D.hp

abbrev result : BlockElimResult D.input := D.res

abbrev H : ProjSpec := D.result.H

abbrev W : ProjSpec := D.result.W

/-- Adjoin the summands of `H` in degree minus one with zero differential. -/
def E₁ : GenExt k (relationDGA k) where
  X := D.H.Idx
  src := D.H.src
  tgt := D.H.tgt
  deg _ := -1
  deg_neg _ := by norm_num
  dX _ := 0
  dX_corner _ := Submodule.zero_mem _
  dX_deg _ := Submodule.zero_mem _
  dX_cycle _ := map_zero _

/-- The algebra after the first attachment. -/
abbrev L₁ : FreeGradedQuiverDGA k := D.E₁.toDGA

lemma E₁_dX_quot (x : D.E₁.X) : (relationQuotHom k).toAlgebraHom (D.E₁.dX x) = 0 := map_zero _

/-- Its `H⁰` quotient. -/
abbrev π₁ : D.L₁.toDGA.Hom (degreeZero k (RelationH0 k)) :=
  D.E₁.extHom (relationQuotHom k) D.E₁_dX_quot

lemma isH0Quotient_π₁ : IsH0Quotient D.π₁ :=
  D.E₁.isH0Quotient_extHom _ _ (isH0Quotient_h0QuotHom _ _)

instance (priority := low) : Finite D.L₁.G := inferInstanceAs (Finite (RelationGenerator ⊕ D.H.Idx))

instance (priority := low) : Finite D.L₁.V := inferInstanceAs (Finite Vertex)

/-- The one-copy representation of `L₁`. -/
abbrev rep₁ : MatrixRep D.L₁ (degreeZero k (RelationH0 k)) := MatrixRep.ofHom D.L₁ D.π₁

lemma rep₁_idem (v : Vertex) (α : D.rep₁.Idx v) : (D.rep₁.idem α).val = relationVertex k v := by
  change D.π₁.toAlgebraHom (PathAlg.e v) = _
  rw [GenExt.extHom_e]
  exact relationReducedRep_idem k v

/-- The labels of its reduced cells. -/
def lab₁ : ReducedCellLabels k (relationVertexIdempotents k) D.rep₁ D.rep₁ where
  leftLabel v _ := v
  rightLabel v _ := v
  leftIdem v α := D.rep₁_idem v α
  rightIdem v α := D.rep₁_idem v α

lemma restrict_rep₁ : D.E₁.restrictRep D.rep₁ = relationReducedRep k :=
  D.E₁.restrictRep_ofHom_extHom _ _

/-- The inclusion of the reduced cells of the relation algebra. -/
def ι₁ : CellCarrier (relationDGA k) (relationReducedRep k) (relationReducedRep k) →ₗ[k]
    CellCarrier D.L₁ D.rep₁ D.rep₁ :=
  (D.E₁.cellIncl D.rep₁ D.rep₁).comp (cellCast D.restrict_rep₁.symm D.restrict_rep₁.symm).toLinearMap

lemma ι₁_mem_grading {n : ℤ} {z : CellCarrier (relationDGA k) (relationReducedRep k) (relationReducedRep k)}
    (hz : z ∈ (cellRightModule _ _ _).grading n) : D.ι₁ z ∈ (cellRightModule _ D.rep₁ D.rep₁).grading n :=
  D.E₁.cellIncl_mem_grading _ _ n _ (cellCast_mem_grading _ _ hz)

lemma ι₁_cellTotalD (z : CellCarrier (relationDGA k) (relationReducedRep k) (relationReducedRep k)) :
    cellTotalD D.rep₁ D.rep₁ (D.ι₁ z) = D.ι₁ (cellTotalD _ _ z) := by
  change cellTotalD D.rep₁ D.rep₁ (D.E₁.cellIncl _ _ (cellCast _ _ z)) = D.E₁.cellIncl _ _ (cellCast _ _ _)
  rw [D.E₁.cellTotalD_incl, cellCast_cellTotalD]

lemma ι₁_injective : Function.Injective D.ι₁ := fun _ _ h ↦
  (cellCast D.restrict_rep₁.symm D.restrict_rep₁.symm).injective (D.E₁.cellIncl_injective _ _ h)

lemma ι₁_cell1 (g : RelationGenerator) (a b : RelationH0 k) :
    D.ι₁ (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k) g PUnit.unit PUnit.unit a b) =
      cell1 (R_L := D.rep₁) (R_R := D.rep₁) (Sum.inl g) PUnit.unit PUnit.unit a b := by
  change D.E₁.cellIncl _ _ (cellCast _ _ _) = _
  erw [cellCast_cell1 D.restrict_rep₁.symm D.restrict_rep₁.symm g PUnit.unit PUnit.unit
    PUnit.unit PUnit.unit HEq.rfl HEq.rfl a b]
  exact D.E₁.cellIncl_cell1 D.rep₁ D.rep₁ g PUnit.unit PUnit.unit a b

end RelationBlockData

end GorensteinSymmetry.Part23
