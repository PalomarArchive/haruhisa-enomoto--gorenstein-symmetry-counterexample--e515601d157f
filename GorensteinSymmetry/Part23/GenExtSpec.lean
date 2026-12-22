module

public import GorensteinSymmetry.Part23.GeneratorExtensionCells
public import GorensteinSymmetry.Part23.ReducedCutCoefficients
public import GorensteinSymmetry.Part23.CellElementwise

/-! # Elementary projective terms of a generator extension

The reduced cells of a generator extension in a fixed degree are the old cells
together with the cells of the new generators of the matching degree. On
elementary projective terms this is a product decomposition, under which the
included old cells form the first factor and a new generator cell is a
distinguished generator of the second factor. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

namespace ProjBimod

variable {A : Type u} [Ring A] [Algebra k A] {E : VertexIdempotents k A}

theorem sumEquiv_basisGen_inl (S₁ S₂ : ProjSpec) (s : S₁.Idx) :
    ProjBimod.sumEquiv (E := E) S₁ S₂ (ProjBimod.basisGen (S₁.sum S₂) (Sum.inl s)) =
      (ProjBimod.basisGen S₁ s, 0) := by
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · change ProjBimod.basisGen (E := E) (S₁.sum S₂) (Sum.inl s) (Sum.inl t) = ProjBimod.basisGen S₁ s t
    by_cases h : t = s
    · subst t; simp only [ProjBimod.basisGen, ↓reduceDIte]; rfl
    · have h' : (Sum.inl t : (S₁.sum S₂).Idx) ≠ Sum.inl s := fun e ↦ h (Sum.inl.inj e)
      simp only [ProjBimod.basisGen, h, h', ↓reduceDIte]
      rfl
  · change ProjBimod.basisGen (E := E) (S₁.sum S₂) (Sum.inl s) (Sum.inr t) = 0
    have h' : (Sum.inr t : (S₁.sum S₂).Idx) ≠ Sum.inl s := Sum.inr_ne_inl
    simp only [ProjBimod.basisGen, h', ↓reduceDIte]

theorem sumEquiv_basisGen_inr (S₁ S₂ : ProjSpec) (s : S₂.Idx) :
    ProjBimod.sumEquiv (E := E) S₁ S₂ (ProjBimod.basisGen (S₁.sum S₂) (Sum.inr s)) =
      (0, ProjBimod.basisGen S₂ s) := by
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · change ProjBimod.basisGen (E := E) (S₁.sum S₂) (Sum.inr s) (Sum.inl t) = 0
    have h' : (Sum.inl t : (S₁.sum S₂).Idx) ≠ Sum.inr s := Sum.inl_ne_inr
    simp only [ProjBimod.basisGen, h', ↓reduceDIte]
  · change ProjBimod.basisGen (E := E) (S₁.sum S₂) (Sum.inr s) (Sum.inr t) = ProjBimod.basisGen S₂ s t
    by_cases h : t = s
    · subst t; simp only [ProjBimod.basisGen, ↓reduceDIte]; rfl
    · have h' : (Sum.inr t : (S₁.sum S₂).Idx) ≠ Sum.inr s := fun e ↦ h (Sum.inr.inj e)
      simp only [ProjBimod.basisGen, h, h', ↓reduceDIte]
      rfl

theorem ext_val {S : ProjSpec} {x y : ProjBimod E S} (h : ∀ s, (x s).1 = (y s).1) : x = y :=
  funext fun s ↦ Subtype.ext (h s)

end ProjBimod

/-- Coefficients of cells transported along an equality of representations. -/
theorem cellEnvelopeCoefficient_cellCast {T : FreeGradedQuiverDGA k} {A : Type u} [Ring A] [Algebra k A]
    {R₁ R₁' R₂ R₂' : MatrixRep T (degreeZero k A)} (hL : R₁ = R₁') (hR : R₂ = R₂')
    (i : CellIdx T R₁ R₂) (i' : CellIdx T R₁' R₂') (hi : HEq i i') (z : CellCarrier T R₁ R₂) :
    cellEnvelopeCoefficient k R₁' R₂' i' (cellCast hL hR z) = cellEnvelopeCoefficient k R₁ R₂ i z := by
  subst hL; subst hR; cases hi; rw [cellCast_def]; rfl

namespace GenExt

variable {T : FreeGradedQuiverDGA k} (E : GenExt k T)

lemma finite_V [Finite T.V] : Finite E.toDGA.V := inferInstanceAs (Finite T.V)

lemma finite_G [Finite T.G] : Finite E.toDGA.G := inferInstanceAs (Finite (T.G ⊕ E.X))

/-- A degree-zero path of the extension uses only old generators. -/
theorem exists_liftPath_of_deg_zero : ∀ {u v : E.quiver.V} (q : GPath E.quiver u v), q.deg = 0 →
    ∃ q' : GPath T.toFreeGradedQuiver u v, q = E.liftPath q' ∧ q'.deg = 0 := by
  intro u v q hq
  induction q with
  | nil v => exact ⟨GPath.nil (Q := T.toFreeGradedQuiver) v, rfl, rfl⟩
  | cons g q ih =>
    have hdeg : E.quiver.deg g + q.deg = 0 := hq
    have hg := E.quiver.deg_nonpos g
    have hq' := q.deg_nonpos
    have hg0 : E.quiver.deg g = 0 := by omega
    have hq0 : q.deg = 0 := by omega
    rcases g with g | x
    · obtain ⟨q', rfl, hq'0⟩ := ih hq0
      refine ⟨.cons g q', rfl, ?_⟩
      change T.deg g + q'.deg = 0
      have : T.deg g = 0 := hg0
      omega
    · have := E.deg_neg x
      have : E.deg x = 0 := hg0
      omega

variable {A : Type u} [Ring A] [Algebra k A]
variable (R₁ R₂ : MatrixRep E.toDGA (degreeZero k A))

theorem coeff_cellIncl_inl (z : CellCarrier T (E.restrictRep R₁) (E.restrictRep R₂))
    (v : T.V) (α : R₁.Idx v) (β : R₂.Idx v) :
    cellEnvelopeCoefficient k R₁ R₂ (Sum.inl ⟨v, α, β⟩) (E.cellIncl R₁ R₂ z) =
      cellEnvelopeCoefficient k (E.restrictRep R₁) (E.restrictRep R₂) (Sum.inl ⟨v, α, β⟩) z := rfl

theorem coeff_cellIncl_inr_inl (z : CellCarrier T (E.restrictRep R₁) (E.restrictRep R₂))
    (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) :
    cellEnvelopeCoefficient k R₁ R₂ (Sum.inr ⟨Sum.inl g, α, β⟩) (E.cellIncl R₁ R₂ z) =
      cellEnvelopeCoefficient k (E.restrictRep R₁) (E.restrictRep R₂) (Sum.inr ⟨g, α, β⟩) z := rfl

theorem coeff_cellIncl_inr_inr (z : CellCarrier T (E.restrictRep R₁) (E.restrictRep R₂))
    (x : E.X) (α : R₁.Idx (E.src x)) (β : R₂.Idx (E.tgt x)) :
    cellEnvelopeCoefficient k R₁ R₂ (Sum.inr ⟨Sum.inr x, α, β⟩) (E.cellIncl R₁ R₂ z) = 0 := by
  unfold cellEnvelopeCoefficient
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, cellIncl_apply_inr_inr, map_zero,
    map_zero]

variable {Ev : VertexIdempotents k A}

/-- Labels of a representation of the extension, read on the old algebra. -/
def restrictLabels (L : ReducedCellLabels k Ev R₁ R₂) :
    ReducedCellLabels k Ev (E.restrictRep R₁) (E.restrictRep R₂) where
  leftLabel := L.leftLabel
  rightLabel := L.rightLabel
  leftIdem := L.leftIdem
  rightIdem := L.rightIdem

/-- The elementary projectives of the new generator cells in one degree. -/
abbrev newSpec (n : ℤ) (l : ∀ v, R₁.Idx v → Part1.Vertex) (r : ∀ v, R₂.Idx v → Part1.Vertex) :
    ProjSpec where
  Idx := {x : Σ x : E.X, R₁.Idx (E.src x) × R₂.Idx (E.tgt x) // E.deg x.1 - 1 = n}
  fintypeIdx := Fintype.ofFinite _
  decEqIdx := Classical.decEq _
  src x := l (E.src x.1.1) x.1.2.1
  tgt x := r (E.tgt x.1.1) x.1.2.2

variable [Finite T.V] [Finite T.G]

attribute [local instance] finite_V finite_G

/-- The cells of the extension in one degree split into old and new cells. -/
def splitIdx (n : ℤ) (l : ∀ v, R₁.Idx v → Part1.Vertex) (r : ∀ v, R₂.Idx v → Part1.Vertex) :
    (cellSpec k R₁ R₂ n l r).Idx ≃
      ((cellSpec k (E.restrictRep R₁) (E.restrictRep R₂) n l r).sum (E.newSpec R₁ R₂ n l r)).Idx where
  toFun
    | ⟨Sum.inl ⟨v, α, β⟩, h⟩ => Sum.inl ⟨Sum.inl ⟨v, α, β⟩, h⟩
    | ⟨Sum.inr ⟨Sum.inl g, α, β⟩, h⟩ => Sum.inl ⟨Sum.inr ⟨g, α, β⟩, h⟩
    | ⟨Sum.inr ⟨Sum.inr x, α, β⟩, h⟩ => Sum.inr ⟨⟨x, α, β⟩, h⟩
  invFun
    | Sum.inl ⟨Sum.inl ⟨v, α, β⟩, h⟩ => ⟨Sum.inl ⟨v, α, β⟩, h⟩
    | Sum.inl ⟨Sum.inr ⟨g, α, β⟩, h⟩ => ⟨Sum.inr ⟨Sum.inl g, α, β⟩, h⟩
    | Sum.inr ⟨⟨x, α, β⟩, h⟩ => ⟨Sum.inr ⟨Sum.inr x, α, β⟩, h⟩
  left_inv := by rintro ⟨⟨v, α, β⟩ | ⟨g | x, α, β⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩ | ⟨⟨x, α, β⟩, h⟩) <;> rfl

theorem splitIdx_src (n : ℤ) (l : ∀ v, R₁.Idx v → Part1.Vertex) (r : ∀ v, R₂.Idx v → Part1.Vertex)
    (s : (cellSpec k R₁ R₂ n l r).Idx) :
    ((cellSpec k (E.restrictRep R₁) (E.restrictRep R₂) n l r).sum (E.newSpec R₁ R₂ n l r)).src
      (E.splitIdx R₁ R₂ n l r s) = (cellSpec k R₁ R₂ n l r).src s := by
  rcases s with ⟨⟨v, α, β⟩ | ⟨g | x, α, β⟩, h⟩ <;> rfl

theorem splitIdx_tgt (n : ℤ) (l : ∀ v, R₁.Idx v → Part1.Vertex) (r : ∀ v, R₂.Idx v → Part1.Vertex)
    (s : (cellSpec k R₁ R₂ n l r).Idx) :
    ((cellSpec k (E.restrictRep R₁) (E.restrictRep R₂) n l r).sum (E.newSpec R₁ R₂ n l r)).tgt
      (E.splitIdx R₁ R₂ n l r s) = (cellSpec k R₁ R₂ n l r).tgt s := by
  rcases s with ⟨⟨v, α, β⟩ | ⟨g | x, α, β⟩, h⟩ <;> rfl

/-- The projective term of the extension in one degree is the old term times
the new generator term. -/
def splitProj (L : ReducedCellLabels k Ev R₁ R₂) (n : ℤ) :
    ProjBimod Ev (L.spec n) ≃ₗ[EnvAlg k A]
      ProjBimod Ev ((E.restrictLabels R₁ R₂ L).spec n) × ProjBimod Ev (E.newSpec R₁ R₂ n L.leftLabel L.rightLabel) :=
  (ProjBimod.equivOfIdxEquiv (E.splitIdx R₁ R₂ n L.leftLabel L.rightLabel)
    (E.splitIdx_src R₁ R₂ n L.leftLabel L.rightLabel) (E.splitIdx_tgt R₁ R₂ n L.leftLabel L.rightLabel)).trans
    (ProjBimod.sumEquiv _ _)

theorem splitProj_apply_fst (L : ReducedCellLabels k Ev R₁ R₂) (n : ℤ) (y : ProjBimod Ev (L.spec n))
    (t : ((E.restrictLabels R₁ R₂ L).spec n).Idx) :
    ((E.splitProj R₁ R₂ L n y).1 t).1 = (y ((E.splitIdx R₁ R₂ n L.leftLabel L.rightLabel).symm (Sum.inl t))).1 :=
  rfl

theorem splitProj_apply_snd (L : ReducedCellLabels k Ev R₁ R₂) (n : ℤ) (y : ProjBimod Ev (L.spec n))
    (t : (E.newSpec R₁ R₂ n L.leftLabel L.rightLabel).Idx) :
    ((E.splitProj R₁ R₂ L n y).2 t).1 = (y ((E.splitIdx R₁ R₂ n L.leftLabel L.rightLabel).symm (Sum.inr t))).1 :=
  rfl

/-- Included old cells form the first factor. -/
theorem splitProj_equiv_cellIncl (L : ReducedCellLabels k Ev R₁ R₂) (n : ℤ)
    (z : (cellRightModule T (E.restrictRep R₁) (E.restrictRep R₂)).grading n) :
    E.splitProj R₁ R₂ L n (L.equiv n ⟨E.cellIncl R₁ R₂ z.1, E.cellIncl_mem_grading R₁ R₂ n z.1 z.2⟩) =
      ((E.restrictLabels R₁ R₂ L).equiv n z, 0) := by
  refine Prod.ext (ProjBimod.ext_val fun t ↦ ?_) (ProjBimod.ext_val fun t ↦ ?_)
  · rw [splitProj_apply_fst, cellEnvelopeCoefficient_equiv, cellEnvelopeCoefficient_equiv]
    rcases t with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩
    · exact E.coeff_cellIncl_inl R₁ R₂ z.1 v α β
    · exact E.coeff_cellIncl_inr_inl R₁ R₂ z.1 g α β
  · rw [splitProj_apply_snd, cellEnvelopeCoefficient_equiv]
    rcases t with ⟨⟨x, α, β⟩, h⟩
    exact E.coeff_cellIncl_inr_inr R₁ R₂ z.1 x α β

/-- A new generator cell is a distinguished generator of the second factor. -/
theorem splitProj_equiv_new (L : ReducedCellLabels k Ev R₁ R₂) (x : E.X) (α : R₁.Idx (E.src x))
    (β : R₂.Idx (E.tgt x)) :
    E.splitProj R₁ R₂ L (E.deg x - 1) (L.equiv (E.deg x - 1)
      ⟨cell1 (R_L := R₁) (R_R := R₂) (Sum.inr x) α β
          (Ev.e (L.leftLabel (E.src x) α)) (Ev.e (L.rightLabel (E.tgt x) β)),
        cell1_mem_grading_degreeZero k R₁ R₂ (Sum.inr x) α β _ _⟩) =
      (0, ProjBimod.basisGen (E.newSpec R₁ R₂ (E.deg x - 1) L.leftLabel L.rightLabel) ⟨⟨x, α, β⟩, rfl⟩) := by
  have h := L.equiv_cell1_basisGen (Sum.inr x) α β
  change L.equiv (E.deg x - 1) _ = ProjBimod.basisGen (L.spec (E.deg x - 1)) ⟨Sum.inr ⟨Sum.inr x, α, β⟩, rfl⟩
    at h
  unfold splitProj
  erw [h]
  exact (congrArg (ProjBimod.sumEquiv (E := Ev) _ _) (ProjBimod.equivOfIdxEquiv_basisGen _ _ _ _)).trans
    (ProjBimod.sumEquiv_basisGen_inr _ _ _)

end GenExt

end GorensteinSymmetry.Part23
