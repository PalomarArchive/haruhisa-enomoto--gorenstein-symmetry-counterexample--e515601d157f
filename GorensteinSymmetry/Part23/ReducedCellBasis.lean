module

public import GorensteinSymmetry.Part23.RelationProjectiveComparison

/-! # The distinguished generators of the reduced projective terms -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {E : VertexIdempotents k A}

/-- Reindexing elementary projective summands carries their distinguished
bimodule generators to the corresponding generators. -/
theorem ProjBimod.equivOfIdxEquiv_basisGen {S T : ProjSpec} (e : S.Idx ≃ T.Idx)
    (hs : ∀ s, T.src (e s) = S.src s) (ht : ∀ s, T.tgt (e s) = S.tgt s) (s : S.Idx) :
    ProjBimod.equivOfIdxEquiv e hs ht (ProjBimod.basisGen (E := E) S s) =
      ProjBimod.basisGen (E := E) T (e s) := by
  funext t
  apply Subtype.ext
  change (ProjBimod.basisGen (E := E) S s (e.symm t)).1 = (ProjBimod.basisGen (E := E) T (e s) t).1
  by_cases h : t = e s
  · subst t
    rw [Equiv.symm_apply_apply]
    simp only [ProjBimod.basisGen, ↓reduceDIte, VertexIdempotents.elemProjGen, hs, ht]
  · have h' : e.symm t ≠ s := fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
    simp only [ProjBimod.basisGen, dite_eq_right h, dite_eq_right h', Submodule.coe_zero]

namespace ReducedCellLabels

variable {T : FreeGradedQuiverDGA k} [Finite T.V] [Finite T.G]
variable {R₁ R₂ : MatrixRep T (degreeZero k A)} (L : ReducedCellLabels k E R₁ R₂)

private theorem single_elemProjGen (S : ProjSpec) (s : S.Idx) :
    @Pi.single S.Idx (fun t ↦ E.elemProj (S.src t) (S.tgt t)) _ S.decEqIdx s
      (E.elemProjGen (S.src s) (S.tgt s)) = ProjBimod.basisGen (E := E) S s := by
  funext i
  by_cases hi : i = s
  · subst i
    simp [ProjBimod.basisGen]
  · simp [ProjBimod.basisGen, hi]

/-- The degree-zero projective generator comes from the pure vertex cell
with the two endpoint idempotents. -/
theorem equiv_cell0_basisGen (v : T.V) (α : R₁.Idx v) (β : R₂.Idx v) :
    L.equiv 0 ⟨cell0 (R_L := R₁) (R_R := R₂) v α β (E.e (L.leftLabel v α)) (E.e (L.rightLabel v β)),
      cell0_mem_grading_degreeZero k R₁ R₂ v α β _ _⟩ =
      ProjBimod.basisGen (E := E) (L.spec 0) ⟨Sum.inl ⟨v, α, β⟩, rfl⟩ := by
  let a : regularVertexSpace E (L.leftLabel v α) :=
    ⟨_, (mem_regularVertexSpace E _ _).mpr (E.e_mul_self _)⟩
  let b : leftRegularVertexSpace E (L.rightLabel v β) :=
    ⟨_, (mem_leftRegularVertexSpace E _ _).mpr (E.e_mul_self _)⟩
  have h := cellGradingProjEquiv_cell0 E R₁ R₂ L.leftLabel L.rightLabel L.leftIdem L.rightIdem v α β a b
  refine h.trans ?_
  have hgen : vertexSpaceTensor E a b = E.elemProjGen (L.leftLabel v α) (L.rightLabel v β) :=
    Subtype.ext rfl
  rw [hgen]
  exact single_elemProjGen (E := E) (L.spec 0) ⟨Sum.inl ⟨v, α, β⟩, rfl⟩

/-- A generator cell with the two endpoint idempotents represents the
corresponding elementary projective generator. -/
theorem equiv_cell1_basisGen (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) :
    L.equiv (T.deg g - 1) ⟨cell1 (R_L := R₁) (R_R := R₂) g α β
        (E.e (L.leftLabel (T.src g) α)) (E.e (L.rightLabel (T.tgt g) β)),
      cell1_mem_grading_degreeZero k R₁ R₂ g α β _ _⟩ =
      ProjBimod.basisGen (E := E) (L.spec (T.deg g - 1)) ⟨Sum.inr ⟨g, α, β⟩, rfl⟩ := by
  let a : regularVertexSpace E (L.leftLabel (T.src g) α) :=
    ⟨_, (mem_regularVertexSpace E _ _).mpr (E.e_mul_self _)⟩
  let b : leftRegularVertexSpace E (L.rightLabel (T.tgt g) β) :=
    ⟨_, (mem_leftRegularVertexSpace E _ _).mpr (E.e_mul_self _)⟩
  have h := cellGradingProjEquiv_cell1 E R₁ R₂ L.leftLabel L.rightLabel L.leftIdem L.rightIdem g α β a b
  refine h.trans ?_
  have hgen : vertexSpaceTensor E a b = E.elemProjGen (L.leftLabel (T.src g) α) (L.rightLabel (T.tgt g) β) :=
    Subtype.ext rfl
  rw [hgen]
  exact single_elemProjGen (E := E) (L.spec (T.deg g - 1)) ⟨Sum.inr ⟨g, α, β⟩, rfl⟩

end ReducedCellLabels

end GorensteinSymmetry.Part23
