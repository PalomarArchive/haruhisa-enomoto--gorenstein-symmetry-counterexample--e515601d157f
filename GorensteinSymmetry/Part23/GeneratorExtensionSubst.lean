module

public import GorensteinSymmetry.Part23.CellElementwise
public import GorensteinSymmetry.Part23.MatrixSubstitution

/-! # Extending a matrix substitution over new generators

A dg matrix substitution of `T` extends to an extension by negative
generators once the new generators receive substitutes with the right
differentials. On the old cells the extended comparison is the old one, so
the elementwise homology comparison passes to the extension in the degrees
that the new cells avoid. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra

universe u

variable {k : Type u} [Field k]

lemma DGIdem.ext_val {B : DifferentialGradedAlgebra.{u, u} k} {p q : DGIdem B} (h : p.val = q.val) :
    p = q := by
  cases p; cases q; cases h; rfl

lemma MatrixRep.eq_of_heq {T : FreeGradedQuiverDGA k} {B : DifferentialGradedAlgebra.{u, u} k}
    {R R' : MatrixRep T B} (hIdx : R.Idx = R'.Idx) (hfin : HEq R.fintypeIdx R'.fintypeIdx)
    (hdec : HEq R.decEqIdx R'.decEqIdx)
    (hidem : HEq (@MatrixRep.idem k _ T B R) (@MatrixRep.idem k _ T B R'))
    (hmat : HEq R.matGen R'.matGen) : R = R' := by
  cases R; cases R'; cases hIdx; cases hfin; cases hdec; cases hidem; cases hmat; rfl

lemma evalMatrixAlg_algHom {Q : FreeGradedQuiver} {B C : Type u} [Ring B] [Algebra k B]
    [Ring C] [Algebra k C] (ψ : B →ₐ[k] C)
    (Idx : Q.V → Type) [∀ v, Fintype (Idx v)] [∀ v, DecidableEq (Idx v)]
    (idem : ∀ {v : Q.V}, Idx v → B) (matGen : ∀ g : Q.G, Idx (Q.src g) → Idx (Q.tgt g) → B)
    (idem' : ∀ {v : Q.V}, Idx v → C) (matGen' : ∀ g : Q.G, Idx (Q.src g) → Idx (Q.tgt g) → C)
    (hidem : ∀ v (α : Idx v), ψ (idem α) = idem' α)
    (hmat : ∀ g α β, ψ (matGen g α β) = matGen' g α β)
    (u v : Q.V) (α : Idx u) (β : Idx v) (x : PathAlg k Q) :
    ψ (evalMatrixAlg Idx idem matGen u v α β x) = evalMatrixAlg Idx idem' matGen' u v α β x := by
  have hpath : ∀ {u v} (p : GPath Q u v) (α : Idx u) (β : Idx v),
      ψ (evalMatrixPath Idx idem matGen p α β) = evalMatrixPath Idx idem' matGen' p α β := by
    intro u v p
    induction p with
    | nil w =>
      intro α β
      simp only [evalMatrixPath]
      split_ifs
      · exact hidem w α
      · exact map_zero ψ
    | cons g q ih =>
      intro α β
      simp only [evalMatrixPath, map_sum, map_mul, ih, hmat]
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul c x hx => simp only [map_smul, hx]
  | ofWord w =>
    simp only [evalMatrixAlg, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · exact hpath _ α β
    · exact map_zero ψ
    · exact map_zero ψ

section CastLemmas

variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}

lemma cellCast_symm_apply {R_L R_L' : MatrixRep T B_L} {R_R R_R' : MatrixRep T B_R}
    (hL : R_L = R_L') (hR : R_R = R_R') (z : CellCarrier T R_L' R_R') :
    (cellCast hL hR).symm z = cellCast hL.symm hR.symm z := by
  subst hL; subst hR; rw [cellCast_def]; rfl

lemma cellCast_cellCast_symm {R_L R_L' : MatrixRep T B_L} {R_R R_R' : MatrixRep T B_R}
    (hL : R_L = R_L') (hR : R_R = R_R') (z : CellCarrier T R_L' R_R') :
    cellCast hL hR (cellCast hL.symm hR.symm z) = z := by
  subst hL; subst hR; rw [cellCast_def]; rfl

end CastLemmas

namespace GenExt

variable {T : FreeGradedQuiverDGA k} (E : GenExt k T) (S : DGMatrixSubst T)

/-- Substitutes for the new generators. -/
structure SubstData where
  s : ∀ x : E.X, CopyIdx T S.mult (E.src x) → CopyIdx T S.mult (E.tgt x) → PathAlg k E.quiver
  s_corner : ∀ x α β, s x α β ∈ PathAlg.corner (k := k) (Q := E.quiver) α.1 β.1
  s_deg : ∀ x α β, s x α β ∈ PathAlg.grading (k := k) (Q := E.quiver) (E.deg x)
  s_d : ∀ x α β, E.toDGA.d (s x α β) =
    E.incl (S.toMatrixRep.evalEntry (E.src x) (E.tgt x) α β (E.dX x))

variable {E S}

/-- The substitutes of all generators of the extension. -/
def substGenExt (D : E.SubstData S) : ∀ g : E.quiver.G,
    CopyIdx E.toDGA S.mult (E.quiver.src g) → CopyIdx E.toDGA S.mult (E.quiver.tgt g) →
      PathAlg k E.quiver
  | .inl g => fun α β ↦ E.incl (S.substGen g α β)
  | .inr x => D.s x

lemma substGenExt_d_inl (D : E.SubstData S) (g : T.G) (α : CopyIdx T S.mult (T.src g))
    (β : CopyIdx T S.mult (T.tgt g)) :
    PathAlg.gradedLeibnizExtend E.dGen (E.incl (S.substGen g α β)) =
      evalMatrixAlg (Q := E.quiver) (CopyIdx E.toDGA S.mult) (fun {_} α ↦ PathAlg.e (k := k) (Q := E.quiver) α.1)
        (substGenExt D) (T.src g) (T.tgt g) α β (E.incl (T.dGen g)) := by
  have h1 : E.incl (evalMatrixAlg (Q := T.toFreeGradedQuiver) (CopyIdx T S.mult)
      (fun {_} α ↦ PathAlg.e (k := k) α.1) S.substGen (T.src g) (T.tgt g) α β (T.dGen g)) =
      evalMatrixAlg (Q := T.toFreeGradedQuiver) (CopyIdx T S.mult)
        (fun {_} α ↦ PathAlg.e (k := k) (Q := E.quiver) α.1) (fun g α β ↦ E.incl (S.substGen g α β))
        (T.src g) (T.tgt g) α β (T.dGen g) :=
    evalMatrixAlg_algHom E.incl (CopyIdx T S.mult) _ _ _ _ (fun v α ↦ E.incl_e α.1) (fun _ _ _ ↦ rfl) _ _ α β _
  have h2 := E.evalMatrixAlg_incl (CopyIdx E.toDGA S.mult)
    (fun {_} α ↦ PathAlg.e (k := k) (Q := E.quiver) α.1) (substGenExt D) (T.src g) (T.tgt g) α β (T.dGen g)
  have h3 : T.d (S.substGen g α β) = evalMatrixAlg (Q := T.toFreeGradedQuiver) (CopyIdx T S.mult)
      (fun {_} α ↦ PathAlg.e (k := k) α.1) S.substGen (T.src g) (T.tgt g) α β (T.dGen g) :=
    S.substGen_d g α β
  rw [E.d_incl, h3, h1]
  exact h2.symm

lemma substGenExt_d_inr (D : E.SubstData S) (x : E.X) (α : CopyIdx T S.mult (E.src x))
    (β : CopyIdx T S.mult (E.tgt x)) :
    E.toDGA.d (D.s x α β) =
      evalMatrixAlg (Q := E.quiver) (CopyIdx E.toDGA S.mult) (fun {_} α ↦ PathAlg.e (k := k) (Q := E.quiver) α.1)
        (substGenExt D) (E.src x) (E.tgt x) α β (E.incl (E.dX x)) := by
  have h1 : E.incl (evalMatrixAlg (Q := T.toFreeGradedQuiver) (CopyIdx T S.mult)
      (fun {_} α ↦ (T.vertexIdem α.1).val) S.substGen (E.src x) (E.tgt x) α β (E.dX x)) =
      evalMatrixAlg (Q := T.toFreeGradedQuiver) (CopyIdx T S.mult)
        (fun {_} α ↦ PathAlg.e (k := k) (Q := E.quiver) α.1) (fun g α β ↦ E.incl (S.substGen g α β))
        (E.src x) (E.tgt x) α β (E.dX x) :=
    evalMatrixAlg_algHom E.incl (CopyIdx T S.mult) _ _ _ _ (fun v α ↦ E.incl_e α.1) (fun _ _ _ ↦ rfl) _ _ α β _
  have h2 := E.evalMatrixAlg_incl (CopyIdx E.toDGA S.mult)
    (fun {_} α ↦ PathAlg.e (k := k) (Q := E.quiver) α.1) (substGenExt D) (E.src x) (E.tgt x) α β (E.dX x)
  have h3 := D.s_d x α β
  change _ = E.incl (evalMatrixAlg (Q := T.toFreeGradedQuiver) (CopyIdx T S.mult)
      (fun {_} α ↦ (T.vertexIdem α.1).val) S.substGen (E.src x) (E.tgt x) α β (E.dX x)) at h3
  rw [h3, h1]
  exact h2.symm

variable (E S)

/-- The extended dg matrix substitution. -/
def extendSubst (D : E.SubstData S) : DGMatrixSubst E.toDGA where
  mult := S.mult
  substGen := substGenExt D
  substGen_corner g α β := by
    cases g with
    | inl g => exact E.incl_mem_corner _ (S.substGen_corner g α β)
    | inr x => exact D.s_corner x α β
  substGen_deg g α β := by
    cases g with
    | inl g => exact E.incl_mem_grading _ _ (S.substGen_deg g α β)
    | inr x => exact D.s_deg x α β
  substGen_d g α β := by
    cases g with
    | inl g => exact substGenExt_d_inl D g α β
    | inr x => exact substGenExt_d_inr D x α β

lemma extendSubst_substGen_inl (D : E.SubstData S) (g : T.G) (α β) :
    (E.extendSubst S D).substGen (Sum.inl g) α β = E.incl (S.substGen g α β) := rfl

lemma extendSubst_substGen_inr (D : E.SubstData S) (x : E.X) (α β) :
    (E.extendSubst S D).substGen (Sum.inr x) α β = D.s x α β := rfl

variable {A : Type u} [Ring A] [Algebra k A]

theorem restrictRep_ofHom_extHom (π : T.toDGA.Hom (degreeZero k A)) (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0) :
    E.restrictRep (MatrixRep.ofHom E.toDGA (E.extHom π hπ)) = MatrixRep.ofHom T π := by
  refine MatrixRep.eq_of_heq rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · change (fun {v} (_ : PUnit) ↦ (E.toDGA.vertexIdem v).map (E.extHom π hπ)) =
      (fun {v} (_ : PUnit) ↦ (T.vertexIdem v).map π)
    funext v α
    apply DGIdem.ext_val
    change π.toAlgebraHom (E.retr (PathAlg.e v)) = π.toAlgebraHom (PathAlg.e v)
    rw [E.retr_e]
  · funext g α β
    change π.toAlgebraHom (E.retr (PathAlg.gen (Sum.inl g))) = π.toAlgebraHom (PathAlg.gen g)
    rw [E.retr_gen_inl]

theorem restrictRep_extendSubst_map (D : E.SubstData S) (π : T.toDGA.Hom (degreeZero k A))
    (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0) :
    E.restrictRep ((E.extendSubst S D).toMatrixRep.map (E.extHom π hπ)) = S.toMatrixRep.map π := by
  refine MatrixRep.eq_of_heq rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · change (fun {v} (α : CopyIdx T S.mult v) ↦ (E.toDGA.vertexIdem α.1).map (E.extHom π hπ)) =
      (fun {v} (α : CopyIdx T S.mult v) ↦ (T.vertexIdem α.1).map π)
    funext v α
    apply DGIdem.ext_val
    change π.toAlgebraHom (E.retr (PathAlg.e α.1)) = π.toAlgebraHom (PathAlg.e α.1)
    rw [E.retr_e]
  · funext g α β
    change π.toAlgebraHom (E.retr (E.incl (S.substGen g α β))) = π.toAlgebraHom (S.substGen g α β)
    rw [E.retr_incl]

/-- The extended comparison restricts to the old comparison on the old cells. -/
theorem diagComparisonLin_extendSubst_cellIncl (D : E.SubstData S) (π : T.toDGA.Hom (degreeZero k A))
    (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0)
    (z : CellCarrier T (E.restrictRep ((E.extendSubst S D).toMatrixRep.map (E.extHom π hπ)))
      (E.restrictRep ((E.extendSubst S D).toMatrixRep.map (E.extHom π hπ)))) :
    (E.extendSubst S D).diagComparisonLin (E.extHom π hπ) (E.extHom π hπ)
        (E.cellIncl _ _ z) =
      E.cellIncl _ _ ((cellCast (E.restrictRep_ofHom_extHom π hπ) (E.restrictRep_ofHom_extHom π hπ)).symm
        (S.diagComparisonLin π π (cellCast (E.restrictRep_extendSubst_map S D π hπ)
          (E.restrictRep_extendSubst_map S D π hπ) z))) := by
  have hR := E.restrictRep_extendSubst_map S D π hπ
  have hD := E.restrictRep_ofHom_extHom π hπ
  induction z using cellCarrier_induction with
  | h0 => simp only [map_zero]
  | hadd z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hc0 v α β a b =>
    rw [E.cellIncl_cell0, DGMatrixSubst.diagComparisonLin_cell0,
      cellCast_cell0 hR hR v α β α β HEq.rfl HEq.rfl a b]
    erw [S.diagComparisonLin_cell0]
    split_ifs with h₁ h₂ h₂
    · rw [cellCast_symm_apply, cellCast_cell0 hD.symm hD.symm _ _ _ PUnit.unit PUnit.unit HEq.rfl HEq.rfl,
        E.cellIncl_cell0]
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rw [map_zero, map_zero]
  | hc1 g α β a b =>
    rw [E.cellIncl_cell1]
    erw [DGMatrixSubst.diagComparisonLin_cell1]
    rw [cellCast_cell1 hR hR g α β α β HEq.rfl HEq.rfl a b]
    erw [S.diagComparisonLin_cell1]
    rw [cellCast_symm_apply, cellCast_leftSMul, cellCast_opSMul,
      cellCast_cellDeriv hD.symm hD.symm _ _ _ _ PUnit.unit PUnit.unit HEq.rfl HEq.rfl]
    erw [extendSubst_substGen_inl]
    rw [E.cellDeriv_incl, ← E.cellIncl_rightSMul, ← E.cellIncl_leftSMul]

/-- The elementwise homology comparison passes to the extended
substitution in degrees that the new cells avoid. -/
theorem cellElementwise_extendSubst (D : E.SubstData S) (π : T.toDGA.Hom (degreeZero k A))
    (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0) (n : ℤ) (hn : ∀ x, E.deg x ≠ n + 1)
    (hn' : ∀ x, E.deg x = n → E.dX x = 0)
    (h : CellElementwise (S.diagComparisonLin π π) n) :
    CellElementwise ((E.extendSubst S D).diagComparisonLin (E.extHom π hπ) (E.extHom π hπ)) n := by
  have hR := E.restrictRep_extendSubst_map S D π hπ
  have hD := E.restrictRep_ofHom_extHom π hπ
  refine E.cellElementwise_of_restr _
    (((cellCast hD hD).symm.toLinearMap).comp ((S.diagComparisonLin π π).comp (cellCast hR hR).toLinearMap))
    (E.diagComparisonLin_extendSubst_cellIncl S D π hπ) n hn hn' ?_
  refine CellElementwise.of_cast hR.symm hR.symm hD.symm hD.symm _ _ (fun z ↦ ?_) h
  change (cellCast hD hD).symm (S.diagComparisonLin π π (cellCast hR hR (cellCast hR.symm hR.symm z))) = _
  rw [cellCast_cellCast_symm, cellCast_symm_apply]

end GenExt

end GorensteinSymmetry.Part23
