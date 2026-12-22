module

public import GorensteinSymmetry.Part23.MatrixModules
public import GorensteinSymmetry.Part23.DiagonalResolution

/-! # Diagonal comparison for matrix substitution -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

variable {k : Type u} [Field k]

namespace DGMatrixSubst

variable {T : FreeGradedQuiverDGA k}

private lemma cellDeriv_of_mem_corner_ne {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {u v u' v' : T.V}
    (α : R_L.Idx u') (β : R_R.Idx v') {x : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.corner u v) (hne : u' ≠ u ∨ v' ≠ v) :
    cellDeriv R_L R_R u' v' α β x = 0 := by
  change Finsupp.sum x (fun w c ↦ c •
    (if hu : w.src = u' then if hv : w.tgt = v' then
      cellDerivPath R_L R_R (hu ▸ hv ▸ w.path) α β else 0 else 0)) = 0
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have ⟨hs, ht⟩ := hx w (Finsupp.mem_support_iff.mp hw)
  rcases hne with hu | hv
  · simp [hs, hu.symm]
  · simp [ht, hv.symm]

private lemma ofHom_evalEntry_of_mem_corner_ne {B : DifferentialGradedAlgebra.{u, u} k}
    (φ : T.toDGA.Hom B) {u v u' v' : T.V} {x : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.corner u v) (hne : u' ≠ u ∨ v' ≠ v) :
    (MatrixRep.ofHom T φ).evalEntry u' v' PUnit.unit PUnit.unit x = 0 := by
  rw [MatrixRep.ofHom_evalEntry_eq_corner]
  have hxx : PathAlg.e u * x * PathAlg.e v = x := by
    rw [PathAlg.e_mul_of_mem_corner hx, PathAlg.mul_e_of_mem_corner hx]
  have hzero : (PathAlg.e u' * x * PathAlg.e v' : PathAlg k T.toFreeGradedQuiver) = 0 := by
    rw [← hxx]
    rcases hne with hu | hv
    · have h0 : PathAlg.e (k := k) u' * PathAlg.e u = 0 := by
        rw [PathAlg.e_mul_e]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
      rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul, zero_mul]
    · have h0 : PathAlg.e (k := k) v * PathAlg.e v' = 0 := by
        rw [PathAlg.e_mul_e]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hv
      rw [mul_assoc, mul_assoc, h0, mul_zero, mul_zero]
  have hzeroT : ((PathAlg.e u' * x * PathAlg.e v' : PathAlg k T.toFreeGradedQuiver) : T.toDGA.A) =
      (0 : T.toDGA.A) := hzero
  change φ.toAlgebraHom ((PathAlg.e u' * x * PathAlg.e v' : PathAlg k T.toFreeGradedQuiver) : T.toDGA.A) = 0
  exact (congrArg φ.toAlgebraHom hzeroT).trans (map_zero φ.toAlgebraHom)

lemma ofHom_evalEntry_of_mem_corner {B : DifferentialGradedAlgebra.{u, u} k}
    (φ : T.toDGA.Hom B) {u v : T.V} {x : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.corner u v) :
    (MatrixRep.ofHom T φ).evalEntry u v PUnit.unit PUnit.unit x = φ.toAlgebraHom x := by
  rw [MatrixRep.ofHom_evalEntry_eq_corner]
  change φ.toAlgebraHom ((PathAlg.e u * x * PathAlg.e v : PathAlg k T.toFreeGradedQuiver)) = _
  rw [PathAlg.e_mul_of_mem_corner hx, PathAlg.mul_e_of_mem_corner hx]

/-- The matrix-substituted diagonal bimodule `Γ Δ_{φ_L, φ_R} = CellBimodule T (S.map φ_L) (S.map φ_R)`. -/
abbrev ΓDiagBimodule (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) : DifferentialGraded.Bimodule B_L B_R :=
  CellBimodule T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R)

/-- The reduced substituted diagonal bimodule `Γ Δ_T` over `H⁰(T)`. -/
abbrev reducedGammaDiag (S : DGMatrixSubst T) :
    DifferentialGraded.Bimodule
      (DifferentialGradedAlgebra.degreeZero k (H0Alg T.toDGA (isConnective_freeQuiver T)))
      (DifferentialGradedAlgebra.degreeZero k (H0Alg T.toDGA (isConnective_freeQuiver T))) :=
  S.ΓDiagBimodule (H0Alg.quotHom T.toDGA (isConnective_freeQuiver T))
    (H0Alg.quotHom T.toDGA (isConnective_freeQuiver T))

/-- Underlying `k`-linear map of the diagonal comparison `Γ Δ_{φ_L, φ_R} → Δ_{φ_L, φ_R}`:
on `cell0 v α β a b` it projects to the diagonal `α = β` (`cell0 α.1 () () a b`), and on
`cell1 g α β a b` it sends the cell to `a · (δ(substGen g α β) · b)`. -/
def diagComparisonLin (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) :
    CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R) →ₗ[k]
      CellCarrier T (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R) :=
  cellLift (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R)
    (fun v α β ↦ if (α : CopyIdx T S.mult v) = β then
      cell0Pair (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R) α.1 PUnit.unit PUnit.unit else 0)
    (fun g α β ↦ LinearMap.mk₂ k
      (fun a b ↦ cellLeftSMul a (MulOpposite.op b •
        cellDeriv (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R) α.1 β.1 PUnit.unit PUnit.unit
          (S.substGen g α β)))
      (fun a₁ a₂ b ↦ cellLeftSMul_add_left a₁ a₂ _)
      (fun c a b ↦ cellLeftSMul_smul_left c a _)
      (fun a b₁ b₂ ↦ by rw [MulOpposite.op_add, add_smul, cellLeftSMul_add])
      (fun c a b ↦ by rw [MulOpposite.op_smul, smul_assoc, cellLeftSMul_smul_right]))

lemma diagComparisonLin_cell0 (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R)
    (v : T.V) (α β : CopyIdx T S.mult v) (a : B_L.A) (b : B_R.A) :
    S.diagComparisonLin φ_L φ_R
        (cell0 (R_L := S.toMatrixRep.map φ_L) (R_R := S.toMatrixRep.map φ_R) v α β a b) =
      if α = β then
        cell0 (R_L := MatrixRep.ofHom T φ_L) (R_R := MatrixRep.ofHom T φ_R) α.1 PUnit.unit PUnit.unit a b
      else 0 := by
  let D_L := MatrixRep.ofHom T φ_L
  let D_R := MatrixRep.ofHom T φ_R
  rw [diagComparisonLin, cellLift_cell0]
  split_ifs with h
  · subst h
    rw [cell0Pair_apply]
    change cell0 (R_L := D_L) (R_R := D_R) α.1 PUnit.unit PUnit.unit
      (a * (D_L.idem (v := α.1) PUnit.unit).val) ((D_R.idem (v := α.1) PUnit.unit).val * b) = _
    rw [cell0_idem_left, cell0_idem_right]
  · rfl

lemma diagComparisonLin_cell1 (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R)
    (g : T.G) (α : CopyIdx T S.mult (T.src g)) (β : CopyIdx T S.mult (T.tgt g))
    (a : B_L.A) (b : B_R.A) :
    S.diagComparisonLin φ_L φ_R
        (cell1 (R_L := S.toMatrixRep.map φ_L) (R_R := S.toMatrixRep.map φ_R) g α β a b) =
      cellLeftSMul a (MulOpposite.op b •
        cellDeriv (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R)
          α.1 β.1 PUnit.unit PUnit.unit (S.substGen g α β)) := by
  let D_L := MatrixRep.ofHom T φ_L
  let D_R := MatrixRep.ofHom T φ_R
  rw [diagComparisonLin, cellLift_cell1, LinearMap.mk₂_apply]
  change cellLeftSMul (a * (D_L.idem (v := α.1) PUnit.unit).val)
    (MulOpposite.op ((D_R.idem (v := β.1) PUnit.unit).val * b) •
      cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (S.substGen g α β)) = _
  rw [MulOpposite.op_mul, mul_smul, cellDeriv_idem_right, cellLeftSMul_mul,
    cellLeftSMul_comm_right, cellDeriv_idem_left]

lemma diagComparisonLin_leftSMul (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) (a : B_L.A)
    (z : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R)) :
    S.diagComparisonLin φ_L φ_R (cellLeftSMul a z) =
      cellLeftSMul a (S.diagComparisonLin φ_L φ_R z) := by
  induction z using cellCarrier_induction with
  | h0 =>
    rw [show cellLeftSMul a (0 : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R)) = 0 from
        (cellCarrierLeftModule T _ _).smul_zero a,
      map_zero,
      show cellLeftSMul a (0 : CellCarrier T (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R)) = 0 from
        (cellCarrierLeftModule T _ _).smul_zero a]
  | hadd z₁ z₂ h₁ h₂ => rw [cellLeftSMul_add, map_add, h₁, h₂, map_add, cellLeftSMul_add]
  | hc0 v α β a' b =>
    rw [cellLeftSMul_cell0, diagComparisonLin_cell0, diagComparisonLin_cell0]
    split_ifs
    · rw [cellLeftSMul_cell0]
    · exact ((cellCarrierLeftModule _ _ _).smul_zero a).symm
  | hc1 g α β a' b =>
    rw [cellLeftSMul_cell1, diagComparisonLin_cell1, diagComparisonLin_cell1, cellLeftSMul_mul]

lemma diagComparisonLin_rightSMul (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) (b : B_R.A)
    (z : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R)) :
    S.diagComparisonLin φ_L φ_R (MulOpposite.op b • z) =
      MulOpposite.op b • S.diagComparisonLin φ_L φ_R z := by
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
  | hc0 v α β a b' =>
    rw [cellRightSMul_cell0, diagComparisonLin_cell0, diagComparisonLin_cell0]
    split_ifs
    · rw [cellRightSMul_cell0]
    · exact (smul_zero _).symm
  | hc1 g α β a b' =>
    rw [cellRightSMul_cell1, diagComparisonLin_cell1, diagComparisonLin_cell1,
      ← cellLeftSMul_comm_right, MulOpposite.op_mul, mul_smul]

lemma diagComparisonLin_mem_grading (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) (n : ℤ)
    (z : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R))
    (hz : ∀ i, z i ∈ (cellPiece T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R) i).grading n) :
    ∀ i, S.diagComparisonLin φ_L φ_R z i ∈
      (cellPiece T (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R) i).grading n := by
  let D_L := MatrixRep.ofHom T φ_L
  let D_R := MatrixRep.ofHom T φ_R
  intro i
  let V := ((cellPiece T D_L D_R i).grading n).comap
    (LinearMap.proj i : CellCarrier T D_L D_R →ₗ[k] _)
  change S.diagComparisonLin φ_L φ_R z ∈ V
  apply cellLift_mem _ _ _ _ _ _ _ hz
  · intro v α β p q a b ha hb hpq
    split_ifs
    · exact cell0_mem D_L D_R α.1 PUnit.unit PUnit.unit ha hb hpq i
    · exact V.zero_mem
  · intro g α β r s a b ha hb hrs
    have hdm := (cellDeriv_mem D_L D_R α.1 β.1 PUnit.unit PUnit.unit (S.substGen_deg g α β)).1
    have h1 := (cellRightModule T D_L D_R).smul_mem (T.deg g - 1) s _ b hdm hb
    have h2 := (cellLeftModule D_L D_R).smul_mem r ((T.deg g - 1) + s) a _ ha h1 i
    rw [show r + ((T.deg g - 1) + s) = n by omega] at h2
    exact h2

/-- Chain rule: `diagComparisonLin` intertwines the universal matrix derivation `cellDeriv`
with `S.toMatrixRep.evalEntry`. -/
lemma diagComparisonLin_cellDeriv (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R)
    (u v : T.V) (α : CopyIdx T S.mult u) (β : CopyIdx T S.mult v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    S.diagComparisonLin φ_L φ_R
        (cellDeriv (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R) u v α β x) =
      cellDeriv (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R)
        α.1 β.1 PUnit.unit PUnit.unit (S.toMatrixRep.evalEntry u v α β x) := by
  let S_L := S.toMatrixRep.map φ_L
  let S_R := S.toMatrixRep.map φ_R
  let D_L := MatrixRep.ofHom T φ_L
  let D_R := MatrixRep.ofHom T φ_R
  have hpath : ∀ {u' v'} (p : GPath T.toFreeGradedQuiver u' v')
      (α' : CopyIdx T S.mult u') (β' : CopyIdx T S.mult v'),
      S.diagComparisonLin φ_L φ_R (cellDerivPath S_L S_R p α' β') =
        cellDeriv D_L D_R α'.1 β'.1 PUnit.unit PUnit.unit (S.toMatrixRep.evalPath p α' β') := by
    intro u' v' p
    induction p with
    | nil w =>
      intro α' β'
      rw [cellDerivPath, map_zero]
      show 0 = cellDeriv D_L D_R α'.1 β'.1 PUnit.unit PUnit.unit
        (if α' = β' then PathAlg.e α'.1 else 0)
      split_ifs with h
      · subst h
        change 0 = cellDeriv D_L D_R α'.1 α'.1 PUnit.unit PUnit.unit (PathAlg.ofPath (.nil α'.1))
        rw [cellDeriv_ofPath]; rfl
      · exact (map_zero _).symm
    | cons g q ih =>
      intro α' β'
      simp only [cellDerivPath, map_add, map_sum, map_zsmul]
      have hterm1 : (∑ γ : CopyIdx T S.mult (T.tgt g),
          S.diagComparisonLin φ_L φ_R (cell1 (R_L := S_L) (R_R := S_R) g α' γ (S_L.idem α').val (S_R.evalPath q γ β'))) =
          ∑ γ : CopyIdx T S.mult (T.tgt g),
            MulOpposite.op (φ_R.toAlgebraHom (S.toMatrixRep.evalPath q γ β')) •
              cellDeriv D_L D_R α'.1 γ.1 PUnit.unit PUnit.unit (S.substGen g α' γ) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [diagComparisonLin_cell1, cellLeftSMul_comm_right,
          show (S_L.idem α').val = (D_L.idem (v := α'.1) PUnit.unit).val from rfl,
          cellDeriv_idem_left, S.toMatrixRep.map_evalPath φ_R]
      have hterm2 : (∑ γ : CopyIdx T S.mult (T.tgt g),
          S.diagComparisonLin φ_L φ_R (cellLeftSMul (S_L.matGen g α' γ) (cellDerivPath S_L S_R q γ β'))) =
          ∑ γ : CopyIdx T S.mult (T.tgt g),
            cellLeftSMul (φ_L.toAlgebraHom (S.substGen g α' γ))
              (cellDeriv D_L D_R γ.1 β'.1 PUnit.unit PUnit.unit (S.toMatrixRep.evalPath q γ β')) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [diagComparisonLin_leftSMul, ih γ β']
      rw [hterm1, hterm2]
      let fQ : CopyIdx T S.mult (T.tgt g) → PathAlg k T.toFreeGradedQuiver :=
        fun γ ↦ S.toMatrixRep.evalPath q γ β'
      have heval_cons : (S.toMatrixRep.evalPath (.cons g q) α' β' : PathAlg k T.toFreeGradedQuiver) =
          ∑ γ : CopyIdx T S.mult (T.tgt g), S.substGen g α' γ * fQ γ := rfl
      rw [heval_cons, map_sum]
      have hstep : ∀ γ : CopyIdx T S.mult (T.tgt g),
          cellDeriv D_L D_R α'.1 β'.1 PUnit.unit PUnit.unit (S.substGen g α' γ * fQ γ) =
            MulOpposite.op (φ_R.toAlgebraHom (fQ γ)) •
              cellDeriv D_L D_R α'.1 γ.1 PUnit.unit PUnit.unit (S.substGen g α' γ) +
            ((T.deg g).negOnePow : ℤ) •
              cellLeftSMul (φ_L.toAlgebraHom (S.substGen g α' γ))
                (cellDeriv D_L D_R γ.1 β'.1 PUnit.unit PUnit.unit (fQ γ)) := fun γ ↦ by
        rw [cellDeriv_mul D_L D_R α'.1 β'.1 PUnit.unit PUnit.unit (S.substGen_deg g α' γ)]
        congr 1
        · rw [Finset.sum_eq_single γ.1]
          · rw [Finset.univ_unique, Finset.sum_singleton]
            have hq_ev : D_R.evalEntry γ.1 β'.1 PUnit.unit PUnit.unit (fQ γ) = φ_R.toAlgebraHom (fQ γ) := by
              rw [MatrixRep.ofHom_evalEntry_eq_corner]
              have hL : PathAlg.e γ.1 * fQ γ = fQ γ := S.toMatrixRep.evalPath_idem_left q γ β'
              have hR : fQ γ * PathAlg.e β'.1 = fQ γ := S.toMatrixRep.evalPath_idem_right q γ β'
              change φ_R.toAlgebraHom ((PathAlg.e γ.1 * fQ γ * PathAlg.e β'.1 : PathAlg k T.toFreeGradedQuiver)) = _
              rw [hL, hR]
            rw [hq_ev]
          · intro w _ hw
            rw [Finset.univ_unique, Finset.sum_singleton,
              cellDeriv_of_mem_corner_ne D_L D_R PUnit.unit PUnit.unit (S.substGen_corner g α' γ) (Or.inr hw),
              smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · congr 1
          rw [Finset.sum_eq_single γ.1]
          · rw [Finset.univ_unique, Finset.sum_singleton]
            rw [ofHom_evalEntry_of_mem_corner φ_L (S.substGen_corner g α' γ)]
          · intro w _ hw
            rw [Finset.univ_unique, Finset.sum_singleton,
              ofHom_evalEntry_of_mem_corner_ne φ_L (S.substGen_corner g α' γ) (Or.inr hw)]
            exact (cellCarrierLeftModule T D_L D_R).zero_smul _
          · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hstep, Finset.sum_add_distrib, Finset.smul_sum]; rfl
  induction x using PathAlg.induction_word with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    change (0 : CellCarrier T D_L D_R) = cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (0 : PathAlg k T.toFreeGradedQuiver)
    exact (map_zero _).symm
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]
    change _ = cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit
      ((S.toMatrixRep.evalEntry u v α β x₁ : PathAlg k T.toFreeGradedQuiver) +
       (S.toMatrixRep.evalEntry u v α β x₂ : PathAlg k T.toFreeGradedQuiver))
    exact (map_add _ _ _).symm
  | smul c x hx =>
    rw [map_smul, map_smul, hx, map_smul]
    change _ = cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit
      (c • (S.toMatrixRep.evalEntry u v α β x : PathAlg k T.toFreeGradedQuiver))
    exact (map_smul _ _ _).symm
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    simp only [cellDeriv, MatrixRep.evalEntry, evalMatrixAlg, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu; subst hv; exact hpath p α β
    · rw [map_zero]
      change (0 : CellCarrier T D_L D_R) = cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (0 : PathAlg k T.toFreeGradedQuiver)
      exact (map_zero _).symm
    · rw [map_zero]
      change (0 : CellCarrier T D_L D_R) = cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (0 : PathAlg k T.toFreeGradedQuiver)
      exact (map_zero _).symm

/-- `diagComparisonLin` commutes with the total differential `cellTotalD`. -/
lemma diagComparisonLin_cellTotalD (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R)
    (z : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R)) :
    S.diagComparisonLin φ_L φ_R (cellTotalD (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R) z) =
      cellTotalD (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R) (S.diagComparisonLin φ_L φ_R z) := by
  let S_L := S.toMatrixRep.map φ_L
  let S_R := S.toMatrixRep.map φ_R
  let D_L := MatrixRep.ofHom T φ_L
  let D_R := MatrixRep.ofHom T φ_R
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | hc0 v α β a b =>
    induction a using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [cell0_add_left, map_add, h₁, h₂]
    | @homogeneous r a =>
      simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0, add_zero]
      rw [cellDiagD_cell0 (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R) v α β a.2 b,
        map_add, map_zsmul, diagComparisonLin_cell0, diagComparisonLin_cell0, diagComparisonLin_cell0]
      split_ifs with hαβ
      · subst hαβ
        simp only [cellPhi_cell0, cellTwist_cell0, add_zero]
        rw [cellDiagD_cell0 (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R) α.1 PUnit.unit PUnit.unit a.2 b]
      · simp
  | hc1 g α β a b =>
    induction a using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [cell1_add_left, map_add, h₁, h₂]
    | @homogeneous r a =>
      induction b using DirectSum.Decomposition.inductionOn B_R.grading with
      | zero => simp
      | add b₁ b₂ h₁ h₂ => simp [cell1_add_right, map_add, h₁, h₂]
      | @homogeneous s b =>
        let sg : T.toDGA.A := S.substGen g α β
        let δ := cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (S.substGen g α β)
        have hδ_mem : ∀ i, δ i ∈ (cellPiece T D_L D_R i).grading (T.deg g - 1) :=
          (cellDeriv_mem D_L D_R α.1 β.1 PUnit.unit PUnit.unit (S.substGen_deg g α β)).1
        have hδb_mem : ∀ i, (MulOpposite.op b.1 • δ) i ∈
            (cellPiece T D_L D_R i).grading ((T.deg g - 1) + s) :=
          (cellRightModule T D_L D_R).smul_mem (T.deg g - 1) s δ b.1 hδ_mem b.2
        have hLHS : S.diagComparisonLin φ_L φ_R
            (cellTotalD S_L S_R (cell1 (R_L := S_L) (R_R := S_R) g α β a.1 b.1)) =
            (cellLeftSMul (B_L.d a.1) (MulOpposite.op b.1 • δ) +
              ((r + (T.deg g - 1)).negOnePow : ℤ) • cellLeftSMul a.1 (MulOpposite.op (B_R.d b.1) • δ)) -
            (r.negOnePow : ℤ) • cellLeftSMul a.1 (MulOpposite.op b.1 •
              cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (T.d (S.substGen g α β))) +
            (r.negOnePow : ℤ) •
              (cell0 (R_L := D_L) (R_R := D_R) β.1 PUnit.unit PUnit.unit
                (a.1 * φ_L.toAlgebraHom sg) b.1 -
               cell0 (R_L := D_L) (R_R := D_R) α.1 PUnit.unit PUnit.unit
                a.1 (φ_R.toAlgebraHom sg * b.1)) := by
          simp only [cellTotalD, LinearMap.add_apply, cellDiagD_cell1 S_L S_R g α β a.2 b.1,
            cellTwist_cell1 S_L S_R g α β a.2 b.1, cellPhi_cell1 S_L S_R g α β a.2 b.1,
            map_add, map_zsmul, map_sub, map_sum, diagComparisonLin_cell1,
            diagComparisonLin_leftSMul, diagComparisonLin_rightSMul, diagComparisonLin_cell0]
          let dgp : PathAlg k T.toFreeGradedQuiver := S.toMatrixRep.evalEntry (T.src g) (T.tgt g) α β (T.dGen g)
          rw [show S.diagComparisonLin φ_L φ_R (cellDeriv S_L S_R (T.src g) (T.tgt g) α β (T.dGen g)) =
              cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit dgp from
            S.diagComparisonLin_cellDeriv φ_L φ_R (T.src g) (T.tgt g) α β (T.dGen g)]
          rw [show (S_L.idem α).val = (D_L.idem (v := α.1) PUnit.unit).val from rfl,
            show (S_R.idem β).val = (D_R.idem (v := β.1) PUnit.unit).val from rfl,
            MulOpposite.op_mul, mul_smul, cellDeriv_idem_right, cellLeftSMul_mul,
            cellLeftSMul_comm_right (D_L.idem (v := α.1) PUnit.unit).val _ b.1, cellDeriv_idem_left,
            show dgp = T.d (S.substGen g α β) from (S.substGen_d g α β).symm]
          have hs1 : (∑ γ : CopyIdx T S.mult (T.tgt g),
              if γ = β then cell0 (R_L := D_L) (R_R := D_R) γ.1 PUnit.unit PUnit.unit
                (a.1 * S_L.matGen g α γ) b.1 else 0) =
              cell0 (R_L := D_L) (R_R := D_R) β.1 PUnit.unit PUnit.unit
                (a.1 * φ_L.toAlgebraHom sg) b.1 := by
            rw [Finset.sum_eq_single β]
            · simp [S_L, sg]
            · intro γ _ hγ; simp [hγ]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs2 : (∑ γ : CopyIdx T S.mult (T.src g),
              if α = γ then cell0 (R_L := D_L) (R_R := D_R) α.1 PUnit.unit PUnit.unit
                a.1 (S_R.matGen g γ β * b.1) else 0) =
              cell0 (R_L := D_L) (R_R := D_R) α.1 PUnit.unit PUnit.unit
                a.1 (φ_R.toAlgebraHom sg * b.1) := by
            rw [Finset.sum_eq_single α]
            · simp [S_R, sg]
            · intro γ _ hγ; simp [Ne.symm hγ]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs1, hs2, neg_smul, ← sub_eq_add_neg]
        rw [hLHS, diagComparisonLin_cell1]
        have hR1 : cellTotalD D_L D_R (cellLeftSMul a.1 (MulOpposite.op b.1 • δ)) =
            cellLeftSMul (B_L.d a.1) (MulOpposite.op b.1 • δ) +
            (r.negOnePow : ℤ) • cellLeftSMul a.1 (cellTotalD D_L D_R (MulOpposite.op b.1 • δ)) :=
          (cellLeftModule D_L D_R).leibniz r ((T.deg g - 1) + s) a.1 _ a.2 hδb_mem
        have hR2 : cellTotalD D_L D_R (MulOpposite.op b.1 • δ) =
            MulOpposite.op b.1 • cellTotalD D_L D_R δ +
            ((T.deg g - 1).negOnePow : ℤ) • (MulOpposite.op (B_R.d b.1) • δ) :=
          cellTotalD_rightLeibniz D_L D_R (T.deg g - 1) s δ b.1 hδ_mem b.2
        have hR3 : cellTotalD D_L D_R δ =
            - cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (T.d (S.substGen g α β)) +
            (cell0 (R_L := D_L) (R_R := D_R) β.1 PUnit.unit PUnit.unit
                (φ_L.toAlgebraHom sg) (D_R.idem (v := β.1) PUnit.unit).val -
             cell0 (R_L := D_L) (R_R := D_R) α.1 PUnit.unit PUnit.unit
                (D_L.idem (v := α.1) PUnit.unit).val (φ_R.toAlgebraHom sg)) := by
          change (cellDiagD D_L D_R δ + cellTwist D_L D_R δ) + cellPhi D_L D_R δ = _
          have hint := cellIntD_cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (S.substGen g α β)
          rw [LinearMap.add_apply] at hint
          have hphi := cellPhi_cellDeriv D_L D_R α.1 β.1 PUnit.unit PUnit.unit (S.substGen g α β)
          rw [hint, hphi, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
            ofHom_evalEntry_of_mem_corner φ_L (S.substGen_corner g α β),
            ofHom_evalEntry_of_mem_corner φ_R (S.substGen_corner g α β)]
          rfl
        rw [hR1, hR2, hR3]
        simp only [smul_add, smul_neg, smul_sub, cellRightSMul_cell0, cell0_idem_right,
          cellLeftSMul_add, cellLeftSMul_neg, cellLeftSMul_sub, cellLeftSMul_zsmul_right,
          cellLeftSMul_cell0, cell0_idem_left, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        abel

/-- The reduced diagonal comparison is natural in both coefficient algebras. -/
lemma cellPush_diagComparisonLin (S : DGMatrixSubst T)
    {B_L B_R C_L C_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) (ψ_L : B_L.Hom C_L) (ψ_R : B_R.Hom C_R)
    (z : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R)) :
    cellPush (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R) ψ_L ψ_R
        (S.diagComparisonLin φ_L φ_R z) =
      S.diagComparisonLin (dgaHomComp ψ_L φ_L) (dgaHomComp ψ_R φ_R)
        (cellPush (S.toMatrixRep.map φ_L) (S.toMatrixRep.map φ_R) ψ_L ψ_R z) := by
  let χ := dgaHomComp ψ_L φ_L
  let ξ := dgaHomComp ψ_R φ_R
  induction z using cellCarrier_induction with
  | h0 =>
    rw [map_zero, map_zero, map_zero]
    exact (map_zero (S.diagComparisonLin χ ξ)).symm
  | hadd z w hz hw =>
    rw [map_add, map_add, hz, hw, map_add]
    exact (map_add (S.diagComparisonLin χ ξ) _ _).symm
  | hc0 v α β a b =>
    rw [diagComparisonLin_cell0, cellPush_cell0]
    change _ = S.diagComparisonLin χ ξ (cell0 v α β (ψ_L.toAlgebraHom a) (ψ_R.toAlgebraHom b))
    rw [diagComparisonLin_cell0]
    split_ifs
    · exact cellPush_cell0 _ _ _ _ _ _ _ _ _
    · exact map_zero _
  | hc1 g α β a b =>
    rw [diagComparisonLin_cell1, cellPush_cell1]
    change _ = S.diagComparisonLin χ ξ (cell1 g α β (ψ_L.toAlgebraHom a) (ψ_R.toAlgebraHom b))
    rw [diagComparisonLin_cell1, cellPush_leftSMul, cellPush_rightSMul, cellPush_cellDeriv]
    rfl

lemma cellRightPush_diagComparisonLin_id (S : DGMatrixSubst T)
    {B_L C : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (ψ : T.toDGA.Hom C)
    (z : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA))) :
    cellRightPush (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) ψ
        (S.diagComparisonLin φ_L (DifferentialGradedAlgebra.idHom T.toDGA) z) =
      S.diagComparisonLin φ_L ψ
        (cellRightPush (S.toMatrixRep.map φ_L) (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA)) ψ z) :=
  S.cellPush_diagComparisonLin φ_L (idHom _) (idHom _) ψ z

lemma cellLeftPush_diagComparisonLin_id (S : DGMatrixSubst T)
    {B_R C : DifferentialGradedAlgebra.{u, u} k}
    (φ_R : T.toDGA.Hom B_R) (ψ : T.toDGA.Hom C)
    (z : CellCarrier T (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA)) (S.toMatrixRep.map φ_R)) :
    cellLeftPush (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) (MatrixRep.ofHom T φ_R) ψ
        (S.diagComparisonLin (DifferentialGradedAlgebra.idHom T.toDGA) φ_R z) =
      S.diagComparisonLin ψ φ_R
        (cellLeftPush (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA)) (S.toMatrixRep.map φ_R) ψ z) :=
  S.cellPush_diagComparisonLin (idHom _) φ_R ψ (idHom _) z

/-- Right dg `B_R`-module comparison morphism `(S.ΓDiagBimodule φ_L φ_R).rightModule ⟶ (DiagBimodule T φ_L φ_R).rightModule`. -/
def diagComparisonRight (S : DGMatrixSubst T) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) :
    (S.ΓDiagBimodule φ_L φ_R).rightModule ⟶ (DiagBimodule T φ_L φ_R).rightModule where
  toFun := S.diagComparisonLin φ_L φ_R
  map_smul z b := S.diagComparisonLin_rightSMul φ_L φ_R b z
  map_grading n z hz := S.diagComparisonLin_mem_grading φ_L φ_R n z hz
  map_d := LinearMap.ext fun z ↦ S.diagComparisonLin_cellTotalD φ_L φ_R z

/-- **Explicit reduced-diagonal comparison chain map `Γ Δ_T → Δ_T`** over `H⁰(T)` (Part 2). -/
abbrev reducedDiagComparison (S : DGMatrixSubst T) :
    S.reducedGammaDiag.rightModule ⟶ (reducedDiag T).rightModule :=
  S.diagComparisonRight (H0Alg.quotHom T.toDGA (isConnective_freeQuiver T))
    (H0Alg.quotHom T.toDGA (isConnective_freeQuiver T))

/-- Opposite-module comparison morphism `cellOppModule (S.map id) (S.map φ_R) ⟶ cellOppModule (ofHom id) (ofHom φ_R)`. -/
def diagComparisonOpp (S : DGMatrixSubst T) {B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_R : T.toDGA.Hom B_R) :
    cellOppModule (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA)) (S.toMatrixRep.map φ_R) ⟶
      cellOppModule (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) (MatrixRep.ofHom T φ_R) := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let E := DifferentialGraded.leftRightEquivalence k T.toDGA
  let L₁ := cellLeftModule (S.toMatrixRep.map idT) (S.toMatrixRep.map φ_R)
  let L₂ := cellLeftModule (MatrixRep.ofHom T idT) (MatrixRep.ofHom T φ_R)
  let eU₁ : (cellOppModule (S.toMatrixRep.map idT) (S.toMatrixRep.map φ_R)).M ≃ₗ[k]
      CellCarrier T (S.toMatrixRep.map idT) (S.toMatrixRep.map φ_R) := E.underlying L₁
  let eU₂ : (cellOppModule (MatrixRep.ofHom T idT) (MatrixRep.ofHom T φ_R)).M ≃ₗ[k]
      CellCarrier T (MatrixRep.ofHom T idT) (MatrixRep.ofHom T φ_R) := E.underlying L₂
  let fC := S.diagComparisonLin idT φ_R
  refine
    { toFun := eU₂.symm.toLinearMap.comp (fC.comp eU₁.toLinearMap)
      map_smul := fun x a ↦ by
        apply eU₂.injective
        induction a using DirectSum.Decomposition.inductionOn (oppAlgebra T.toDGA).grading with
        | zero => simp
        | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous r a =>
          induction x using DirectSum.Decomposition.inductionOn (cellOppModule _ _).grading with
          | zero => simp
          | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
          | @homogeneous n x =>
            change eU₂ (eU₂.symm (fC (eU₁ (MulOpposite.op a.1 • x.1)))) =
              eU₂ (MulOpposite.op a.1 • eU₂.symm (fC (eU₁ x.1)))
            rw [eU₂.apply_symm_apply]
            have hact₁ : eU₁ (MulOpposite.op a.1 • x.1) =
                ((r * n).negOnePow : ℤ) •
                  cellLeftSMul ((DifferentialGradedAlgebra.opposite k T.toDGA).equiv a.1) (eU₁ x.1) :=
              E.action L₁ r n a.1 x.1 a.2 x.2
            have hmem₂ : eU₂.symm (fC (eU₁ x.1)) ∈
                (cellOppModule (MatrixRep.ofHom T idT) (MatrixRep.ofHom T φ_R)).grading n :=
              (E.grading L₂ n _).mpr (by
                show eU₂ (eU₂.symm (fC (eU₁ x.1))) ∈ L₂.grading n
                rw [eU₂.apply_symm_apply]
                exact S.diagComparisonLin_mem_grading idT φ_R n (eU₁ x.1) ((E.grading L₁ n x.1).mp x.2))
            have hact₂ : eU₂ (MulOpposite.op a.1 • eU₂.symm (fC (eU₁ x.1))) =
                ((r * n).negOnePow : ℤ) •
                  cellLeftSMul ((DifferentialGradedAlgebra.opposite k T.toDGA).equiv a.1)
                    (eU₂ (eU₂.symm (fC (eU₁ x.1)))) :=
              E.action L₂ r n a.1 (eU₂.symm (fC (eU₁ x.1))) a.2 hmem₂
            rw [hact₁, hact₂, eU₂.apply_symm_apply, map_zsmul, S.diagComparisonLin_leftSMul]
      map_grading := fun n x hx ↦
        (E.grading L₂ n _).mpr (by
          show eU₂ (eU₂.symm (fC (eU₁ x))) ∈ L₂.grading n
          rw [eU₂.apply_symm_apply]
          exact S.diagComparisonLin_mem_grading idT φ_R n (eU₁ x) ((E.grading L₁ n x).mp hx))
      map_d := LinearMap.ext fun x ↦ by
        apply eU₂.injective
        change eU₂ (eU₂.symm (fC (eU₁ ((cellOppModule _ _).d x)))) =
          eU₂ ((cellOppModule _ _).d (eU₂.symm (fC (eU₁ x))))
        rw [eU₂.apply_symm_apply,
          show eU₁ ((cellOppModule _ _).d x) = cellTotalD _ _ (eU₁ x) from E.differential L₁ x,
          show eU₂ ((cellOppModule _ _).d (eU₂.symm (fC (eU₁ x)))) =
            cellTotalD _ _ (eU₂ (eU₂.symm (fC (eU₁ x)))) from E.differential L₂ _,
          eU₂.apply_symm_apply]
        exact S.diagComparisonLin_cellTotalD idT φ_R (eU₁ x) }

/-- Reduced opposite comparison morphism over `A₀ᵐᵒᵖ`, whose underlying cochain map is
definitionally equal to `(forgetToCochainComplex _).map (S.diagComparisonRight π π)`. -/
def diagComparisonOppRed (S : DGMatrixSubst T) {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) :
    let idT := DifferentialGradedAlgebra.idHom T.toDGA
    cellOppRedModule ((S.toMatrixRep.map idT).map π) (S.toMatrixRep.map π) ⟶
      cellOppRedModule ((MatrixRep.ofHom T idT).map π) (MatrixRep.ofHom T π) where
  toFun := S.diagComparisonLin π π
  map_smul z c := S.diagComparisonLin_leftSMul π π c.unop z
  map_grading n z hz := S.diagComparisonLin_mem_grading π π n z hz
  map_d := LinearMap.ext fun z ↦ S.diagComparisonLin_cellTotalD π π z

/-- Cochain-complex isomorphism between `cellOppModule R_L R_R` and `(CellBimodule T R_L R_R).rightModule`. -/
def cellOppToRightCochainIso {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    (cellOppModule R_L R_R).toCochainComplex ≅ (CellBimodule T R_L R_R).rightModule.toCochainComplex :=
  let E := DifferentialGraded.leftRightEquivalence k B_L
  let L := cellLeftModule R_L R_R
  let eU : (cellOppModule R_L R_R).M ≃ₗ[k] CellCarrier T R_L R_R := E.underlying L
  let compIso (n : ℤ) :
      (cellOppModule R_L R_R).toCochainComplex.X n ≅
        (CellBimodule T R_L R_R).rightModule.toCochainComplex.X n :=
    LinearEquiv.toModuleIso
      { toFun := fun x ↦ ⟨eU x.1, (E.grading L n x.1).mp x.2⟩
        invFun := fun y ↦ ⟨eU.symm y.1, (E.grading L n _).mpr (by
          have h : eU (eU.symm y.1) = y.1 := eU.apply_symm_apply y.1
          exact h.symm ▸ y.2)⟩
        left_inv := fun x ↦ Subtype.ext (eU.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eU.apply_symm_apply y.1)
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add eU x₁.1 x₂.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul eU c x.1) }
  HomologicalComplex.Hom.isoOfComponents compIso (fun i j hij ↦ by
    ext x
    apply Subtype.ext
    have h1 := toCochainComplex_d_val (cellOppModule R_L R_R) hij x
    have h2 := toCochainComplex_d_val (CellBimodule T R_L R_R).rightModule hij
      ⟨eU x.1, (E.grading L i x.1).mp x.2⟩
    change eU ((cellOppModule R_L R_R).toCochainComplex.d i j x).1 =
      ((CellBimodule T R_L R_R).rightModule.toCochainComplex.d i j ⟨eU x.1, _⟩).1
    exact (congrArg eU h1).trans ((E.differential L x.1).trans h2.symm))

lemma cellOppToRightCochainIso_diagComparison (S : DGMatrixSubst T)
    {B_R : DifferentialGradedAlgebra.{u, u} k} (φ_R : T.toDGA.Hom B_R) :
    (forgetToCochainComplex (oppAlgebra T.toDGA)).map (S.diagComparisonOpp φ_R) ≫
        (cellOppToRightCochainIso (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))
          (MatrixRep.ofHom T φ_R)).hom =
      (cellOppToRightCochainIso (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA))
          (S.toMatrixRep.map φ_R)).hom ≫
        (forgetToCochainComplex B_R).map
          (S.diagComparisonRight (DifferentialGradedAlgebra.idHom T.toDGA) φ_R) := by
  ext n x
  apply Subtype.ext
  let E := DifferentialGraded.leftRightEquivalence k T.toDGA
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let L₂ := cellLeftModule (MatrixRep.ofHom T idT) (MatrixRep.ofHom T φ_R)
  change (E.underlying L₂) ((E.underlying L₂).symm _) = _
  exact (E.underlying L₂).apply_symm_apply _

lemma cellRightBaseChangeIso_diagComparison_id (S : DGMatrixSubst T)
    {B_L C : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (ψ : T.toDGA.Hom C) :
    let idT := DifferentialGradedAlgebra.idHom T.toDGA
    (tensorCompFunctor (regular ψ)).map (S.diagComparisonRight φ_L idT) ≫
        (cellRightBaseChangeIso (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T idT) ψ).hom =
      (cellRightBaseChangeIso (S.toMatrixRep.map φ_L) (S.toMatrixRep.map idT) ψ).hom ≫
        S.diagComparisonRight φ_L ψ := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  refine tensorObj_hom_ext (regular ψ) (S.ΓDiagBimodule φ_L idT).rightModule _ _ fun z c ↦ ?_
  change (cellRightBaseChangeIso _ _ ψ).hom.toFun
      (((tensorCompFunctor (regular ψ)).map (S.diagComparisonRight φ_L idT)).toFun
        (((tensorDGFunctor (regular ψ)).pure _).toLinearMap z c)) =
    (S.diagComparisonRight φ_L ψ).toFun
      ((cellRightBaseChangeIso _ _ ψ).hom.toFun
        (((tensorDGFunctor (regular ψ)).pure _).toLinearMap z c))
  rw [tensorCompFunctor_map_pure']
  let z' : CellCarrier T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map idT) := z
  let c' : C.A := c
  have h1 := cellRightBaseChangeIso_hom_pure (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T idT) ψ
    (S.diagComparisonLin φ_L idT z') c'
  have h2 := cellRightBaseChangeIso_hom_pure (S.toMatrixRep.map φ_L) (S.toMatrixRep.map idT) ψ z' c'
  change (cellRightBaseChangeIso (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T idT) ψ).hom.toFun
      (((tensorDGFunctor (regular ψ)).pure (CellBimodule T (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T idT)).rightModule).toLinearMap
        (S.diagComparisonLin φ_L idT z') c') =
    (S.diagComparisonRight φ_L ψ).toFun
      ((cellRightBaseChangeIso (S.toMatrixRep.map φ_L) (S.toMatrixRep.map idT) ψ).hom.toFun
        (((tensorDGFunctor (regular ψ)).pure (CellBimodule T (S.toMatrixRep.map φ_L) (S.toMatrixRep.map idT)).rightModule).toLinearMap
          z' c'))
  rw [h1, h2]
  exact (congrArg (MulOpposite.op c' • ·) (S.cellRightPush_diagComparisonLin_id φ_L ψ z')).trans
    (S.diagComparisonLin_rightSMul φ_L ψ c' _).symm

set_option maxHeartbeats 1600000 in
lemma cellOppBaseChangeIso_diagComparison (S : DGMatrixSubst T)
    {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) :
    let idT := DifferentialGradedAlgebra.idHom T.toDGA
    let N := regular (oppH0QuotHom (isConnective_freeQuiver T) π)
    (tensorCompFunctor N).map (S.diagComparisonOpp π) ≫
        (cellOppBaseChangeIso (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π).hom =
      (cellOppBaseChangeIso (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π).hom ≫
        S.diagComparisonOppRed π := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let N := regular (oppH0QuotHom (isConnective_freeQuiver T) π)
  let E := DifferentialGraded.leftRightEquivalence k T.toDGA
  let L₁ := cellLeftModule (S.toMatrixRep.map idT) (S.toMatrixRep.map π)
  let L₂ := cellLeftModule (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π)
  let eU₁ : (cellOppModule (S.toMatrixRep.map idT) (S.toMatrixRep.map π)).M ≃ₗ[k]
      CellCarrier T (S.toMatrixRep.map idT) (S.toMatrixRep.map π) := E.underlying L₁
  let eU₂ : (cellOppModule (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π)).M ≃ₗ[k]
      CellCarrier T (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) := E.underlying L₂
  refine tensorObj_hom_ext N (cellOppModule (S.toMatrixRep.map idT) (S.toMatrixRep.map π)) _ _ fun z c ↦ ?_
  change (cellOppBaseChangeIso (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π).hom.toFun
      (((tensorCompFunctor N).map (S.diagComparisonOpp π)).toFun
        (((tensorDGFunctor N).pure _).toLinearMap z c)) =
    (S.diagComparisonOppRed π).toFun
      ((cellOppBaseChangeIso (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π).hom.toFun
        (((tensorDGFunctor N).pure _).toLinearMap z c))
  rw [tensorCompFunctor_map_pure']
  let c' : A₀ᵐᵒᵖ := c
  have h1 := cellOppBaseChangeIso_hom_pure (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π
    ((S.diagComparisonOpp π).toFun z) c'
  have h2 := cellOppBaseChangeIso_hom_pure (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π z c'
  have hL : (cellOppBaseChangeIso (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π).hom.toFun
        (((tensorDGFunctor N).pure (cellOppModule (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π))).toLinearMap
          ((S.diagComparisonOpp π).toFun z) c) =
      cellLeftSMul c'.unop (cellLeftPush (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π
        (eU₂ ((S.diagComparisonOpp π).toFun z))) := h1
  have hR : (S.diagComparisonOppRed π).toFun
        ((cellOppBaseChangeIso (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π).hom.toFun
          (((tensorDGFunctor N).pure (cellOppModule (S.toMatrixRep.map idT) (S.toMatrixRep.map π))).toLinearMap
            z c)) =
      S.diagComparisonLin π π (cellLeftSMul c'.unop
        (cellLeftPush (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π (eU₁ z))) :=
    congrArg (S.diagComparisonOppRed π).toFun h2
  have hmid : cellLeftSMul c'.unop (cellLeftPush (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π
        (eU₂ ((S.diagComparisonOpp π).toFun z))) =
      S.diagComparisonLin π π (cellLeftSMul c'.unop
        (cellLeftPush (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π (eU₁ z))) := by
    have hU : eU₂ ((S.diagComparisonOpp π).toFun z) = S.diagComparisonLin idT π (eU₁ z) :=
      eU₂.apply_symm_apply _
    let w : CellCarrier T (S.toMatrixRep.map π) (S.toMatrixRep.map π) :=
      cellLeftPush (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π (eU₁ z)
    have hpush : cellLeftPush (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π
        (S.diagComparisonLin idT π (eU₁ z)) = S.diagComparisonLin π π w :=
      S.cellLeftPush_diagComparisonLin_id π π (eU₁ z)
    let push := cellLeftPush (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π
    let sm := cellLeftSMul (R_L := MatrixRep.ofHom T π) (R_R := MatrixRep.ofHom T π) c'.unop
    exact (congrArg sm ((congrArg (fun x ↦ push x) hU).trans hpush)).trans
      (S.diagComparisonLin_leftSMul π π c'.unop w).symm
  exact hL.trans (hmid.trans hR.symm)

/-- Helper: if `derivedTensorFunctorCounit N` is invertible on `M₁` and `M₂`, and `f ⊗_A N` is a
quasi-isomorphism, then `(derivedTensorFunctor N).map (Q f)` is an isomorphism in `D(B)`. -/
private lemma isIso_derivedTensor_map_of_counit_iso {A B : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A B)
    {M₁ M₂ : DifferentialGradedModule.{u, u, u} A} (f : M₁ ⟶ M₂)
    (hc₁ : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M₁)))
    (hc₂ : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M₂)))
    (hq : QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map f))) :
    IsIso ((derivedTensorFunctor N).map
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).map f)) := by
  let Q := toHomotopyCategory A
  let L := (quasiIsomorphisms' A).Q
  have hnat := (derivedTensorFunctorCounit N).naturality (Q.map f)
  have hqB : IsIso ((quasiIsomorphisms' B).Q.map
      ((toHomotopyCategory B).map ((tensorCompFunctor N).map f))) :=
    (isIso_q_map_toHomotopyCategory_map_iff B ((tensorCompFunctor N).map f)).2 hq
  have hnatq := (tensorCompFunctor_quotient N).hom.naturality f
  have hord : IsIso ((tensorHomotopyFunctor N ⋙ (quasiIsomorphisms' B).Q).map (Q.map f)) := by
    change IsIso ((quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map (Q.map f)))
    have heq : (tensorHomotopyFunctor N).map (Q.map f) =
        (tensorCompFunctor_quotient N).inv.app M₁ ≫
          (toHomotopyCategory B).map ((tensorCompFunctor N).map f) ≫
          (tensorCompFunctor_quotient N).hom.app M₂ := by
      have := congrArg (fun g ↦ (tensorCompFunctor_quotient N).inv.app M₁ ≫ g) hnatq
      simpa using this.symm
    rw [heq, Functor.map_comp, Functor.map_comp]
    infer_instance
  have hcomp : IsIso ((derivedTensorFunctor N).map
        ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).map f) ≫
      (derivedTensorFunctorCounit N).app (Q.obj M₂)) := by
    change IsIso ((L ⋙ derivedTensorFunctor N).map (Q.map f) ≫
      (derivedTensorFunctorCounit N).app (Q.obj M₂))
    rw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hc₁ hord
  exact IsIso.of_isIso_comp_right _ ((derivedTensorFunctorCounit N).app (Q.obj M₂))

/-- **Two-step connective reduction (Part 2):** if the reduced diagonal comparison
`Γ Δ_T → Δ_T` over `H⁰(T)` is a quasi-isomorphism, then the full diagonal comparison
`Γ Δ_{T, T} → DiagRes T` over `T` is a quasi-isomorphism. -/
theorem quasiIso_diagComparisonRight_id_of_reduced' (S : DGMatrixSubst T)
    {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (hred : QuasiIso ((forgetToCochainComplex _).map (S.diagComparisonRight π π))) :
    QuasiIso ((forgetToCochainComplex T.toDGA).map
      (S.diagComparisonRight (DifferentialGradedAlgebra.idHom T.toDGA)
        (DifferentialGradedAlgebra.idHom T.toDGA))) := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let hT := isConnective_freeQuiver T
  have hA₀ : IsConnective (DifferentialGradedAlgebra.degreeZero k A₀) :=
    fun n hn ↦ by simp [degreeZero, degreeZeroGrading, ne_of_gt hn]
  -- Step 1: reduce on the left over `oppAlgebra T.toDGA`.
  have hq_opp : QuasiIso ((forgetToCochainComplex (oppAlgebra T.toDGA)).map (S.diagComparisonOpp π)) := by
    let π_op := oppH0QuotHom hT π
    refine quasiIso_of_derivedTensor_regular_isIso (isConnective_oppAlgebra hT) π_op
      (isH0Quotient_oppH0QuotHom hT π hπ)
      (S.diagComparisonOpp π)
      ⟨0, fun i hi ↦ cellOppModule_exactAt_pos hT hA₀ _ _ i hi⟩
      ⟨0, fun i hi ↦ cellOppModule_exactAt_pos hT hA₀ _ _ i hi⟩ ?_
    refine isIso_derivedTensor_map_of_counit_iso (regular π_op) (S.diagComparisonOpp π)
      (isIso_derivedTensorFunctorCounit_cellBimodule_opp _ _ _)
      (isIso_derivedTensorFunctorCounit_cellBimodule_opp _ _ _) ?_
    have hred_opp : QuasiIso ((forgetToCochainComplex _).map (S.diagComparisonOppRed π)) := hred
    let eL := cellOppBaseChangeIso (S.toMatrixRep.map idT) (S.toMatrixRep.map π) π
    let eR := cellOppBaseChangeIso (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π) π
    have hnat : (forgetToCochainComplex _).map ((tensorCompFunctor (regular π_op)).map (S.diagComparisonOpp π)) ≫
        (forgetToCochainComplex _).map eR.hom =
        (forgetToCochainComplex _).map eL.hom ≫ (forgetToCochainComplex _).map (S.diagComparisonOppRed π) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (forgetToCochainComplex _).map (S.cellOppBaseChangeIso_diagComparison π)
    have heL : QuasiIso ((forgetToCochainComplex _).map eL.hom) := inferInstance
    have heR : QuasiIso ((forgetToCochainComplex _).map eR.hom) := inferInstance
    have h1 : QuasiIso ((forgetToCochainComplex _).map eL.hom ≫
        (forgetToCochainComplex _).map (S.diagComparisonOppRed π)) :=
      (quasiIso_iff_comp_left ((forgetToCochainComplex _).map eL.hom) _).2 hred_opp
    rw [← hnat] at h1
    exact (quasiIso_iff_comp_right _ ((forgetToCochainComplex _).map eR.hom)).1 h1
  -- Transfer quasi-isomorphism from `diagComparisonOpp π` to `diagComparisonRight idT π`.
  have hq_mid : QuasiIso ((forgetToCochainComplex _).map (S.diagComparisonRight idT π)) := by
    have h1 : QuasiIso ((forgetToCochainComplex (oppAlgebra T.toDGA)).map (S.diagComparisonOpp π) ≫
        (cellOppToRightCochainIso (MatrixRep.ofHom T idT) (MatrixRep.ofHom T π)).hom) :=
      (quasiIso_iff_comp_right _ _).2 hq_opp
    rw [S.cellOppToRightCochainIso_diagComparison π] at h1
    exact (quasiIso_iff_comp_left _ _).1 h1
  -- Step 2: reduce on the right over `T.toDGA`.
  refine quasiIso_of_derivedTensor_regular_isIso hT π hπ
    (S.diagComparisonRight idT idT)
    ⟨0, fun i hi ↦ cellRightModule_exactAt_pos hT hT _ _ i hi⟩
    ⟨0, fun i hi ↦ cellRightModule_exactAt_pos hT hT _ _ i hi⟩ ?_
  refine isIso_derivedTensor_map_of_counit_iso (regular π) (S.diagComparisonRight idT idT)
    (isIso_derivedTensorFunctorCounit_cellBimodule _ _ _)
    (isIso_derivedTensorFunctorCounit_cellBimodule _ _ _) ?_
  let eL : (tensorCompFunctor (regular π)).obj (S.ΓDiagBimodule idT idT).rightModule ≅
      (S.ΓDiagBimodule idT π).rightModule :=
    cellRightBaseChangeIso (S.toMatrixRep.map idT) (S.toMatrixRep.map idT) π
  let eR : (tensorCompFunctor (regular π)).obj (DiagBimodule T idT idT).rightModule ≅
      (DiagBimodule T idT π).rightModule :=
    cellRightBaseChangeIso (MatrixRep.ofHom T idT) (MatrixRep.ofHom T idT) π
  have hnat : (forgetToCochainComplex _).map ((tensorCompFunctor (regular π)).map (S.diagComparisonRight idT idT)) ≫
      (forgetToCochainComplex _).map eR.hom =
      (forgetToCochainComplex _).map eL.hom ≫ (forgetToCochainComplex _).map (S.diagComparisonRight idT π) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (forgetToCochainComplex _).map (S.cellRightBaseChangeIso_diagComparison_id idT π)
  have heL : QuasiIso ((forgetToCochainComplex _).map eL.hom) := inferInstance
  have heR : QuasiIso ((forgetToCochainComplex _).map eR.hom) := inferInstance
  have h1 : QuasiIso ((forgetToCochainComplex _).map eL.hom ≫
      (forgetToCochainComplex _).map (S.diagComparisonRight idT π)) :=
    (quasiIso_iff_comp_left ((forgetToCochainComplex _).map eL.hom) _).2 hq_mid
  rw [← hnat] at h1
  exact (quasiIso_iff_comp_right _ ((forgetToCochainComplex _).map eR.hom)).1 h1

theorem quasiIso_diagComparisonRight_id_of_reduced (S : DGMatrixSubst T)
    (hred : QuasiIso ((forgetToCochainComplex _).map S.reducedDiagComparison)) :
    QuasiIso ((forgetToCochainComplex T.toDGA).map
      (S.diagComparisonRight (DifferentialGradedAlgebra.idHom T.toDGA)
        (DifferentialGradedAlgebra.idHom T.toDGA))) :=
  S.quasiIso_diagComparisonRight_id_of_reduced' _
    (isH0Quotient_h0QuotHom T.toDGA (isConnective_freeQuiver T)) hred

end DGMatrixSubst

end GorensteinSymmetry.Part23
