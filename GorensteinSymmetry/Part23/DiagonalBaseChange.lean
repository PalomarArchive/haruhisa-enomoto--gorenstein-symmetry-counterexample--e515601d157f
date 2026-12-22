module

public import GorensteinSymmetry.Part23.DiagonalCells

/-! # Base change for the diagonal and the opposite module -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

variable {k : Type u} [Field k]

section CellPush

variable {T : FreeGradedQuiverDGA k} {B_L B_R C_L C_R : DifferentialGradedAlgebra.{u, u} k}
  (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)
  (φ : B_L.Hom C_L) (ψ : B_R.Hom C_R)

/-- Simultaneous change of coefficients on both sides of the diagonal. -/
def cellPush : CellCarrier T R_L R_R →ₗ[k] CellCarrier T (R_L.map φ) (R_R.map ψ) :=
  cellLift R_L R_R
    (fun v α β ↦ (cell0Pair (R_L.map φ) (R_R.map ψ) v α β).compl₁₂
      φ.toAlgebraHom.toLinearMap ψ.toAlgebraHom.toLinearMap)
    (fun g α β ↦ (cell1Pair (R_L.map φ) (R_R.map ψ) g α β).compl₁₂
      φ.toAlgebraHom.toLinearMap ψ.toAlgebraHom.toLinearMap)

lemma cellPush_cell0 (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cellPush R_L R_R φ ψ (cell0 v α β a b) =
      cell0 (R_L := R_L.map φ) (R_R := R_R.map ψ) v α β (φ.toAlgebraHom a) (ψ.toAlgebraHom b) := by
  unfold cellPush
  rw [cellLift_cell0, LinearMap.compl₁₂_apply, cell0Pair_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul]
  exact (cell0_idem_left (R_L := R_L.map φ) (R_R := R_R.map ψ) v α β _ _).trans
    (cell0_idem_right (R_L := R_L.map φ) (R_R := R_R.map ψ) v α β _ _)

lemma cellPush_cell1 (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g))
    (a : B_L.A) (b : B_R.A) :
    cellPush R_L R_R φ ψ (cell1 g α β a b) =
      cell1 (R_L := R_L.map φ) (R_R := R_R.map ψ) g α β (φ.toAlgebraHom a) (ψ.toAlgebraHom b) := by
  unfold cellPush
  rw [cellLift_cell1, LinearMap.compl₁₂_apply, cell1Pair_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul]
  exact (cell1_idem_left (R_L := R_L.map φ) (R_R := R_R.map ψ) g α β _ _).trans
    (cell1_idem_right (R_L := R_L.map φ) (R_R := R_R.map ψ) g α β _ _)

lemma cellPush_leftSMul
    (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellPush R_L R_R φ ψ (cellLeftSMul a z) =
      cellLeftSMul (φ.toAlgebraHom a) (cellPush R_L R_R φ ψ z) := by
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z₁ z₂ h₁ h₂ => rw [cellLeftSMul_add, map_add, h₁, h₂, map_add, cellLeftSMul_add]
  | hc0 v α β a' b => rw [cellLeftSMul_cell0, cellPush_cell0, cellPush_cell0, cellLeftSMul_cell0, map_mul]
  | hc1 g α β a' b => rw [cellLeftSMul_cell1, cellPush_cell1, cellPush_cell1, cellLeftSMul_cell1, map_mul]

lemma cellPush_rightSMul
    (b : B_R.A) (z : CellCarrier T R_L R_R) :
    cellPush R_L R_R φ ψ (MulOpposite.op b • z) =
      MulOpposite.op (ψ.toAlgebraHom b) • cellPush R_L R_R φ ψ z := by
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
  | hc0 v α β a b' => rw [cellRightSMul_cell0, cellPush_cell0, cellPush_cell0, cellRightSMul_cell0, map_mul]
  | hc1 g α β a b' => rw [cellRightSMul_cell1, cellPush_cell1, cellPush_cell1, cellRightSMul_cell1, map_mul]

lemma cellPush_cellDeriv
    (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v) (x : PathAlg k T.toFreeGradedQuiver) :
    cellPush R_L R_R φ ψ (cellDeriv R_L R_R u v α β x) =
      cellDeriv (R_L.map φ) (R_R.map ψ) u v α β x := by
  have hpath : ∀ {u' v'} (p : GPath T.toFreeGradedQuiver u' v') (α' : R_L.Idx u') (β' : R_R.Idx v'),
      cellPush R_L R_R φ ψ (cellDerivPath R_L R_R p α' β') =
        cellDerivPath (R_L.map φ) (R_R.map ψ) p α' β' := by
    intro u' v' p
    induction p with
    | nil _ => intro α' β'; simp [cellDerivPath]
    | cons g q ih =>
      intro α' β'
      simp only [cellDerivPath, map_add, map_sum, map_zsmul]
      congr 1
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [cellPush_cell1, R_R.map_evalPath]; rfl
      · congr 1
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [cellPush_leftSMul, ih γ β']
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | smul c x hx => simp [map_smul, hx]
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu; subst hv; exact hpath p α β
    · exact map_zero _
    · exact map_zero _

lemma cellPush_cellTotalD
    (z : CellCarrier T R_L R_R) :
    cellPush R_L R_R φ ψ (cellTotalD R_L R_R z) =
      cellTotalD (R_L.map φ) (R_R.map ψ) (cellPush R_L R_R φ ψ z) := by
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | hc0 v α β a b =>
    induction a using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [cell0_add_left, map_add, h₁, h₂]
    | @homogeneous r a =>
      simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0, add_zero,
        cellDiagD_cell0 R_L R_R v α β a.2 b, map_add, map_zsmul, cellPush_cell0,
        cellDiagD_cell0 (R_L.map φ) (R_R.map ψ) v α β (φ.map_grading r a.1 a.2) (ψ.toAlgebraHom b), φ.map_d, ψ.map_d]
  | hc1 g α β a b =>
    induction a using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [cell1_add_left, map_add, h₁, h₂]
    | @homogeneous r a =>
      simp only [cellTotalD, LinearMap.add_apply, cellDiagD_cell1 R_L R_R g α β a.2 b,
        cellTwist_cell1 R_L R_R g α β a.2 b, cellPhi_cell1 R_L R_R g α β a.2 b,
        cellPush_cell1,
        cellDiagD_cell1 (R_L.map φ) (R_R.map ψ) g α β (φ.map_grading r a.1 a.2) (ψ.toAlgebraHom b),
        cellTwist_cell1 (R_L.map φ) (R_R.map ψ) g α β (φ.map_grading r a.1 a.2) (ψ.toAlgebraHom b),
        cellPhi_cell1 (R_L.map φ) (R_R.map ψ) g α β (φ.map_grading r a.1 a.2) (ψ.toAlgebraHom b),
        map_add, map_zsmul, map_sub, map_sum, cellPush_cell0,
        cellPush_leftSMul, cellPush_rightSMul, cellPush_cellDeriv,
        φ.map_d, ψ.map_d, map_mul]
      rfl

lemma cellPush_mem_grading (n : ℤ) (z : CellCarrier T R_L R_R)
    (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) :
    ∀ i, cellPush R_L R_R φ ψ z i ∈ (cellPiece T (R_L.map φ) (R_R.map ψ) i).grading n := by
  intro i
  let V := ((cellPiece T (R_L.map φ) (R_R.map ψ) i).grading n).comap
    (LinearMap.proj i : CellCarrier T (R_L.map φ) (R_R.map ψ) →ₗ[k] _)
  change cellPush R_L R_R φ ψ z ∈ V
  apply cellLift_mem _ _ _ _ _ _ _ hz
  · intro v α β p q a b ha hb he
    exact cell0_mem (R_L.map φ) (R_R.map ψ) v α β (φ.map_grading p a ha) (ψ.map_grading q b hb) he i
  · intro g α β p q a b ha hb he
    exact cell1_mem (R_L.map φ) (R_R.map ψ) g α β (φ.map_grading p a ha) (ψ.map_grading q b hb) he i

end CellPush

-- Give each one-sided specialization its original coefficient type.
-- This makes rewrites independent of the definitional equality R.map (idHom _) = R.
section
variable {T : FreeGradedQuiverDGA k} {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}
  (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (φ_R : B_R.Hom C)

abbrev cellRightPush : CellCarrier T R_L R_R →ₗ[k] CellCarrier T R_L (R_R.map φ_R) :=
  cellPush R_L R_R (idHom B_L) φ_R

lemma cellRightPush_cell0
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cellRightPush R_L R_R φ_R (cell0 v α β a b) =
      cell0 (R_L := R_L) (R_R := R_R.map φ_R) v α β a (φ_R.toAlgebraHom b) :=
  cellPush_cell0 R_L R_R (idHom B_L) φ_R v α β a b

lemma cellRightPush_cell1
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    cellRightPush R_L R_R φ_R (cell1 g α β a b) =
      cell1 (R_L := R_L) (R_R := R_R.map φ_R) g α β a (φ_R.toAlgebraHom b) :=
  cellPush_cell1 R_L R_R (idHom B_L) φ_R g α β a b

lemma cellRightPush_rightSMul
    (b : B_R.A) (z : CellCarrier T R_L R_R) :
    cellRightPush R_L R_R φ_R (MulOpposite.op b • z) =
      MulOpposite.op (φ_R.toAlgebraHom b) • cellRightPush R_L R_R φ_R z :=
  cellPush_rightSMul R_L R_R (idHom B_L) φ_R b z

lemma cellRightPush_cellTotalD
    (z : CellCarrier T R_L R_R) :
    cellRightPush R_L R_R φ_R (cellTotalD R_L R_R z) =
      cellTotalD R_L (R_R.map φ_R) (cellRightPush R_L R_R φ_R z) :=
  cellPush_cellTotalD R_L R_R (idHom B_L) φ_R z

lemma cellRightPush_mem_grading
    (n : ℤ)
    (z : CellCarrier T R_L R_R) (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) :
    ∀ i, cellRightPush R_L R_R φ_R z i ∈ (cellPiece T R_L (R_R.map φ_R) i).grading n :=
  cellPush_mem_grading R_L R_R (idHom B_L) φ_R n z hz

end

section
variable {T : FreeGradedQuiverDGA k} {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}
  (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (φ_L : B_L.Hom C)

abbrev cellLeftPush : CellCarrier T R_L R_R →ₗ[k] CellCarrier T (R_L.map φ_L) R_R :=
  cellPush R_L R_R φ_L (idHom B_R)

lemma cellLeftPush_cell0
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cellLeftPush R_L R_R φ_L (cell0 v α β a b) =
      cell0 (R_L := R_L.map φ_L) (R_R := R_R) v α β (φ_L.toAlgebraHom a) b :=
  cellPush_cell0 R_L R_R φ_L (idHom B_R) v α β a b

lemma cellLeftPush_cell1
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    cellLeftPush R_L R_R φ_L (cell1 g α β a b) =
      cell1 (R_L := R_L.map φ_L) (R_R := R_R) g α β (φ_L.toAlgebraHom a) b :=
  cellPush_cell1 R_L R_R φ_L (idHom B_R) g α β a b

lemma cellLeftPush_leftSMul
    (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftPush R_L R_R φ_L (cellLeftSMul a z) =
      cellLeftSMul (φ_L.toAlgebraHom a) (cellLeftPush R_L R_R φ_L z) :=
  cellPush_leftSMul R_L R_R φ_L (idHom B_R) a z

lemma cellLeftPush_cellTotalD
    (z : CellCarrier T R_L R_R) :
    cellLeftPush R_L R_R φ_L (cellTotalD R_L R_R z) =
      cellTotalD (R_L.map φ_L) R_R (cellLeftPush R_L R_R φ_L z) :=
  cellPush_cellTotalD R_L R_R φ_L (idHom B_R) z

lemma cellLeftPush_mem_grading
    (n : ℤ)
    (z : CellCarrier T R_L R_R) (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) :
    ∀ i, cellLeftPush R_L R_R φ_L z i ∈ (cellPiece T (R_L.map φ_L) R_R i).grading n :=
  cellPush_mem_grading R_L R_R φ_L (idHom B_R) n z hz

end

/-- Balancing against the regular bimodule holds for arbitrary elements,
by decomposing each factor into homogeneous pieces. -/
lemma pure_regular_balance {B C : DifferentialGradedAlgebra.{u, u} k}
    (φ : B.Hom C) (M : DifferentialGradedModule.{u,u,u} B)
    (x : M.M) (b : B.A) (c : C.A) :
    let pure : M.M →ₗ[k] C.A →ₗ[k] ((tensorCompFunctor (regular φ)).obj M).M :=
      ((tensorDGFunctor (regular φ)).pure M).toLinearMap
    pure (MulOpposite.op b • x) c = pure x (φ.toAlgebraHom b * c) := by
  intro pureM
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add b₁ b₂ h₁ h₂ =>
    simp only [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, add_mul, h₁, h₂]
  | @homogeneous n b =>
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [smul_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    | add x₁ x₂ h₁ h₂ =>
      rw [smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
    | @homogeneous p x =>
      induction c using DirectSum.Decomposition.inductionOn C.grading with
      | zero => simp
      | add c₁ c₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
      | @homogeneous q c =>
        have hb := ((tensorDGFunctor (regular φ)).pure M).balance p q n x ⟨c.1, c.2⟩ b
        have hact : ((((regularBimoduleStructure φ).val.action n b).v q (q + n) (by omega) c).1 : C.A) =
            φ.toAlgebraHom b.1 * c.1 := regularBimoduleStructure_action φ n q b c
        exact hb.trans (congrArg (pureM x.1) hact)

/-- **Right base-change isomorphism for `CellBimodule`:**
`CellBimodule T R_L R_R ⊗_{B_R} C ≅ CellBimodule T R_L (R_R.map φ_R)`. -/
def cellRightBaseChangeIso {T : FreeGradedQuiverDGA k} {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (φ_R : B_R.Hom C) :
    (tensorCompFunctor (regular φ_R)).obj (CellBimodule T R_L R_R).rightModule ≅
      (CellBimodule T R_L (R_R.map φ_R)).rightModule := by
  let M := (CellBimodule T R_L R_R).rightModule
  let W := (CellBimodule T R_L (R_R.map φ_R)).rightModule
  let N := regular φ_R
  let pushM : M.M →ₗ[k] W.M := cellRightPush R_L R_R φ_R
  let toC : N.rightModule.M → C.A := fun x ↦ x
  let fLin : M.M →ₗ[k] N.rightModule.M →ₗ[k] W.M :=
    LinearMap.mk₂ k (fun z c ↦ MulOpposite.op (toC c) • pushM z)
      (fun z₁ z₂ c ↦ by rw [map_add, smul_add])
      (fun r z c ↦ by rw [map_smul, smul_comm])
      (fun z c₁ c₂ ↦ by rw [show toC (c₁ + c₂) = toC c₁ + toC c₂ from rfl, MulOpposite.op_add, add_smul])
      (fun r z c ↦ by rw [show toC (r • c) = r • toC c from rfl, MulOpposite.op_smul, smul_assoc])
  let blm : BalancedBilinearMap M N W :=
    { toLinearMap := fLin
      map_grading := fun p q z c ↦
        W.smul_mem p q (pushM z.1) (toC c.1) (cellRightPush_mem_grading R_L R_R φ_R p z.1 z.2) c.2
      map_d := fun p z c ↦ by
        let z' : CellCarrier T R_L R_R := z.1
        let c' : C.A := toC c
        show cellTotalD R_L (R_R.map φ_R) (MulOpposite.op c' • cellRightPush R_L R_R φ_R z') =
          MulOpposite.op c' • cellRightPush R_L R_R φ_R (cellTotalD R_L R_R z') +
          (p.negOnePow : ℤ) • (MulOpposite.op (C.d c') • cellRightPush R_L R_R φ_R z')
        induction c' using DirectSum.Decomposition.inductionOn C.grading with
        | zero => simp
        | add c₁ c₂ h₁ h₂ =>
          simp only [MulOpposite.op_add, add_smul, map_add, smul_add] at h₁ h₂ ⊢
          rw [h₁, h₂]; abel
        | @homogeneous s c =>
          rw [cellTotalD_rightLeibniz R_L (R_R.map φ_R) p s _ c.1
            (cellRightPush_mem_grading R_L R_R φ_R p z' z.2) c.2, cellRightPush_cellTotalD]
      balance := fun p q n z c b ↦ by
        let z' : CellCarrier T R_L R_R := z.1
        let c' : C.A := toC c.1
        show MulOpposite.op c' • cellRightPush R_L R_R φ_R (MulOpposite.op b.1 • z') =
          MulOpposite.op (toC (((regularBimoduleStructure φ_R).val.action n b).v q (q + n) (by omega) c).1) •
            cellRightPush R_L R_R φ_R z'
        rw [cellRightPush_rightSMul, show toC (((regularBimoduleStructure φ_R).val.action n b).v q (q + n) (by omega) c).1 =
            φ_R.toAlgebraHom b.1 * c' from regularBimoduleStructure_action φ_R n q b c,
          ← mul_smul, ← MulOpposite.op_mul]
      map_right := fun z c c' ↦ by
        let c₁ : C.A := toC c; let c₂ : C.A := c'
        show MulOpposite.op (c₁ * c₂) • cellRightPush R_L R_R φ_R z =
          MulOpposite.op c₂ • (MulOpposite.op c₁ • cellRightPush R_L R_R φ_R z)
        rw [MulOpposite.op_mul, mul_smul] }
  let pure : CellCarrier T R_L R_R →ₗ[k] C.A →ₗ[k] ((tensorCompFunctor N).obj M).M :=
    ((tensorDGFunctor N).pure M).toLinearMap
  let invC : CellCarrier T R_L (R_R.map φ_R) →ₗ[k] ((tensorCompFunctor N).obj M).M :=
    cellLift R_L (R_R.map φ_R)
      (fun v α β ↦ LinearMap.mk₂ k
        (fun a c ↦ pure (cell0 (R_L := R_L) (R_R := R_R) v α β a (R_R.idem β).val) c)
        (fun a₁ a₂ c ↦ by rw [cell0_add_left, map_add, LinearMap.add_apply])
        (fun r a c ↦ by rw [cell0_smul_left, map_smul, LinearMap.smul_apply])
        (fun a c₁ c₂ ↦ map_add _ c₁ c₂)
        (fun r a c ↦ map_smul _ r c))
      (fun g α β ↦ LinearMap.mk₂ k
        (fun a c ↦ pure (cell1 (R_L := R_L) (R_R := R_R) g α β a (R_R.idem β).val) c)
        (fun a₁ a₂ c ↦ by rw [cell1_add_left, map_add, LinearMap.add_apply])
        (fun r a c ↦ by rw [cell1_smul_left, map_smul, LinearMap.smul_apply])
        (fun a c₁ c₂ ↦ map_add _ c₁ c₂)
        (fun r a c ↦ map_smul _ r c))
  let invLin : W.M →ₗ[k] ((tensorCompFunctor N).obj M).M := invC
  have hinv_cell0 : ∀ (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (c : C.A),
      invC (cell0 (R_L := R_L) (R_R := R_R.map φ_R) v α β a c) =
        pure (cell0 v α β a (R_R.idem β).val) (φ_R.toAlgebraHom (R_R.idem β).val * c) := fun v α β a c ↦ by
    unfold invC
    rw [cellLift_cell0, LinearMap.mk₂_apply, cell0_idem_left]
    rfl
  have hinv_cell1 : ∀ (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (c : C.A),
      invC (cell1 (R_L := R_L) (R_R := R_R.map φ_R) g α β a c) =
        pure (cell1 g α β a (R_R.idem β).val) (φ_R.toAlgebraHom (R_R.idem β).val * c) := fun g α β a c ↦ by
    unfold invC
    rw [cellLift_cell1, LinearMap.mk₂_apply, cell1_idem_left]
    rfl
  have hpure_bal : ∀ (x : CellCarrier T R_L R_R) (b : B_R.A) (c : C.A),
      pure (MulOpposite.op b • x) c = pure x (φ_R.toAlgebraHom b * c) :=
    pure_regular_balance φ_R M
  refine dgModuleIsoFromBalanced N M W blm invLin ?_ ?_
  · intro z c
    let z' : CellCarrier T R_L R_R := z
    let c' : C.A := toC c
    show invC (MulOpposite.op c' • cellRightPush R_L R_R φ_R z') = pure z' c'
    induction z' using cellCarrier_induction with
    | h0 => rw [map_zero, smul_zero, map_zero, map_zero, LinearMap.zero_apply]
    | hadd z₁ z₂ h₁ h₂ => rw [map_add, smul_add, map_add, h₁, h₂, map_add, LinearMap.add_apply]
    | hc0 v α β a b =>
      rw [cellRightPush_cell0, cellRightSMul_cell0, hinv_cell0, ← mul_assoc, ← map_mul,
        ← hpure_bal, cellRightSMul_cell0, ← mul_assoc, (R_R.idem β).idem, cell0_idem_right]
    | hc1 g α β a b =>
      rw [cellRightPush_cell1, cellRightSMul_cell1, hinv_cell1, ← mul_assoc, ← map_mul,
        ← hpure_bal, cellRightSMul_cell1, ← mul_assoc, (R_R.idem β).idem, cell1_idem_right]
  · intro y
    let y' : CellCarrier T R_L (R_R.map φ_R) := y
    let homC : ((tensorCompFunctor N).obj M).M →ₗ[k] CellCarrier T R_L (R_R.map φ_R) :=
      ((tensorDGFunctor N).universal M W blm).choose.toFun
    have hhom_pure : ∀ (z' : CellCarrier T R_L R_R) (c' : C.A),
        homC (pure z' c') = MulOpposite.op c' • cellRightPush R_L R_R φ_R z' := fun z' c' ↦
      ((tensorDGFunctor N).universal M W blm).choose_spec.1 z' c'
    show homC (invC y') = y'
    induction y' using cellCarrier_induction with
    | h0 => rw [map_zero, map_zero]
    | hadd y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | hc0 v α β a c =>
      rw [hinv_cell0, hhom_pure, cellRightPush_cell0, cellRightSMul_cell0, ← mul_assoc, ← map_mul,
        (R_R.idem β).idem]
      exact cell0_idem_right (R_L := R_L) (R_R := R_R.map φ_R) v α β a c
    | hc1 g α β a c =>
      rw [hinv_cell1, hhom_pure, cellRightPush_cell1, cellRightSMul_cell1, ← mul_assoc, ← map_mul,
        (R_R.idem β).idem]
      exact cell1_idem_right (R_L := R_L) (R_R := R_R.map φ_R) g α β a c

lemma cellRightBaseChangeIso_hom_pure {T : FreeGradedQuiverDGA k}
    {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (φ_R : B_R.Hom C)
    (z : CellCarrier T R_L R_R) (c : C.A) :
    (cellRightBaseChangeIso R_L R_R φ_R).hom.toFun
      (((tensorDGFunctor (regular φ_R)).pure (CellBimodule T R_L R_R).rightModule).toLinearMap z c) =
      MulOpposite.op c • cellRightPush R_L R_R φ_R z := by
  unfold cellRightBaseChangeIso
  exact dgModuleIsoFromBalanced_hom_pure (regular φ_R)
    (CellBimodule T R_L R_R).rightModule (CellBimodule T R_L (R_R.map φ_R)).rightModule _ _ _ _ z c

/-- Right dg `(oppAlgebra B_L)`-module corresponding to `cellLeftModule R_L R_R`. -/
abbrev cellOppModule {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    DifferentialGradedModule.{u, u, u} (oppAlgebra B_L) :=
  (DifferentialGraded.leftRightEquivalence k B_L).equivalence.functor.obj (cellLeftModule R_L R_R)

/-- When `B_L` and `B_R` are connective, `cellOppModule R_L R_R` is exact in all degrees `> 0`. -/
lemma cellOppModule_exactAt_pos {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (hL : IsConnective B_L) (hR : IsConnective B_R)
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (n : ℤ) (hn : 0 < n) :
    (cellOppModule R_L R_R).toCochainComplex.ExactAt n := by
  let L := cellLeftModule R_L R_R
  let eU : (cellOppModule R_L R_R).M ≃ₗ[k] CellCarrier T R_L R_R :=
    (DifferentialGraded.leftRightEquivalence k B_L).underlying L
  refine exactAt_of_grading_eq_zero _ n fun z hz ↦ eU.injective ?_
  rw [map_zero]
  have hz' : ∀ i, eU z i ∈ (cellPiece T R_L R_R i).grading n :=
    ((DifferentialGraded.leftRightEquivalence k B_L).grading L n z).mp hz
  funext i
  have hbc : ∀ {m : ℤ}, 0 < m → ∀ w : (DifferentialGraded.baseChangeModule B_L B_R).M,
      w ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading m → w = 0 := fun {m} hm w hw ↦ by
    have hsub : (DifferentialGraded.baseChangeModule B_L B_R).grading m ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨r, s, a, b, ha, hb, hrs, rfl⟩
      show bcTmul a b = 0
      by_cases hr : 0 < r
      · rw [hL.eq_zero_of_pos hr ha, bcTmul_zero_left]
      · rw [hR.eq_zero_of_pos (by omega) hb, bcTmul_zero_right]
    exact hsub hw
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact Subtype.ext (hbc (by omega) (eU z (Sum.inl ⟨v, α, β⟩)).1 (hz' (Sum.inl ⟨v, α, β⟩)))
  · have hdeg := T.deg_nonpos g
    exact Subtype.ext (hbc (by omega) (eU z (Sum.inr ⟨g, α, β⟩)).1 (hz' (Sum.inr ⟨g, α, β⟩)))

/-- **Left/opposite dévissage for `CellBimodule` when `B_R = degreeZero k A₀`:**
`derivedTensorFunctorCounit N` is invertible at `cellOppModule R_L R_R` for every
`(oppAlgebra B_L, C)`-bimodule `N`. -/
theorem isIso_derivedTensorFunctorCounit_cellBimodule_opp
    {T : FreeGradedQuiverDGA k} {B_L C : DifferentialGradedAlgebra.{u, u} k}
    {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T (DifferentialGradedAlgebra.degreeZero k A₀))
    (N : DifferentialGraded.Bimodule (oppAlgebra B_L) C) :
    IsIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory (oppAlgebra B_L)).obj (cellOppModule R_L R_R))) := by
  let E := DifferentialGraded.leftRightEquivalence k B_L
  let oppPiece (i : CellIdx T R_L R_R) : DifferentialGradedModule.{u, u, u} (oppAlgebra B_L) :=
    E.equivalence.functor.obj (cellLeftPiece T R_L R_R i)
  let ePiece (i : CellIdx T R_L R_R) : (oppPiece i).M ≃ₗ[k] (cellPiece T R_L R_R i).M :=
    match i with
    | Sum.inl ⟨v, α, β⟩ => E.underlying (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0)
    | Sum.inr ⟨g, α, β⟩ => E.underlying (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g - 1))
  let eAll : (Π i, (oppPiece i).M) ≃ₗ[k] CellCarrier T R_L R_R :=
    { toFun := fun f i ↦ ePiece i (f i)
      invFun := fun z i ↦ (ePiece i).symm (z i)
      left_inv := fun f ↦ funext fun i ↦ (ePiece i).symm_apply_apply (f i)
      right_inv := fun z ↦ funext fun i ↦ (ePiece i).apply_symm_apply (z i)
      map_add' := fun f g ↦ funext fun i ↦ map_add (ePiece i) (f i) (g i)
      map_smul' := fun c f ↦ funext fun i ↦ map_smul (ePiece i) c (f i) }
  let dOpp : (Π i, (oppPiece i).M) →ₗ[k] (Π i, (oppPiece i).M) :=
    eAll.symm.toLinearMap.comp ((cellTotalD R_L R_R).comp eAll.toLinearMap)
  have hd_sq : dOpp ∘ₗ dOpp = 0 := by
    apply LinearMap.ext; intro f
    change eAll.symm (cellTotalD R_L R_R (eAll (eAll.symm (cellTotalD R_L R_R (eAll f))))) = 0
    rw [eAll.apply_symm_apply]
    have h0 := LinearMap.congr_fun (cellTotalD_sq R_L R_R) (eAll f)
    change cellTotalD R_L R_R (cellTotalD R_L R_R (eAll f)) = 0 at h0
    rw [h0, map_zero]
  have hmem_ePiece : ∀ (i : CellIdx T R_L R_R) (n : ℤ) (x : (oppPiece i).M),
      x ∈ (oppPiece i).grading n ↔ ePiece i x ∈ (cellPiece T R_L R_R i).grading n := fun i n x ↦ by
    rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
    · exact E.grading (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0) n x
    · exact E.grading (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g - 1)) n x
  have hd_mem : ∀ (n : ℤ) (f : Π i, (oppPiece i).M),
      (∀ i, f i ∈ (oppPiece i).grading n) → ∀ i, dOpp f i ∈ (oppPiece i).grading (n + 1) := by
    intro n f hf i
    rw [hmem_ePiece]
    change ePiece i ((ePiece i).symm (cellTotalD R_L R_R (eAll f) i)) ∈ _
    rw [(ePiece i).apply_symm_apply]
    exact cellTotalD_mem R_L R_R n (eAll f) (fun j ↦ (hmem_ePiece j n (f j)).mp (hf j)) i
  have hd_leib : ∀ (n s : ℤ) (f : Π i, (oppPiece i).M) (a : (oppAlgebra B_L).A),
      (∀ i, f i ∈ (oppPiece i).grading n) → a ∈ (oppAlgebra B_L).grading s →
      dOpp (MulOpposite.op a • f) =
        MulOpposite.op a • dOpp f + (n.negOnePow : ℤ) • (MulOpposite.op ((oppAlgebra B_L).d a) • f) := by
    intro n s f a hf ha
    apply eAll.injective
    have heAll_smul : ∀ (r m : ℤ) (c : (oppAlgebra B_L).A) (g : Π i, (oppPiece i).M),
        c ∈ (oppAlgebra B_L).grading r → (∀ i, g i ∈ (oppPiece i).grading m) →
        eAll (MulOpposite.op c • g) =
          ((r * m).negOnePow : ℤ) • cellLeftSMul ((DifferentialGradedAlgebra.opposite k B_L).equiv c) (eAll g) := by
      intro r m c g hc hg
      funext i
      rcases i with ⟨v, α, β⟩ | ⟨g', α, β⟩
      · exact E.action (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0) r m c
          (g (Sum.inl ⟨v, α, β⟩)) hc (hg (Sum.inl ⟨v, α, β⟩))
      · exact E.action (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g' - 1)) r m c
          (g (Sum.inr ⟨g', α, β⟩)) hc (hg (Sum.inr ⟨g', α, β⟩))
    have haB : (DifferentialGradedAlgebra.opposite k B_L).equiv a ∈ B_L.grading s :=
      ((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff s a).mp ha
    have hdaB : (DifferentialGradedAlgebra.opposite k B_L).equiv ((oppAlgebra B_L).d a) =
        B_L.d ((DifferentialGradedAlgebra.opposite k B_L).equiv a) :=
      (DifferentialGradedAlgebra.opposite k B_L).map_d a
    have hL : eAll (dOpp (MulOpposite.op a • f)) = cellTotalD R_L R_R (eAll (MulOpposite.op a • f)) :=
      eAll.apply_symm_apply _
    rw [hL, heAll_smul s n a f ha hf, map_zsmul]
    have hleft : cellTotalD R_L R_R (cellLeftSMul ((DifferentialGradedAlgebra.opposite k B_L).equiv a) (eAll f)) =
        cellLeftSMul (B_L.d ((DifferentialGradedAlgebra.opposite k B_L).equiv a)) (eAll f) +
        (s.negOnePow : ℤ) • cellLeftSMul ((DifferentialGradedAlgebra.opposite k B_L).equiv a)
          (cellTotalD R_L R_R (eAll f)) :=
      (cellLeftModule R_L R_R).leibniz s n ((DifferentialGradedAlgebra.opposite k B_L).equiv a)
        (eAll f) haB (fun i ↦ (hmem_ePiece i n (f i)).mp (hf i))
    rw [hleft, map_add, map_zsmul,
      heAll_smul s (n + 1) a (dOpp f) ha (hd_mem n f hf),
      heAll_smul (s + 1) n ((oppAlgebra B_L).d a) f ((oppAlgebra B_L).d_mem s a ha) hf, hdaB]
    have hdop_e : eAll (dOpp f) = cellTotalD R_L R_R (eAll f) := eAll.apply_symm_apply _
    rw [hdop_e, smul_add, smul_smul, smul_smul, add_comm]
    congr 1
    · congr 1
      rw [← Units.val_mul, ← Int.negOnePow_add]
      have hpar : s * n + s = s * (n + 1) := by ring
      rw [hpar]
    · congr 1
      rw [← Units.val_mul, ← Int.negOnePow_add]
      have hpar : n + (s + 1) * n = s * n + 2 * n := by ring
      rw [hpar, Int.negOnePow_add]
      have hev : (2 * n).negOnePow = 1 := Int.negOnePow_even _ ⟨n, by ring⟩
      rw [hev, mul_one]
  let twM := twistedFinitePi oppPiece dOpp hd_sq hd_mem hd_leib
  have hsingle (i) (y : (oppPiece i).M) :
      eAll (Pi.single i y) = Pi.single i (ePiece i y) := by
    funext l; by_cases hl : l = i
    · subst hl; simp [eAll]
    · simp [eAll, Pi.single_eq_of_ne hl]
  have hentry (i j) (y : (oppPiece i).M) :
      ePiece j (dOpp (Pi.single i y) j) = cellTotalD R_L R_R (Pi.single i (ePiece i y)) j := by
    change ePiece j ((ePiece j).symm (cellTotalD R_L R_R (eAll (Pi.single i y)) j)) = _
    rw [(ePiece j).apply_symm_apply, hsingle]
  obtain ⟨h₁, h₂, h₃⟩ := cellTotalD_triangular R_L R_R
  have hiso_tw : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory (oppAlgebra B_L)).obj twM)) := by
    refine isIso_derivedTensorFunctorCounit_twistedFinitePi N oppPiece dOpp hd_sq hd_mem hd_leib cellRank
      ?_ ?_ ?_ ?_
    · intro i j y hlt
      apply (ePiece j).injective
      rw [hentry, h₁ i j _ hlt, map_zero]
    · intro i j y heq hne
      apply (ePiece j).injective
      rw [hentry, h₂ i j _ heq hne, map_zero]
    · intro i y
      apply (ePiece i).injective
      rw [hentry, h₃]
      rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
      · exact (E.differential (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0) y).symm
      · exact (E.differential (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g - 1)) y).symm
    · intro i
      rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
      · exact isIso_derivedTensorFunctorCounit_shiftedCornerMod_opp (R_L.idem α) (R_R.idem β) 0 N
      · exact isIso_derivedTensorFunctorCounit_shiftedCornerMod_opp (R_L.idem α) (R_R.idem β) (T.deg g - 1) N
  let eU : (cellOppModule R_L R_R).M ≃ₗ[k] CellCarrier T R_L R_R := E.underlying (cellLeftModule R_L R_R)
  let fwdLin : (cellOppModule R_L R_R).M →ₗ[k] twM.M := eAll.symm.toLinearMap.comp eU.toLinearMap
  let fwd : cellOppModule R_L R_R ⟶ twM :=
    { toFun := fwdLin
      map_smul := fun x a ↦ by
        apply eAll.injective
        show eAll (eAll.symm (eU (MulOpposite.op a • x))) = eAll (MulOpposite.op a • eAll.symm (eU x))
        rw [eAll.apply_symm_apply]
        induction a using DirectSum.Decomposition.inductionOn (oppAlgebra B_L).grading with
        | zero => simp
        | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous r a =>
          induction x using DirectSum.Decomposition.inductionOn (cellOppModule R_L R_R).grading with
          | zero => simp
          | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
          | @homogeneous n x =>
            have hact0 : eU (MulOpposite.op a.1 • x.1) =
                ((r * n).negOnePow : ℤ) •
                  cellLeftSMul ((DifferentialGradedAlgebra.opposite k B_L).equiv a.1) (eU x.1) :=
              E.action (cellLeftModule R_L R_R) r n a.1 x.1 a.2 x.2
            rw [hact0]
            funext i
            have hxi : eAll.symm (eU x.1) i ∈ (oppPiece i).grading n := by
              rw [hmem_ePiece]
              change ePiece i ((ePiece i).symm (eU x.1 i)) ∈ _
              rw [(ePiece i).apply_symm_apply]
              exact (E.grading (cellLeftModule R_L R_R) n x.1).mp x.2 i
            have hcancel : ePiece i (eAll.symm (eU x.1) i) = eU x.1 i := (ePiece i).apply_symm_apply _
            rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
            · have hact : ePiece (Sum.inl ⟨v, α, β⟩)
                  (MulOpposite.op a.1 • eAll.symm (eU x.1) (Sum.inl ⟨v, α, β⟩)) =
                ((r * n).negOnePow : ℤ) •
                  (cornerLeftModule (R_L.idem α) (R_R.idem β)).smul
                    ((DifferentialGradedAlgebra.opposite k B_L).equiv a.1)
                    (ePiece (Sum.inl ⟨v, α, β⟩) (eAll.symm (eU x.1) (Sum.inl ⟨v, α, β⟩))) :=
                E.action (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0) r n a.1
                  (eAll.symm (eU x.1) (Sum.inl ⟨v, α, β⟩)) a.2 hxi
              have hval : (eAll (MulOpposite.op a.1 • eAll.symm (eU x.1))) (Sum.inl ⟨v, α, β⟩) =
                  ePiece (Sum.inl ⟨v, α, β⟩) (MulOpposite.op a.1 • eAll.symm (eU x.1) (Sum.inl ⟨v, α, β⟩)) := rfl
              rw [hval, hact, hcancel]; rfl
            · have hact : ePiece (Sum.inr ⟨g, α, β⟩)
                  (MulOpposite.op a.1 • eAll.symm (eU x.1) (Sum.inr ⟨g, α, β⟩)) =
                ((r * n).negOnePow : ℤ) •
                  (cornerLeftModule (R_L.idem α) (R_R.idem β)).smul
                    ((DifferentialGradedAlgebra.opposite k B_L).equiv a.1)
                    (ePiece (Sum.inr ⟨g, α, β⟩) (eAll.symm (eU x.1) (Sum.inr ⟨g, α, β⟩))) :=
                E.action (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g - 1)) r n a.1
                  (eAll.symm (eU x.1) (Sum.inr ⟨g, α, β⟩)) a.2 hxi
              have hval : (eAll (MulOpposite.op a.1 • eAll.symm (eU x.1))) (Sum.inr ⟨g, α, β⟩) =
                  ePiece (Sum.inr ⟨g, α, β⟩) (MulOpposite.op a.1 • eAll.symm (eU x.1) (Sum.inr ⟨g, α, β⟩)) := rfl
              rw [hval, hact, hcancel]; rfl
      map_grading := fun n x hx i ↦ by
        rw [hmem_ePiece]
        change ePiece i ((ePiece i).symm (eU x i)) ∈ _
        rw [(ePiece i).apply_symm_apply]
        exact (E.grading (cellLeftModule R_L R_R) n x).mp hx i
      map_d := LinearMap.ext fun x ↦ by
        apply eAll.injective
        show eAll (eAll.symm (eU ((cellOppModule R_L R_R).d x))) = eAll (dOpp (eAll.symm (eU x)))
        rw [eAll.apply_symm_apply, show eU ((cellOppModule R_L R_R).d x) = cellTotalD R_L R_R (eU x) from
          E.differential (cellLeftModule R_L R_R) x]
        show cellTotalD R_L R_R (eU x) = eAll (eAll.symm (cellTotalD R_L R_R (eAll (eAll.symm (eU x)))))
        rw [eAll.apply_symm_apply, eAll.apply_symm_apply] }
  let eIso : cellOppModule R_L R_R ≅ twM :=
    dgModuleIsoOfBijective fwd (fun f ↦ eU.symm (eAll f))
      (fun x ↦ by
        show eU.symm (eAll (eAll.symm (eU x))) = x
        rw [eAll.apply_symm_apply, eU.symm_apply_apply])
      (fun f ↦ by
        let f' : (i : CellIdx T R_L R_R) → (oppPiece i).M := f
        show eAll.symm (eU (eU.symm (eAll f'))) = f'
        rw [eU.apply_symm_apply, eAll.symm_apply_apply])
  exact isIso_derivedTensorFunctorCounit_app_of_retract N eIso.hom eIso.inv eIso.hom_inv_id hiso_tw

/-- The right `degreeZero k A₀ᵐᵒᵖ`-module structure on `CellCarrier T R_L R_R` when
`B_L = degreeZero k A₀`, with `MulOpposite.op c • y = cellLeftSMul c.unop y`.
Its underlying cochain complex is definitionally equal to `(cellRightModule T R_L R_R).toCochainComplex`. -/
def cellOppRedModule {T : FreeGradedQuiverDGA k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    {B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T (DifferentialGradedAlgebra.degreeZero k A₀)) (R_R : MatrixRep T B_R) :
    DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero k A₀ᵐᵒᵖ) :=
  let unopA : ((DifferentialGradedAlgebra.degreeZero k A₀ᵐᵒᵖ).A)ᵐᵒᵖ →
      (DifferentialGradedAlgebra.degreeZero k A₀).A := fun c ↦ c.unop.unop
  let lMod := cellCarrierLeftModule T R_L R_R
  let rMod : Module ((DifferentialGradedAlgebra.degreeZero k A₀ᵐᵒᵖ).A)ᵐᵒᵖ (CellCarrier T R_L R_R) :=
    { smul := fun c z ↦ lMod.smul (unopA c) z
      one_smul := fun z ↦ lMod.one_smul z
      mul_smul := fun c₁ c₂ z ↦ lMod.mul_smul (unopA c₁) (unopA c₂) z
      smul_zero := fun c ↦ lMod.smul_zero (unopA c)
      smul_add := fun c z₁ z₂ ↦ lMod.smul_add (unopA c) z₁ z₂
      add_smul := fun c₁ c₂ z ↦ lMod.add_smul (unopA c₁) (unopA c₂) z
      zero_smul := fun z ↦ lMod.zero_smul z }
  { M := CellCarrier T R_L R_R
    addCommGroup := inferInstance
    module := inferInstance
    rmodule := rMod
    isScalarTower := @IsScalarTower.mk k ((DifferentialGradedAlgebra.degreeZero k A₀ᵐᵒᵖ).A)ᵐᵒᵖ
      (CellCarrier T R_L R_R) _ rMod.toSMul _
      fun r c z ↦ cellLeftSMul_smul_left r (unopA c) z
    grading := (cellRightModule T R_L R_R).grading
    decomposition := (cellRightModule T R_L R_R).decomposition
    smul_mem := fun p q z c hz hc ↦ by
      by_cases hq : q = 0
      · subst hq
        have hc0 : c.unop ∈ (DifferentialGradedAlgebra.degreeZero k A₀).grading 0 := by
          simp [degreeZero, degreeZeroGrading]
        have h : cellLeftSMul (c.unop : A₀) z ∈ (cellRightModule T R_L R_R).grading (0 + p) :=
          (cellLeftModule R_L R_R).smul_mem 0 p c.unop z hc0 hz
        rw [zero_add] at h
        rw [add_zero]
        exact h
      · have hc0 : c = 0 := by simpa [degreeZero, degreeZeroGrading, hq] using hc
        rw [hc0, MulOpposite.op_zero, zero_smul]
        exact Submodule.zero_mem _
    d := cellTotalD R_L R_R
    d_mem := cellTotalD_mem R_L R_R
    d_comp_d := cellTotalD_sq R_L R_R
    leibniz := fun p q z c hz hc ↦ by
      let c₀ : (DifferentialGradedAlgebra.degreeZero k A₀).A := c.unop
      let zL : (cellLeftModule R_L R_R).M := z
      have hc0 : c₀ ∈ (DifferentialGradedAlgebra.degreeZero k A₀).grading 0 := by
        simp [c₀, degreeZero, degreeZeroGrading]
      have hd0 : (DifferentialGradedAlgebra.degreeZero k A₀ᵐᵒᵖ).d c = 0 := rfl
      rw [hd0, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
      have hl := (cellLeftModule R_L R_R).leibniz 0 p c₀ zL hc0 hz
      have hda0 : (DifferentialGradedAlgebra.degreeZero k A₀).d c₀ = 0 := rfl
      let _ : Module (DifferentialGradedAlgebra.degreeZero k A₀).A (cellLeftModule R_L R_R).M :=
        (cellLeftModule R_L R_R).amodule
      have hzero : (0 : (DifferentialGradedAlgebra.degreeZero k A₀).A) • zL = 0 := zero_smul _ zL
      rw [hda0, hzero, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at hl
      exact hl }

/-- Differential on `regular φ` is `0` when the target is a degree-0 DGA. -/
private lemma regular_degreeZero_d_eq_zero {A : DifferentialGradedAlgebra.{u, u} k}
    {C : Type u} [Ring C] [Algebra k C] (φ : A.Hom (DifferentialGradedAlgebra.degreeZero k C))
    (c : (regular φ).rightModule.M) : (regular φ).rightModule.d c = 0 := rfl

/-- **Left/opposite base-change isomorphism for `CellBimodule`:**
for `π : T.toDGA.Hom (degreeZero k A₀)` and `R_L : MatrixRep T T.toDGA`,
`cellOppModule R_L R_R ⊗_{T^{opp}} A₀^{opp} ≅ cellOppRedModule (R_L.map π) R_R`. -/
def cellOppBaseChangeIso {T : FreeGradedQuiverDGA k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (R_L : MatrixRep T T.toDGA)
    (R_R : MatrixRep T (DifferentialGradedAlgebra.degreeZero k A₀))
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) :
    (tensorCompFunctor (regular (oppH0QuotHom (isConnective_freeQuiver T) π))).obj
      (cellOppModule R_L R_R) ≅
      cellOppRedModule (R_L.map π) R_R := by
  let π_op := oppH0QuotHom (isConnective_freeQuiver T) π
  let E := DifferentialGraded.leftRightEquivalence k T.toDGA
  let L := cellLeftModule R_L R_R
  let eU : (cellOppModule R_L R_R).M ≃ₗ[k] CellCarrier T R_L R_R := E.underlying L
  let M := cellOppModule R_L R_R
  let W := cellOppRedModule (R_L.map π) R_R
  let N := regular π_op
  let toAop : N.rightModule.M → A₀ᵐᵒᵖ := fun x ↦ x
  let fLin : M.M →ₗ[k] N.rightModule.M →ₗ[k] W.M :=
    LinearMap.mk₂ k (fun z c ↦ cellLeftSMul (toAop c).unop (cellLeftPush R_L R_R π (eU z)))
      (fun z₁ z₂ c ↦ by
        show cellLeftSMul (toAop c).unop (cellLeftPush R_L R_R π (eU (z₁ + z₂))) =
          cellLeftSMul (toAop c).unop (cellLeftPush R_L R_R π (eU z₁)) +
          cellLeftSMul (toAop c).unop (cellLeftPush R_L R_R π (eU z₂))
        rw [map_add, map_add, cellLeftSMul_add])
      (fun r z c ↦ by
        show cellLeftSMul (toAop c).unop (cellLeftPush R_L R_R π (eU (r • z))) =
          r • cellLeftSMul (toAop c).unop (cellLeftPush R_L R_R π (eU z))
        rw [map_smul, map_smul, cellLeftSMul_smul_right])
      (fun z c₁ c₂ ↦ by
        show cellLeftSMul (toAop (c₁ + c₂)).unop (cellLeftPush R_L R_R π (eU z)) =
          cellLeftSMul (toAop c₁).unop (cellLeftPush R_L R_R π (eU z)) +
          cellLeftSMul (toAop c₂).unop (cellLeftPush R_L R_R π (eU z))
        rw [show toAop (c₁ + c₂) = toAop c₁ + toAop c₂ from rfl, MulOpposite.unop_add, cellLeftSMul_add_left])
      (fun r z c ↦ by
        show cellLeftSMul (toAop (r • c)).unop (cellLeftPush R_L R_R π (eU z)) =
          r • cellLeftSMul (toAop c).unop (cellLeftPush R_L R_R π (eU z))
        rw [show toAop (r • c) = r • toAop c from rfl, MulOpposite.unop_smul, cellLeftSMul_smul_left])
  let blm : BalancedBilinearMap M N W :=
    { toLinearMap := fLin
      map_grading := fun p q z c ↦ by
        by_cases hq : q = 0
        · subst hq
          have hc0 : (toAop c.1).unop ∈ (DifferentialGradedAlgebra.degreeZero k A₀).grading 0 := by
            simp [degreeZero, degreeZeroGrading]
          have h := (cellLeftModule (R_L.map π) R_R).smul_mem 0 p (toAop c.1).unop
            (cellLeftPush R_L R_R π (eU z.1)) hc0
            (cellLeftPush_mem_grading R_L R_R π p (eU z.1) ((E.grading L p z.1).mp z.2))
          rw [zero_add] at h
          rw [add_zero]
          exact h
        · have hc0 : toAop c.1 = 0 := by
            have h1 : toAop c.1 ∈ (DifferentialGradedAlgebra.degreeZero k A₀ᵐᵒᵖ).grading q := c.2
            simpa [degreeZero, degreeZeroGrading, hq] using h1
          show cellLeftSMul (toAop c.1).unop (cellLeftPush R_L R_R π (eU z.1)) ∈ W.grading (p + q)
          rw [hc0, MulOpposite.unop_zero, cellLeftSMul_zero_left]
          exact Submodule.zero_mem _
      map_d := fun p z c ↦ by
        let c₁ : A₀ᵐᵒᵖ := toAop c
        rw [regular_degreeZero_d_eq_zero π_op c, map_zero, smul_zero, add_zero]
        have hdiff : eU (M.d z.1) = cellTotalD R_L R_R (eU z.1) := E.differential L z.1
        have hc0 : c₁.unop ∈ (DifferentialGradedAlgebra.degreeZero k A₀).grading 0 := by
          simp [degreeZero, degreeZeroGrading]
        have hw : cellLeftPush R_L R_R π (eU z.1) ∈ (cellLeftModule (R_L.map π) R_R).grading p :=
          cellLeftPush_mem_grading R_L R_R π p (eU z.1) ((E.grading L p z.1).mp z.2)
        show cellTotalD (R_L.map π) R_R (cellLeftSMul c₁.unop (cellLeftPush R_L R_R π (eU z.1))) =
          cellLeftSMul c₁.unop (cellLeftPush R_L R_R π (eU (M.d z.1)))
        rw [hdiff, cellLeftPush_cellTotalD]
        change cellDiagD (R_L.map π) R_R (cellLeftSMul c₁.unop _) +
            cellTwist (R_L.map π) R_R (cellLeftSMul c₁.unop _) +
            cellPhi (R_L.map π) R_R (cellLeftSMul c₁.unop _) =
          cellLeftSMul c₁.unop (cellDiagD (R_L.map π) R_R _ + cellTwist (R_L.map π) R_R _ +
            cellPhi (R_L.map π) R_R _)
        rw [cellDiagD_leftLeibniz (R_L.map π) R_R hc0 _ hw, cellTwist_leftSMul (R_L.map π) R_R hc0,
          cellPhi_leftSMul (R_L.map π) R_R hc0]
        have hd0 : (DifferentialGradedAlgebra.degreeZero k A₀).d c₁.unop = 0 := rfl
        simp only [hd0, cellLeftSMul_zero_left, zero_add, Int.negOnePow_zero, Units.val_one,
          one_smul, cellLeftSMul_add]
      balance := fun p q n z c a ↦ by
        let c₁ : A₀ᵐᵒᵖ := toAop c.1
        let cact : A₀ᵐᵒᵖ :=
          toAop ((((regularBimoduleStructure π_op).val.action n a).v q (q + n) (by omega) c).1)
        have hact : cact = π_op.toAlgebraHom a.1 * c₁ :=
          regularBimoduleStructure_action π_op n q a c
        show cellLeftSMul c₁.unop (cellLeftPush R_L R_R π (eU (MulOpposite.op a.1 • z.1))) =
          cellLeftSMul cact.unop (cellLeftPush R_L R_R π (eU z.1))
        have heact : eU (MulOpposite.op a.1 • z.1) =
            ((n * p).negOnePow : ℤ) •
              cellLeftSMul ((DifferentialGradedAlgebra.opposite k T.toDGA).equiv a.1) (eU z.1) :=
          E.action L n p a.1 z.1 a.2 z.2
        rw [heact, hact, MulOpposite.unop_mul, map_zsmul, cellLeftSMul_zsmul_right,
          cellLeftPush_leftSMul, ← cellLeftSMul_mul]
        have haT : (DifferentialGradedAlgebra.opposite k T.toDGA).equiv a.1 ∈ T.toDGA.grading n :=
          ((DifferentialGradedAlgebra.opposite k T.toDGA).mem_grading_iff n a.1).mp a.2
        by_cases hn : n = 0
        · subst hn
          simp [π_op, oppH0QuotHom]
        · have hπ0 : π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T.toDGA).equiv a.1) = 0 := by
            have := π.map_grading n _ haT
            simpa [degreeZero, degreeZeroGrading, hn] using this
          have hπop0 : (π_op.toAlgebraHom a.1).unop = 0 := by
            show π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T.toDGA).equiv a.1) = 0
            exact hπ0
          rw [hπ0, hπop0, mul_zero, cellLeftSMul_zero_left, smul_zero]
      map_right := fun z c c' ↦ by
        let c₁ : A₀ᵐᵒᵖ := toAop c
        let c₂ : A₀ᵐᵒᵖ := c'
        show cellLeftSMul (c₁ * c₂).unop (cellLeftPush R_L R_R π (eU z)) =
          cellLeftSMul c₂.unop (cellLeftSMul c₁.unop (cellLeftPush R_L R_R π (eU z)))
        rw [MulOpposite.unop_mul, cellLeftSMul_mul] }
  let pure : M.M →ₗ[k] A₀ᵐᵒᵖ →ₗ[k] ((tensorCompFunctor N).obj M).M :=
    ((tensorDGFunctor N).pure M).toLinearMap
  let invC : CellCarrier T (R_L.map π) R_R →ₗ[k] ((tensorCompFunctor N).obj M).M :=
    cellLift (R_L.map π) R_R
      (fun v α β ↦ LinearMap.mk₂ k
        (fun a b ↦ pure (eU.symm (cell0 (R_L := R_L) (R_R := R_R) v α β (R_L.idem α).val b))
          (MulOpposite.op a))
        (fun a₁ a₂ b ↦ by rw [MulOpposite.op_add, map_add])
        (fun r a b ↦ by rw [MulOpposite.op_smul, map_smul])
        (fun a b₁ b₂ ↦ by rw [cell0_add_right, map_add, map_add, LinearMap.add_apply])
        (fun r a b ↦ by rw [cell0_smul_right, map_smul, map_smul, LinearMap.smul_apply]))
      (fun g α β ↦ LinearMap.mk₂ k
        (fun a b ↦ pure (eU.symm (cell1 (R_L := R_L) (R_R := R_R) g α β (R_L.idem α).val b))
          (MulOpposite.op a))
        (fun a₁ a₂ b ↦ by rw [MulOpposite.op_add, map_add])
        (fun r a b ↦ by rw [MulOpposite.op_smul, map_smul])
        (fun a b₁ b₂ ↦ by rw [cell1_add_right, map_add, map_add, LinearMap.add_apply])
        (fun r a b ↦ by rw [cell1_smul_right, map_smul, map_smul, LinearMap.smul_apply]))
  let invLin : W.M →ₗ[k] ((tensorCompFunctor N).obj M).M := invC
  have hinv_cell0 : ∀ (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : A₀) (b : A₀),
      invC (cell0 (R_L := R_L.map π) (R_R := R_R) v α β a b) =
        pure (eU.symm (cell0 v α β (R_L.idem α).val b))
          (MulOpposite.op (a * π.toAlgebraHom (R_L.idem α).val)) := fun v α β a b ↦ by
    unfold invC
    rw [cellLift_cell0, LinearMap.mk₂_apply, cell0_idem_right]
    rfl
  have hinv_cell1 : ∀ (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : A₀) (b : A₀),
      invC (cell1 (R_L := R_L.map π) (R_R := R_R) g α β a b) =
        pure (eU.symm (cell1 g α β (R_L.idem α).val b))
          (MulOpposite.op (a * π.toAlgebraHom (R_L.idem α).val)) := fun g α β a b ↦ by
    unfold invC
    rw [cellLift_cell1, LinearMap.mk₂_apply, cell1_idem_right]
    rfl
  -- The Koszul sign disappears in degree-zero base change. In all other
  -- degrees the coefficient has zero image, so both sides vanish.
  have hpure_left (a : T.toDGA.A) (w : CellCarrier T R_L R_R) (c : A₀ᵐᵒᵖ) :
      pure (eU.symm (cellLeftSMul a w)) c = pure (eU.symm w) (MulOpposite.op (π.toAlgebraHom a) * c) := by
    obtain ⟨x, rfl⟩ := eU.surjective w
    rw [eU.symm_apply_apply]
    induction a using DirectSum.Decomposition.inductionOn T.toDGA.grading with
    | zero => simp
    | add a b ha hb =>
      rw [cellLeftSMul_add_left, map_add, map_add, LinearMap.add_apply, ha, hb, map_add,
        MulOpposite.op_add, add_mul, map_add]
    | @homogeneous r a =>
      let a' := (DifferentialGradedAlgebra.opposite k T.toDGA).equiv.symm a.1
      have ha' : a' ∈ (oppAlgebra T.toDGA).grading r :=
        ((DifferentialGradedAlgebra.opposite k T.toDGA).mem_grading_iff r a').mpr (by simp [a'])
      have hπ : π_op.toAlgebraHom a' = MulOpposite.op (π.toAlgebraHom a.1) :=
        congrArg (fun t ↦ MulOpposite.op (π.toAlgebraHom t))
          ((DifferentialGradedAlgebra.opposite k T.toDGA).equiv.apply_symm_apply a.1)
      induction x using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, cellLeftSMul_add, map_add, map_add, LinearMap.add_apply, hx, hy,
          map_add, LinearMap.add_apply]
      | @homogeneous s x =>
        have hact : MulOpposite.op a' • x.1 =
            ((r * s).negOnePow : ℤ) • eU.symm (cellLeftSMul a.1 (eU x.1)) := by
          apply eU.injective
          rw [map_zsmul, eU.apply_symm_apply]
          simpa only [a', LinearEquiv.apply_symm_apply] using! E.action L r s a' x.1 ha' x.2
        have h : pure (MulOpposite.op a' • x.1) c = pure x.1 (π_op.toAlgebraHom a' * c) :=
          pure_regular_balance π_op M _ _ _
        rw [hact, map_zsmul, LinearMap.smul_apply, hπ] at h
        by_cases hr : r = 0
        · simpa only [hr, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] using h
        · have hzero : π.toAlgebraHom a.1 = 0 := by
            simpa [degreeZero, degreeZeroGrading, hr] using π.map_grading r a.1 a.2
          rw [hzero, MulOpposite.op_zero, zero_mul, map_zero] at h ⊢
          have h' := congrArg (fun t ↦ ((r * s).negOnePow : ℤ) • t) h
          simpa only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, smul_zero] using h'
  refine dgModuleIsoFromBalanced N M W blm invLin ?_ ?_
  · intro z c
    let c' : A₀ᵐᵒᵖ := toAop c
    show invC (cellLeftSMul c'.unop (cellLeftPush R_L R_R π (eU z))) = pure z c'
    have hstep : ∀ w : CellCarrier T R_L R_R,
        invC (cellLeftSMul c'.unop (cellLeftPush R_L R_R π w)) = pure (eU.symm w) c' := fun w ↦ by
      induction w using cellCarrier_induction with
      | h0 => simp
      | hadd w₁ w₂ h₁ h₂ =>
        rw [map_add, cellLeftSMul_add, map_add, h₁, h₂, map_add, map_add, LinearMap.add_apply]
      | hc0 v α β a b =>
        rw [cellLeftPush_cell0, cellLeftSMul_cell0, hinv_cell0, mul_assoc, ← map_mul,
          MulOpposite.op_mul, MulOpposite.op_unop, ← hpure_left, cellLeftSMul_cell0,
          mul_assoc, (R_L.idem α).idem, cell0_idem_left]
      | hc1 g α β a b =>
        rw [cellLeftPush_cell1, cellLeftSMul_cell1, hinv_cell1, mul_assoc, ← map_mul,
          MulOpposite.op_mul, MulOpposite.op_unop, ← hpure_left, cellLeftSMul_cell1,
          mul_assoc, (R_L.idem α).idem, cell1_idem_left]
    have hs := hstep (eU z)
    rwa [eU.symm_apply_apply] at hs
  · intro y
    let y' : CellCarrier T (R_L.map π) R_R := y
    let homLin : ((tensorCompFunctor N).obj M).M →ₗ[k] CellCarrier T (R_L.map π) R_R :=
      ((tensorDGFunctor N).universal M W blm).choose.toFun
    have hhom_pure : ∀ (x : M.M) (c : A₀ᵐᵒᵖ),
        homLin (pure x c) = cellLeftSMul c.unop (cellLeftPush R_L R_R π (eU x)) := fun x c ↦
      ((tensorDGFunctor N).universal M W blm).choose_spec.1 x c
    show homLin (invC y') = y'
    induction y' using cellCarrier_induction with
    | h0 => rw [map_zero, map_zero]
    | hadd y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | hc0 v α β a b =>
      rw [hinv_cell0, hhom_pure, MulOpposite.unop_op, eU.apply_symm_apply, cellLeftPush_cell0,
        cellLeftSMul_cell0, mul_assoc, ← map_mul, (R_L.idem α).idem]
      exact cell0_idem_left (R_L := R_L.map π) (R_R := R_R) v α β a b
    | hc1 g α β a b =>
      rw [hinv_cell1, hhom_pure, MulOpposite.unop_op, eU.apply_symm_apply, cellLeftPush_cell1,
        cellLeftSMul_cell1, mul_assoc, ← map_mul, (R_L.idem α).idem]
      exact cell1_idem_left (R_L := R_L.map π) (R_R := R_R) g α β a b

lemma cellOppBaseChangeIso_hom_pure {T : FreeGradedQuiverDGA k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (R_L : MatrixRep T T.toDGA)
    (R_R : MatrixRep T (DifferentialGradedAlgebra.degreeZero k A₀))
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀))
    (z : (cellOppModule R_L R_R).M) (c : A₀ᵐᵒᵖ) :
    (cellOppBaseChangeIso R_L R_R π).hom.toFun
      (((tensorDGFunctor (regular (oppH0QuotHom (isConnective_freeQuiver T) π))).pure
        (cellOppModule R_L R_R)).toLinearMap z c) =
      cellLeftSMul c.unop (cellLeftPush R_L R_R π
        ((DifferentialGraded.leftRightEquivalence k T.toDGA).underlying (cellLeftModule R_L R_R) z)) := by
  unfold cellOppBaseChangeIso
  exact dgModuleIsoFromBalanced_hom_pure (regular (oppH0QuotHom (isConnective_freeQuiver T) π))
    (cellOppModule R_L R_R) (cellOppRedModule (R_L.map π) R_R) _ _ _ _ z c

end GorensteinSymmetry.Part23
