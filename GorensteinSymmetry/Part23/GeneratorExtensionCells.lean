module

public import GorensteinSymmetry.Part23.GeneratorExtension
public import GorensteinSymmetry.Part23.DiagonalResolution

/-! # Cells of an extension by negative generators

A representation of the extended algebra restricts to the old algebra. The
cells of the old generators include into the cells of the extension, and the
inclusion commutes with the derivative and the cell differential. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra

universe u

variable {k : Type u} [Field k]

namespace GenExt

variable {T : FreeGradedQuiverDGA k} (E : GenExt k T)

/-- Read a path of the old quiver in the extended quiver. -/
def liftPath : ∀ {u v : T.V}, GPath T.toFreeGradedQuiver u v → GPath E.quiver u v
  | _, _, .nil v => GPath.nil (Q := E.quiver) v
  | _, _, .cons g p => GPath.cons (Q := E.quiver) (Sum.inl g) (liftPath p)

@[simp] lemma liftPath_deg {u v : T.V} (p : GPath T.toFreeGradedQuiver u v) :
    (E.liftPath p).deg = p.deg := by
  induction p with
  | nil v => rfl
  | cons g p ih =>
    change E.quiver.deg (Sum.inl g) + (E.liftPath p).deg = T.deg g + p.deg
    rw [ih]
    rfl

lemma incl_ofPath {u v : T.V} (p : GPath T.toFreeGradedQuiver u v) :
    E.incl (PathAlg.ofPath p) = PathAlg.ofPath (E.liftPath p) := by
  induction p with
  | nil v => exact E.incl_e v
  | cons g p ih =>
    rw [← PathAlg.gen_mul_ofPath (Q := T.toFreeGradedQuiver), map_mul, ih, E.incl_gen]
    exact PathAlg.gen_mul_ofPath (Q := E.quiver) (Sum.inl g) (E.liftPath p)

section Eval

variable {B : Type u} [Ring B] [Algebra k B]
variable (Idx : T.V → Type) [∀ v, Fintype (Idx v)] [∀ v, DecidableEq (Idx v)]
variable (idem : ∀ {v : T.V}, Idx v → B)
variable (matGen : ∀ g : E.quiver.G, Idx (E.quiver.src g) → Idx (E.quiver.tgt g) → B)

lemma evalMatrixPath_liftPath {u v : T.V} (p : GPath T.toFreeGradedQuiver u v) (α : Idx u) (β : Idx v) :
    evalMatrixPath (Q := E.quiver) Idx idem matGen (E.liftPath p) α β =
      evalMatrixPath (Q := T.toFreeGradedQuiver) Idx idem (fun g ↦ matGen (Sum.inl g)) p α β := by
  induction p with
  | nil v => rfl
  | cons g p ih =>
    change ∑ γ, matGen (Sum.inl g) α γ * evalMatrixPath (Q := E.quiver) Idx idem matGen (E.liftPath p) γ β =
      ∑ γ, matGen (Sum.inl g) α γ *
        evalMatrixPath (Q := T.toFreeGradedQuiver) Idx idem (fun g ↦ matGen (Sum.inl g)) p γ β
    exact Finset.sum_congr rfl fun γ _ ↦ congrArg (matGen (Sum.inl g) α γ * ·) (ih γ β)

lemma evalMatrixAlg_incl (u v : T.V) (α : Idx u) (β : Idx v) (x : PathAlg k T.toFreeGradedQuiver) :
    evalMatrixAlg (k := k) (Q := E.quiver) Idx idem matGen u v α β (E.incl x) =
      evalMatrixAlg (k := k) (Q := T.toFreeGradedQuiver) Idx idem (fun g ↦ matGen (Sum.inl g)) u v α β x := by
  have hlin : (evalMatrixAlg (k := k) (Q := E.quiver) Idx idem matGen u v α β).comp E.incl.toLinearMap =
      evalMatrixAlg (k := k) (Q := T.toFreeGradedQuiver) Idx idem (fun g ↦ matGen (Sum.inl g)) u v α β := by
    refine PathAlg.linearMap_ext_word fun w ↦ ?_
    rcases w with ⟨u', v', p⟩
    change evalMatrixAlg (k := k) (Q := E.quiver) Idx idem matGen u v α β (E.incl (PathAlg.ofPath p)) =
      evalMatrixAlg (k := k) (Q := T.toFreeGradedQuiver) Idx idem (fun g ↦ matGen (Sum.inl g)) u v α β
        (PathAlg.ofPath p)
    rw [E.incl_ofPath]
    simp only [evalMatrixAlg, PathAlg.ofPath, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu hv
      exact E.evalMatrixPath_liftPath Idx idem matGen p α β
    · rfl
    · rfl
  exact LinearMap.congr_fun hlin x

end Eval

variable {B : DifferentialGradedAlgebra.{u, u} k}

/-- Restrict a representation of the extension to the old algebra. -/
@[reducible] def restrictRep (R : MatrixRep E.toDGA B) : MatrixRep T B where
  Idx := R.Idx
  fintypeIdx := R.fintypeIdx
  decEqIdx := R.decEqIdx
  idem := R.idem
  matGen g := R.matGen (Sum.inl g)
  matGen_idem_left g := R.matGen_idem_left (Sum.inl g)
  matGen_idem_right g := R.matGen_idem_right (Sum.inl g)
  matGen_mem g := R.matGen_mem (Sum.inl g)
  matGen_d g α β := by
    rw [R.matGen_d (Sum.inl g) α β]
    exact E.evalMatrixAlg_incl R.Idx (fun x ↦ (R.idem x).val) R.matGen (T.src g) (T.tgt g) α β (T.dGen g)

lemma restrictRep_evalPath (R : MatrixRep E.toDGA B) {u v : T.V} (p : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) :
    (E.restrictRep R).evalPath p α β = R.evalPath (E.liftPath p) α β :=
  (E.evalMatrixPath_liftPath R.Idx (fun x ↦ (R.idem x).val) R.matGen p α β).symm

lemma restrictRep_evalEntry (R : MatrixRep E.toDGA B) (u v : T.V) (α : R.Idx u) (β : R.Idx v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    (E.restrictRep R).evalEntry u v α β x = R.evalEntry u v α β (E.incl x) :=
  (E.evalMatrixAlg_incl R.Idx (fun x ↦ (R.idem x).val) R.matGen u v α β x).symm

section Cells

variable {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
variable (R_L : MatrixRep E.toDGA B_L) (R_R : MatrixRep E.toDGA B_R)

/-- Componentwise inclusion of the old cells. -/
def cellInclFun (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R)) :
    CellCarrier E.toDGA R_L R_R := fun i ↦
  match i with
  | Sum.inl ⟨v, α, β⟩ => z (Sum.inl ⟨v, α, β⟩)
  | Sum.inr ⟨Sum.inl g, α, β⟩ => z (Sum.inr ⟨g, α, β⟩)
  | Sum.inr ⟨Sum.inr _, _, _⟩ => 0

/-- The inclusion of the cells of the old generators. -/
def cellIncl : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R) →ₗ[k] CellCarrier E.toDGA R_L R_R where
  toFun := E.cellInclFun R_L R_R
  map_add' z₁ z₂ := by
    funext i
    rcases i with ⟨v, α, β⟩ | ⟨g | x, α, β⟩
    · rfl
    · rfl
    · exact (add_zero 0).symm
  map_smul' c z := by
    funext i
    rcases i with ⟨v, α, β⟩ | ⟨g | x, α, β⟩
    · rfl
    · rfl
    · exact (smul_zero c).symm

@[simp] lemma cellIncl_apply_inl (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R))
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) :
    E.cellIncl R_L R_R z (Sum.inl ⟨v, α, β⟩) = z (Sum.inl ⟨v, α, β⟩) := rfl

@[simp] lemma cellIncl_apply_inr_inl (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R))
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) :
    E.cellIncl R_L R_R z (Sum.inr ⟨Sum.inl g, α, β⟩) = z (Sum.inr ⟨g, α, β⟩) := rfl

@[simp] lemma cellIncl_apply_inr_inr (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R))
    (x : E.X) (α : R_L.Idx (E.src x)) (β : R_R.Idx (E.tgt x)) :
    E.cellIncl R_L R_R z (Sum.inr ⟨Sum.inr x, α, β⟩) = 0 := rfl

lemma cellIncl_cell0 (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    E.cellIncl R_L R_R (cell0 (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) v α β a b) =
      cell0 (T := E.toDGA) (R_L := R_L) (R_R := R_R) v α β a b := by
  funext i
  rcases i with ⟨v', α', β'⟩ | ⟨g | x, α', β'⟩
  · rw [cellIncl_apply_inl]
    by_cases h : (Sum.inl ⟨v', α', β'⟩ : CellIdx E.toDGA R_L R_R) = Sum.inl ⟨v, α, β⟩
    · cases h
      rw [cell0_apply_eq, cell0_apply_eq]
    · rw [cell0_apply_ne (T := E.toDGA) (R_L := R_L) (R_R := R_R) v α β a b h]
      have h' : (Sum.inl ⟨v', α', β'⟩ : CellIdx T (E.restrictRep R_L) (E.restrictRep R_R)) ≠
          Sum.inl ⟨v, α, β⟩ := fun e ↦ h (by cases e; rfl)
      exact cell0_apply_ne (T := T) (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) v α β a b h'
  · rw [cell0_apply_inr (T := E.toDGA) (R_L := R_L) (R_R := R_R) v α β a b]
    exact cell0_apply_inr (T := T) (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) v α β a b
      ⟨g, α', β'⟩
  · exact (cell0_apply_inr (T := E.toDGA) (R_L := R_L) (R_R := R_R) v α β a b _).symm

lemma cellIncl_cell1 (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    E.cellIncl R_L R_R (cell1 (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) g α β a b) =
      cell1 (T := E.toDGA) (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a b := by
  funext i
  rcases i with ⟨v', α', β'⟩ | ⟨g' | x, α', β'⟩
  · have h1 := cell1_apply_inl (T := E.toDGA) (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a b ⟨v', α', β'⟩
    have h2 := cell1_apply_inl (T := T) (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) g α β a b
      ⟨v', α', β'⟩
    rw [h1]
    exact h2
  · by_cases h : (Sum.inr ⟨Sum.inl g', α', β'⟩ : CellIdx E.toDGA R_L R_R) = Sum.inr ⟨Sum.inl g, α, β⟩
    · cases h
      exact (cell1_apply_eq (T := T) (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) g α β a b).trans
        (cell1_apply_eq (T := E.toDGA) (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a b).symm
    · rw [cell1_apply_ne (T := E.toDGA) (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a b h]
      have h' : (Sum.inr ⟨g', α', β'⟩ : CellIdx T (E.restrictRep R_L) (E.restrictRep R_R)) ≠
          Sum.inr ⟨g, α, β⟩ := fun e ↦ h (by cases e; rfl)
      exact cell1_apply_ne (T := T) (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) g α β a b h'
  · have h : (Sum.inr ⟨Sum.inr x, α', β'⟩ : CellIdx E.toDGA R_L R_R) ≠ Sum.inr ⟨Sum.inl g, α, β⟩ := by
      intro e
      have e' := congrArg Sigma.fst (Sum.inr.inj e)
      cases e'
    rw [cell1_apply_ne (T := E.toDGA) (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a b h]
    rfl

lemma cellIncl_leftSMul (a : B_L.A) (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R)) :
    E.cellIncl R_L R_R (cellLeftSMul a z) = cellLeftSMul a (E.cellIncl R_L R_R z) := by
  induction z using cellCarrier_induction with
  | h0 =>
    rw [map_zero]
    have h1 : cellLeftSMul (R_L := E.restrictRep R_L) (R_R := E.restrictRep R_R) a 0 = 0 :=
      (cellCarrierLeftModule T _ _).smul_zero a
    have h2 : cellLeftSMul (R_L := R_L) (R_R := R_R) a 0 = 0 :=
      (cellCarrierLeftModule E.toDGA R_L R_R).smul_zero a
    rw [h1, h2, map_zero]
  | hadd z₁ z₂ h₁ h₂ => rw [cellLeftSMul_add, map_add, h₁, h₂, map_add, cellLeftSMul_add]
  | hc0 v α β a' b => rw [cellLeftSMul_cell0, cellIncl_cell0, cellIncl_cell0, cellLeftSMul_cell0]
  | hc1 g α β a' b =>
    rw [cellLeftSMul_cell1, cellIncl_cell1, cellIncl_cell1]
    exact (cellLeftSMul_cell1 (T := E.toDGA) (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a a' b).symm

lemma cellIncl_rightSMul (b : B_R.A) (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R)) :
    E.cellIncl R_L R_R (MulOpposite.op b • z) = MulOpposite.op b • E.cellIncl R_L R_R z := by
  induction z using cellCarrier_induction with
  | h0 => rw [smul_zero, map_zero, smul_zero]
  | hadd z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
  | hc0 v α β a b' => rw [cellRightSMul_cell0, cellIncl_cell0, cellIncl_cell0, cellRightSMul_cell0]
  | hc1 g α β a b' =>
    rw [cellRightSMul_cell1, cellIncl_cell1, cellIncl_cell1]
    exact (cellRightSMul_cell1 (T := E.toDGA) (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a b' b).symm

lemma cellDerivPath_liftPath {u v : T.V} (p : GPath T.toFreeGradedQuiver u v) (α : R_L.Idx u)
    (β : R_R.Idx v) :
    cellDerivPath R_L R_R (E.liftPath p) α β =
      E.cellIncl R_L R_R (cellDerivPath (E.restrictRep R_L) (E.restrictRep R_R) p α β) := by
  induction p with
  | nil v => exact (map_zero _).symm
  | cons g p ih =>
    change (∑ γ : R_R.Idx (T.tgt g), cell1 (Sum.inl g) α γ (R_L.idem α).val
          (R_R.evalPath (E.liftPath p) γ β)) +
        ((T.deg g).negOnePow : ℤ) • (∑ γ : R_L.Idx (T.tgt g),
          cellLeftSMul (R_L.matGen (Sum.inl g) α γ) (cellDerivPath R_L R_R (E.liftPath p) γ β)) =
      E.cellIncl R_L R_R ((∑ γ : R_R.Idx (T.tgt g), cell1 g α γ (R_L.idem α).val
          ((E.restrictRep R_R).evalPath p γ β)) +
        ((T.deg g).negOnePow : ℤ) • (∑ γ : R_L.Idx (T.tgt g),
          cellLeftSMul (R_L.matGen (Sum.inl g) α γ)
            (cellDerivPath (E.restrictRep R_L) (E.restrictRep R_R) p γ β)))
    rw [map_add, map_zsmul, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [E.cellIncl_cell1, E.restrictRep_evalPath]
    · congr 1
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [E.cellIncl_leftSMul, ih]

lemma cellDeriv_incl (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v) (x : PathAlg k T.toFreeGradedQuiver) :
    cellDeriv R_L R_R u v α β (E.incl x) =
      E.cellIncl R_L R_R (cellDeriv (E.restrictRep R_L) (E.restrictRep R_R) u v α β x) := by
  have hlin : (cellDeriv R_L R_R u v α β).comp E.incl.toLinearMap =
      (E.cellIncl R_L R_R).comp (cellDeriv (E.restrictRep R_L) (E.restrictRep R_R) u v α β) := by
    refine PathAlg.linearMap_ext_word fun w ↦ ?_
    rcases w with ⟨u', v', p⟩
    change cellDeriv R_L R_R u v α β (E.incl (PathAlg.ofPath p)) =
      E.cellIncl R_L R_R (cellDeriv (E.restrictRep R_L) (E.restrictRep R_R) u v α β (PathAlg.ofPath p))
    rw [E.incl_ofPath]
    simp only [cellDeriv, PathAlg.ofPath, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu hv
      exact E.cellDerivPath_liftPath R_L R_R p α β
    · exact (map_zero _).symm
    · exact (map_zero _).symm
  exact LinearMap.congr_fun hlin x

lemma cellTotalD_incl (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R)) :
    cellTotalD R_L R_R (E.cellIncl R_L R_R z) =
      E.cellIncl R_L R_R (cellTotalD (E.restrictRep R_L) (E.restrictRep R_R) z) := by
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | hc0 v α β a b =>
    induction a using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [cell0_add_left, map_add, h₁, h₂]
    | @homogeneous r a =>
      rw [E.cellIncl_cell0]
      simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0, add_zero,
        cellDiagD_cell0 R_L R_R v α β a.2 b,
        cellDiagD_cell0 (E.restrictRep R_L) (E.restrictRep R_R) v α β a.2 b, map_add, map_zsmul,
        E.cellIncl_cell0]
  | hc1 g α β a b =>
    induction a using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [cell1_add_left, map_add, h₁, h₂]
    | @homogeneous r a =>
      rw [E.cellIncl_cell1]
      simp only [cellTotalD, LinearMap.add_apply,
        cellDiagD_cell1 R_L R_R (Sum.inl g) α β a.2 b,
        cellTwist_cell1 R_L R_R (Sum.inl g) α β a.2 b,
        cellPhi_cell1 R_L R_R (Sum.inl g) α β a.2 b,
        cellDiagD_cell1 (E.restrictRep R_L) (E.restrictRep R_R) g α β a.2 b,
        cellTwist_cell1 (E.restrictRep R_L) (E.restrictRep R_R) g α β a.2 b,
        cellPhi_cell1 (E.restrictRep R_L) (E.restrictRep R_R) g α β a.2 b,
        map_add, map_zsmul, map_sub, map_sum, E.cellIncl_cell0, E.cellIncl_cell1,
        E.cellIncl_leftSMul, E.cellIncl_rightSMul]
      rw [← E.cellDeriv_incl]
      rfl

/-- Restriction to the cells of the old generators. -/
def cellRestr : CellCarrier E.toDGA R_L R_R →ₗ[k] CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R) where
  toFun z i := match i with
    | Sum.inl ⟨v, α, β⟩ => z (Sum.inl ⟨v, α, β⟩)
    | Sum.inr ⟨g, α, β⟩ => z (Sum.inr ⟨Sum.inl g, α, β⟩)
  map_add' z₁ z₂ := by
    funext i
    rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl
  map_smul' c z := by
    funext i
    rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma cellRestr_cellIncl (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R)) :
    E.cellRestr R_L R_R (E.cellIncl R_L R_R z) = z := by
  funext i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma cellIncl_cellRestr (z : CellCarrier E.toDGA R_L R_R)
    (hz : ∀ (x : E.X) (α : R_L.Idx (E.src x)) (β : R_R.Idx (E.tgt x)), z (Sum.inr ⟨Sum.inr x, α, β⟩) = 0) :
    E.cellIncl R_L R_R (E.cellRestr R_L R_R z) = z := by
  funext i
  rcases i with ⟨v, α, β⟩ | ⟨g | x, α, β⟩
  · rfl
  · rfl
  · exact (hz x α β).symm

lemma cellIncl_mem_grading (n : ℤ) (z : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R))
    (hz : z ∈ (cellRightModule T (E.restrictRep R_L) (E.restrictRep R_R)).grading n) :
    E.cellIncl R_L R_R z ∈ (cellRightModule E.toDGA R_L R_R).grading n := by
  intro i
  rcases i with ⟨v, α, β⟩ | ⟨g | x, α, β⟩
  · exact hz (Sum.inl ⟨v, α, β⟩)
  · exact hz (Sum.inr ⟨g, α, β⟩)
  · exact Submodule.zero_mem _

lemma cellRestr_mem_grading (n : ℤ) (z : CellCarrier E.toDGA R_L R_R)
    (hz : z ∈ (cellRightModule E.toDGA R_L R_R).grading n) :
    E.cellRestr R_L R_R z ∈ (cellRightModule T (E.restrictRep R_L) (E.restrictRep R_R)).grading n := by
  intro i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact hz (Sum.inl ⟨v, α, β⟩)
  · exact hz (Sum.inr ⟨Sum.inl g, α, β⟩)

end Cells

end GenExt

end GorensteinSymmetry.Part23
