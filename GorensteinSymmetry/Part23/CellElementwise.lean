module

public import GorensteinSymmetry.Part23.ElementwiseQuasiIso
public import GorensteinSymmetry.Part23.ReducedArrowHomology
public import GorensteinSymmetry.Part23.ReducedVertexHomology
public import GorensteinSymmetry.Part23.GeneratorExtensionCells
public import GorensteinSymmetry.Part23.RelationReducedComplex
public import Mathlib.Tactic.IrreducibleDef

/-! # Elementwise homology comparison of cell complexes

A degreewise elementwise form of a quasi-isomorphism between cell complexes.
It transports along equalities of representations and along an extension by
generators whose cells avoid the degrees involved. The relation presentation
satisfies it in degrees zero and minus one. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra

universe u

variable {k : Type u} [Field k]

section General

variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}

/-- Elementwise surjectivity and injectivity on homology in degree `n`. -/
def CellElementwise {R_L D_L : MatrixRep T B_L} {R_R D_R : MatrixRep T B_R}
    (f : CellCarrier T R_L R_R →ₗ[k] CellCarrier T D_L D_R) (n : ℤ) : Prop :=
  (∀ y : CellCarrier T D_L D_R, y ∈ (cellRightModule T D_L D_R).grading n → cellTotalD D_L D_R y = 0 →
    ∃ x : CellCarrier T R_L R_R, x ∈ (cellRightModule T R_L R_R).grading n ∧ cellTotalD R_L R_R x = 0 ∧
      ∃ w : CellCarrier T D_L D_R, w ∈ (cellRightModule T D_L D_R).grading (n - 1) ∧
        cellTotalD D_L D_R w = f x - y) ∧
  (∀ x : CellCarrier T R_L R_R, x ∈ (cellRightModule T R_L R_R).grading n → cellTotalD R_L R_R x = 0 →
    ∀ w : CellCarrier T D_L D_R, w ∈ (cellRightModule T D_L D_R).grading (n - 1) →
      cellTotalD D_L D_R w = f x →
      ∃ v : CellCarrier T R_L R_R, v ∈ (cellRightModule T R_L R_R).grading (n - 1) ∧ cellTotalD R_L R_R v = x)

theorem DGMatrixSubst.quasiIso_of_cellElementwise (S : DGMatrixSubst T)
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R)
    (h : ∀ n, CellElementwise (S.diagComparisonLin φ_L φ_R) n) :
    QuasiIso ((forgetToCochainComplex _).map (S.diagComparisonRight φ_L φ_R)) :=
  quasiIso_of_elementwise _ (fun n y hy hd ↦ (h n).1 y hy hd)
    (fun n x hx hd w hw hwd ↦ (h n).2 x hx hd w hw hwd)

/-! ### Casting along equal representations -/

/-- Identify cell carriers of equal representations. It is irreducible so that
the kernel never compares the two representations while checking a cast. -/
irreducible_def cellCast {R_L R_L' : MatrixRep T B_L} {R_R R_R' : MatrixRep T B_R}
    (hL : R_L = R_L') (hR : R_R = R_R') : CellCarrier T R_L R_R ≃ₗ[k] CellCarrier T R_L' R_R' := by
  subst hL; subst hR; exact LinearEquiv.refl k _

variable {R_L R_L' : MatrixRep T B_L} {R_R R_R' : MatrixRep T B_R}

lemma cellCast_mem_grading (hL : R_L = R_L') (hR : R_R = R_R') {n : ℤ} {z : CellCarrier T R_L R_R}
    (hz : z ∈ (cellRightModule T R_L R_R).grading n) :
    cellCast hL hR z ∈ (cellRightModule T R_L' R_R').grading n := by
  subst hL; subst hR; rw [cellCast_def]; exact hz

lemma cellCast_symm_mem_grading (hL : R_L = R_L') (hR : R_R = R_R') {n : ℤ} {z : CellCarrier T R_L' R_R'}
    (hz : z ∈ (cellRightModule T R_L' R_R').grading n) :
    (cellCast hL hR).symm z ∈ (cellRightModule T R_L R_R).grading n := by
  subst hL; subst hR; rw [cellCast_def]; exact hz

lemma cellCast_cellTotalD (hL : R_L = R_L') (hR : R_R = R_R') (z : CellCarrier T R_L R_R) :
    cellCast hL hR (cellTotalD R_L R_R z) = cellTotalD R_L' R_R' (cellCast hL hR z) := by
  subst hL; subst hR; rw [cellCast_def]; rfl

lemma cellCast_cell0 (hL : R_L = R_L') (hR : R_R = R_R') (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v)
    (α' : R_L'.Idx v) (β' : R_R'.Idx v) (hα : HEq α α') (hβ : HEq β β') (a : B_L.A) (b : B_R.A) :
    cellCast hL hR (cell0 (R_L := R_L) (R_R := R_R) v α β a b) = cell0 v α' β' a b := by
  subst hL; subst hR; cases hα; cases hβ; rw [cellCast_def]; rfl

lemma cellCast_cell1 (hL : R_L = R_L') (hR : R_R = R_R') (g : T.G) (α : R_L.Idx (T.src g))
    (β : R_R.Idx (T.tgt g)) (α' : R_L'.Idx (T.src g)) (β' : R_R'.Idx (T.tgt g))
    (hα : HEq α α') (hβ : HEq β β') (a : B_L.A) (b : B_R.A) :
    cellCast hL hR (cell1 (R_L := R_L) (R_R := R_R) g α β a b) = cell1 g α' β' a b := by
  subst hL; subst hR; cases hα; cases hβ; rw [cellCast_def]; rfl

lemma cellCast_cellDeriv (hL : R_L = R_L') (hR : R_R = R_R') (u v : T.V) (α : R_L.Idx u)
    (β : R_R.Idx v) (α' : R_L'.Idx u) (β' : R_R'.Idx v) (hα : HEq α α') (hβ : HEq β β')
    (x : PathAlg k T.toFreeGradedQuiver) :
    cellCast hL hR (cellDeriv R_L R_R u v α β x) = cellDeriv R_L' R_R' u v α' β' x := by
  subst hL; subst hR; cases hα; cases hβ; rw [cellCast_def]; rfl

lemma cellCast_leftSMul (hL : R_L = R_L') (hR : R_R = R_R') (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellCast hL hR (cellLeftSMul a z) = cellLeftSMul a (cellCast hL hR z) := by
  subst hL; subst hR; rw [cellCast_def]; rfl

lemma cellCast_opSMul (hL : R_L = R_L') (hR : R_R = R_R') (b : B_R.A) (z : CellCarrier T R_L R_R) :
    cellCast hL hR (MulOpposite.op b • z) = MulOpposite.op b • cellCast hL hR z := by
  subst hL; subst hR; rw [cellCast_def]; rfl

theorem CellElementwise.of_cast {R_L D_L R_L' D_L' : MatrixRep T B_L} {R_R D_R R_R' D_R' : MatrixRep T B_R}
    (hRL : R_L = R_L') (hRR : R_R = R_R') (hDL : D_L = D_L') (hDR : D_R = D_R')
    (f : CellCarrier T R_L R_R →ₗ[k] CellCarrier T D_L D_R)
    (f' : CellCarrier T R_L' R_R' →ₗ[k] CellCarrier T D_L' D_R')
    (hf : ∀ z, f' (cellCast hRL hRR z) = cellCast hDL hDR (f z)) {n : ℤ}
    (h : CellElementwise f n) : CellElementwise f' n := by
  subst hRL hRR hDL hDR
  have hff : f' = f := LinearMap.ext fun z ↦ by simpa [cellCast_def] using hf z
  subst hff
  exact h

end General

/-! ### Extensions by generators -/

namespace GenExt

variable {T : FreeGradedQuiverDGA k} (E : GenExt k T)
variable {A : Type u} [Ring A] [Algebra k A]

section Parts

variable (R_L R_R : MatrixRep E.toDGA (degreeZero k A))

/-- The components of the new cells whose generators have degree `m`. -/
def newPartFun (m : ℤ) (z : CellCarrier E.toDGA R_L R_R) : CellCarrier E.toDGA R_L R_R := fun i ↦
  match i with
  | Sum.inl _ => 0
  | Sum.inr ⟨Sum.inl _, _, _⟩ => 0
  | Sum.inr ⟨Sum.inr x, α, β⟩ => if E.deg x = m then z (Sum.inr ⟨Sum.inr x, α, β⟩) else 0

def newPart (m : ℤ) : CellCarrier E.toDGA R_L R_R →ₗ[k] CellCarrier E.toDGA R_L R_R where
  toFun := E.newPartFun R_L R_R m
  map_add' z₁ z₂ := by
    funext i
    rcases i with ⟨v, α, β⟩ | ⟨g | x, α, β⟩
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · dsimp only [newPartFun, Pi.add_apply]
      split_ifs
      · rfl
      · exact (add_zero 0).symm
  map_smul' c z := by
    funext i
    rcases i with ⟨v, α, β⟩ | ⟨g | x, α, β⟩
    · exact (smul_zero c).symm
    · exact (smul_zero c).symm
    · dsimp only [newPartFun, Pi.smul_apply, RingHom.id_apply]
      split_ifs
      · rfl
      · exact (smul_zero c).symm

lemma newPart_cell0 (m : ℤ) (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a b : A) :
    E.newPart R_L R_R m (cell0 (R_L := R_L) (R_R := R_R) v α β a b) = 0 := by
  funext i
  rcases i with ⟨v', α', β'⟩ | ⟨g | x, α', β'⟩
  · rfl
  · rfl
  · change (if E.deg x = m then _ else 0) = 0
    split_ifs
    · exact cell0_apply_ne _ _ _ _ _ (by intro h; cases h)
    · rfl

lemma newPart_cell1_inl (m : ℤ) (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a b : A) :
    E.newPart R_L R_R m (cell1 (R_L := R_L) (R_R := R_R) (Sum.inl g) α β a b) = 0 := by
  funext i
  rcases i with ⟨v', α', β'⟩ | ⟨g' | x, α', β'⟩
  · rfl
  · rfl
  · change (if E.deg x = m then _ else 0) = 0
    split_ifs
    · exact cell1_apply_ne _ _ _ _ _ (by intro h; cases h)
    · rfl

lemma newPart_cell1_inr (m : ℤ) (x : E.X) (α : R_L.Idx (E.src x)) (β : R_R.Idx (E.tgt x)) (a b : A) :
    E.newPart R_L R_R m (cell1 (R_L := R_L) (R_R := R_R) (Sum.inr x) α β a b) =
      if E.deg x = m then cell1 (R_L := R_L) (R_R := R_R) (Sum.inr x) α β a b else 0 := by
  funext i
  rcases i with ⟨v', α', β'⟩ | ⟨g' | x', α', β'⟩
  · change 0 = (if E.deg x = m then cell1 (R_L := R_L) (R_R := R_R) (Sum.inr x) α β a b else 0) _
    split_ifs
    · exact (cell1_apply_ne _ _ _ _ _ (by intro h; cases h)).symm
    · rfl
  · change 0 = (if E.deg x = m then cell1 (R_L := R_L) (R_R := R_R) (Sum.inr x) α β a b else 0) _
    split_ifs
    · exact (cell1_apply_ne _ _ _ _ _ (by intro h; cases h)).symm
    · rfl
  · change (if E.deg x' = m then _ else 0) =
      (if E.deg x = m then cell1 (R_L := R_L) (R_R := R_R) (Sum.inr x) α β a b else 0) _
    by_cases hi : (Sum.inr ⟨Sum.inr x', α', β'⟩ : CellIdx E.toDGA R_L R_R) = Sum.inr ⟨Sum.inr x, α, β⟩
    · cases hi
      split_ifs <;> rfl
    · split_ifs <;> simp only [cell1_apply_ne _ _ _ _ _ hi, Pi.zero_apply]

lemma cellTotalD_newPart (m : ℤ) (hm : ∀ x, E.deg x = m → E.dX x = 0) (z : CellCarrier E.toDGA R_L R_R) :
    cellTotalD R_L R_R (E.newPart R_L R_R m z) = 0 := by
  induction z using cellCarrier_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | hc0 v α β a b => exact (congrArg _ (E.newPart_cell0 R_L R_R m v α β a b)).trans (map_zero _)
  | hc1 g α β a b =>
    cases g with
    | inl g => exact (congrArg _ (E.newPart_cell1_inl R_L R_R m g α β a b)).trans (map_zero _)
    | inr x =>
      rw [show E.newPart R_L R_R m (cell1 (Sum.inr x) α β a b) = _ from
        E.newPart_cell1_inr R_L R_R m x α β a b]
      split_ifs with hx
      · rw [cellTotalD_degreeZero_neg_gen k R_L R_R (Sum.inr x) (E.deg_neg x).ne]
        have h0 : cellDeriv R_L R_R _ _ α β (E.toDGA.dGen (Sum.inr x)) = 0 := by
          change cellDeriv R_L R_R _ _ α β (E.incl (E.dX x)) = 0
          rw [hm x hx, map_zero, map_zero]
        rw [h0]
        exact neg_eq_zero.mpr ((cellOuterLinear k (R₁ := R_L) (R₂ := R_R) _ _).map_zero)
      · exact map_zero _

lemma eq_cellIncl_add_newPart (m : ℤ) (z : CellCarrier E.toDGA R_L R_R)
    (hz : z ∈ (cellRightModule E.toDGA R_L R_R).grading m) :
    z = E.cellIncl R_L R_R (E.cellRestr R_L R_R z) + E.newPart R_L R_R (m + 1) z := by
  funext i
  rcases i with ⟨v, α, β⟩ | ⟨g | x, α, β⟩
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · change z _ = 0 + (if E.deg x = m + 1 then _ else 0)
    rw [zero_add]
    split_ifs with hx
    · rfl
    · exact cellPiece_eq_zero_of_ne_degreeZero k R_L R_R _ m
        (by change m ≠ E.deg x - 1; omega) _ (hz _)

lemma eq_cellIncl_of_mem (m : ℤ) (hm : ∀ x, E.deg x ≠ m + 1) (z : CellCarrier E.toDGA R_L R_R)
    (hz : z ∈ (cellRightModule E.toDGA R_L R_R).grading m) :
    z = E.cellIncl R_L R_R (E.cellRestr R_L R_R z) := by
  refine (E.cellIncl_cellRestr R_L R_R z fun x α β ↦ ?_).symm
  exact cellPiece_eq_zero_of_ne_degreeZero k R_L R_R _ m
    (by change m ≠ E.deg x - 1; have := hm x; omega) _ (hz _)

lemma cellIncl_injective : Function.Injective (E.cellIncl R_L R_R) := fun z₁ z₂ h ↦ by
  rw [← E.cellRestr_cellIncl R_L R_R z₁, h, E.cellRestr_cellIncl]

end Parts

/-- Transport the elementwise comparison from the old generators to an
extension whose new cells miss degree `n` and have zero differential in
degree `n - 1`. -/
theorem cellElementwise_of_restr {R_L R_R D_L D_R : MatrixRep E.toDGA (degreeZero k A)}
    (f : CellCarrier E.toDGA R_L R_R →ₗ[k] CellCarrier E.toDGA D_L D_R)
    (f₀ : CellCarrier T (E.restrictRep R_L) (E.restrictRep R_R) →ₗ[k]
      CellCarrier T (E.restrictRep D_L) (E.restrictRep D_R))
    (hf : ∀ z, f (E.cellIncl R_L R_R z) = E.cellIncl D_L D_R (f₀ z))
    (n : ℤ) (hn : ∀ x, E.deg x ≠ n + 1) (hn' : ∀ x, E.deg x = n → E.dX x = 0)
    (h : CellElementwise f₀ n) : CellElementwise f n := by
  constructor
  · intro y hy hdy
    have hy₀ := E.cellRestr_mem_grading D_L D_R n y hy
    have hyeq := E.eq_cellIncl_of_mem D_L D_R n hn y hy
    have hdy₀ : cellTotalD _ _ (E.cellRestr D_L D_R y) = 0 := by
      apply E.cellIncl_injective D_L D_R
      rw [← E.cellTotalD_incl, ← hyeq, hdy, map_zero]
    obtain ⟨x₀, hx₀, hdx₀, w₀, hw₀, hdw₀⟩ := h.1 _ hy₀ hdy₀
    refine ⟨E.cellIncl R_L R_R x₀, E.cellIncl_mem_grading R_L R_R n x₀ hx₀, ?_,
      E.cellIncl D_L D_R w₀, E.cellIncl_mem_grading D_L D_R _ w₀ hw₀, ?_⟩
    · rw [E.cellTotalD_incl, hdx₀, map_zero]
    · rw [E.cellTotalD_incl, hdw₀, map_sub, ← hf, ← hyeq]
  · intro x hx hdx w hw hdw
    have hx₀ := E.cellRestr_mem_grading R_L R_R n x hx
    have hxeq := E.eq_cellIncl_of_mem R_L R_R n hn x hx
    have hdx₀ : cellTotalD _ _ (E.cellRestr R_L R_R x) = 0 := by
      apply E.cellIncl_injective R_L R_R
      rw [← E.cellTotalD_incl, ← hxeq, hdx, map_zero]
    have hw₀ := E.cellRestr_mem_grading D_L D_R _ w hw
    have hweq := E.eq_cellIncl_add_newPart D_L D_R _ w hw
    have hdw₀ : cellTotalD _ _ (E.cellRestr D_L D_R w) = f₀ (E.cellRestr R_L R_R x) := by
      apply E.cellIncl_injective D_L D_R
      rw [← E.cellTotalD_incl, ← hf, ← hxeq, ← hdw]
      conv_rhs => rw [hweq]
      rw [map_add, E.cellTotalD_newPart D_L D_R _ (fun x hx ↦ hn' x (by omega)), add_zero]
    obtain ⟨v₀, hv₀, hdv₀⟩ := h.2 _ hx₀ hdx₀ _ hw₀ hdw₀
    exact ⟨E.cellIncl R_L R_R v₀, E.cellIncl_mem_grading R_L R_R _ v₀ hv₀, by
      rw [E.cellTotalD_incl, hdv₀, ← hxeq]⟩

end GenExt

/-! ### The relation presentation in degrees zero and minus one -/

section Relation

variable (k)

theorem relationCellElementwise_zero :
    CellElementwise ((relationMatrixSubst k).diagComparisonLin (relationQuotHom k) (relationQuotHom k)) 0 := by
  constructor
  · intro y hy _
    obtain ⟨x, z, hxz⟩ := relationReducedVertexHomology_lift k ⟨y, hy⟩
    have hxz' := congrArg Subtype.val hxz
    change cellTotalD _ _ z.1 + (relationMatrixSubst k).diagComparisonLin _ _ x.1 = y at hxz'
    let z' : CellCarrier (relationDGA k) (relationReducedRep k) (relationReducedRep k) := z.1
    refine ⟨x.1, x.2, ?_, -z', ?_, ?_⟩
    · exact relationCells_eq_zero_outside k _ _ 1 (by decide) (by decide) (by decide) _
        ((cellRightModule _ _ _).d_mem 0 x.1 x.2)
    · rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact Submodule.neg_mem _ z.2
    · rw [map_neg, ← hxz']
      abel
  · intro x hx _ w hw hdw
    obtain ⟨v, hv⟩ := relationReducedVertexHomology_reflects_boundary k ⟨x, hx⟩
      ⟨⟨w, by rw [show (0 : ℤ) - 1 = -1 by norm_num] at hw; exact hw⟩, Subtype.ext hdw⟩
    exact ⟨v.1, by rw [show (0 : ℤ) - 1 = -1 by norm_num]; exact v.2, congrArg Subtype.val hv⟩

theorem relationCellElementwise_negOne :
    CellElementwise ((relationMatrixSubst k).diagComparisonLin (relationQuotHom k) (relationQuotHom k)) (-1) := by
  constructor
  · intro y hy hdy
    obtain ⟨x, hx, z, hxz⟩ := relationReducedArrowHomology_lift k ⟨y, hy⟩ (Subtype.ext hdy)
    have hxz' := congrArg Subtype.val hxz
    change cellTotalD _ _ z.1 + (relationMatrixSubst k).diagComparisonLin _ _ x.1 = y at hxz'
    let z' : CellCarrier (relationDGA k) (relationReducedRep k) (relationReducedRep k) := z.1
    refine ⟨x.1, x.2, congrArg Subtype.val hx, -z', ?_, ?_⟩
    · rw [show (-1 : ℤ) - 1 = -2 by norm_num]
      exact Submodule.neg_mem _ z.2
    · rw [map_neg, ← hxz']
      abel
  · intro x hx hdx w hw hdw
    obtain ⟨v, hv⟩ := relationReducedArrowHomology_reflects_boundary k ⟨x, hx⟩ (Subtype.ext hdx)
      ⟨⟨w, by rw [show (-1 : ℤ) - 1 = -2 by norm_num] at hw; exact hw⟩, Subtype.ext hdw⟩
    exact ⟨v.1, by rw [show (-1 : ℤ) - 1 = -2 by norm_num]; exact v.2, congrArg Subtype.val hv⟩

end Relation

end GorensteinSymmetry.Part23
