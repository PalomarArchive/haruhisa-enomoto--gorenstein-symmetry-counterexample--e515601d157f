module

public import GorensteinSymmetry.Part23.FinalAlgebraLGamma
public import GorensteinSymmetry.Part23.TopDegreeElementwise

/-! # Full faithfulness for the final algebra

The comparison of reduced cells of `L` is elementwise a homology isomorphism
in every degree: in degrees zero and minus one it comes from the relation
presentation, in degrees minus two and minus three from the block
elimination, and the other degrees vanish. Hence the derived tensor functor
of the substitution of `L` is fully faithful. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra FoxReduction CategoryTheory
open DifferentialGradedModule DifferentialGraded.Bimodule

universe u

variable {k : Type u} [Field k]

namespace RelationBlockData

variable (D : RelationBlockData k)

/-! ### Degrees zero and minus one -/

theorem cellElementwise_f₁ {n : ℤ} (hn : n = 0 ∨ n = -1) : CellElementwise D.f₁ n := by
  refine D.E₁.cellElementwise_extendSubst (relationMatrixSubst k) D.substH (relationQuotHom k) D.E₁_dX_quot n
    (fun _ ↦ by change (-1 : ℤ) ≠ n + 1; omega) (fun _ _ ↦ rfl) ?_
  rcases hn with rfl | rfl
  · exact relationCellElementwise_zero k
  · exact relationCellElementwise_negOne k

theorem cellElementwise_fL_low {n : ℤ} (hn : n = 0 ∨ n = -1) : CellElementwise D.fL n :=
  D.E₂.cellElementwise_extendSubst D.S₁ D.substW D.π₁ D.E₂_dX_quot n
    (fun _ ↦ by change (-2 : ℤ) ≠ n + 1; omega)
    (fun _ h ↦ absurd h (by change (-2 : ℤ) ≠ n; omega)) (D.cellElementwise_f₁ hn)

/-! ### Degrees minus two and minus three -/

/-- The substituted cells of degree minus three. -/
def βA : ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀) →+ CellCarrier D.L D.repΓL D.repΓL :=
  AddMonoidHom.mk' D.cellOfΓL₃ D.cellOfΓL₃_add

/-- The substituted cycles of degree minus two. -/
def βB : ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) ×
      (ProjBimod (relationVertexIdempotents k) D.U × relationProjectiveCycles k) →+
    CellCarrier D.L D.repΓL D.repΓL :=
  AddMonoidHom.mk' (fun b ↦ D.ιΓL (D.cellOfΓ₁ ((D.eqv.symm b.2).1, b.1))) fun b b' ↦ by
    have h : ((D.eqv.symm (b + b').2).1, (b + b').1) =
        ((D.eqv.symm b.2).1, b.1) + ((D.eqv.symm b'.2).1, b'.1) := by
      refine Prod.ext ?_ rfl
      change (D.eqv.symm (b.2 + b'.2)).1 = (D.eqv.symm b.2).1 + (D.eqv.symm b'.2).1
      rw [map_add]
      rfl
    rw [h, cellOfΓ₁_add, map_add]

/-- The ordinary cells of degree minus three. -/
def αC : ProjBimod (relationVertexIdempotents k) D.W →+ CellCarrier D.L D.repL D.repL :=
  AddMonoidHom.mk' D.cellOfL₃ D.cellOfL₃_add

/-- The ordinary cycles of degree minus two. -/
def αD : ProjBimod (relationVertexIdempotents k) D.H × relationProjectiveCycles k →+
    CellCarrier D.L D.repL D.repL :=
  AddMonoidHom.mk' (fun y ↦ D.ιL (D.cellOf₁ (y.2.1, y.1))) fun y y' ↦ by
    rw [← map_add, ← cellOf₁_add]
    rfl

lemma βB_apply (b) : D.βB b = D.ιΓL (D.cellOfΓ₁ ((D.eqv.symm b.2).1, b.1)) := rfl

lemma αD_apply (y) : D.αD y = D.ιL (D.cellOf₁ (y.2.1, y.1)) := rfl

lemma βB_injective : Function.Injective D.βB := fun b b' h ↦ by
  rw [βB_apply, βB_apply] at h
  have h₁ := D.cellOfΓ₁_injective (D.ιΓL_injective h)
  have h₂ : D.eqv.symm b.2 = D.eqv.symm b'.2 := Subtype.ext (congrArg Prod.fst h₁)
  exact Prod.ext (congrArg Prod.snd h₁) (D.eqv.symm.injective h₂)

lemma βB_mem (b) : D.βB b ∈ (cellRightModule D.L D.repΓL D.repΓL).grading (-2) :=
  D.ιΓL_mem_grading (D.cellOfΓ₁_mem _)

lemma βB_cycle (b) : cellTotalD D.repΓL D.repΓL (D.βB b) = 0 := by
  rw [βB_apply, ιΓL_cellTotalD, (D.cellTotalD_cellOfΓ₁_eq_zero_iff _).mpr (D.eqv.symm b.2).2, map_zero]

lemma βB_surj (x : CellCarrier D.L D.repΓL D.repΓL) (hx : x ∈ (cellRightModule D.L D.repΓL D.repΓL).grading (-2))
    (hxd : cellTotalD D.repΓL D.repΓL x = 0) : ∃ b, D.βB b = x := by
  obtain ⟨y, hy, rfl⟩ := D.exists_ιΓL (by norm_num) hx
  obtain ⟨Q, rfl⟩ := D.exists_cellOfΓ₁ hy
  rw [ιΓL_cellTotalD] at hxd
  have hQ := (D.cellTotalD_cellOfΓ₁_eq_zero_iff Q).mp (D.ιΓL_injective (hxd.trans (map_zero _).symm))
  refine ⟨(Q.2, D.eqv ⟨Q.1, hQ⟩), ?_⟩
  rw [βB_apply]
  change D.ιΓL (D.cellOfΓ₁ ((D.eqv.symm (D.eqv ⟨Q.1, hQ⟩)).1, Q.2)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma αD_injective : Function.Injective D.αD := fun y y' h ↦ by
  rw [αD_apply, αD_apply] at h
  have h₁ := D.cellOf₁_injective (D.ιL_injective h)
  exact Prod.ext (congrArg Prod.snd h₁) (Subtype.ext (congrArg Prod.fst h₁))

lemma αD_surj (y : CellCarrier D.L D.repL D.repL) (hy : y ∈ (cellRightModule D.L D.repL D.repL).grading (-2))
    (hyd : cellTotalD D.repL D.repL y = 0) : ∃ d, D.αD d = y := by
  obtain ⟨z, hz, rfl⟩ := D.exists_ιL (by norm_num) hy
  obtain ⟨Q, rfl⟩ := D.exists_cellOf₁ hz
  rw [ιL_cellTotalD] at hyd
  have hQ := (D.cellTotalD_cellOf₁_eq_zero_iff Q).mp (D.ιL_injective (hyd.trans (map_zero _).symm))
  exact ⟨(Q.2, ⟨Q.1, hQ⟩), rfl⟩

lemma hdA (a) : cellTotalD D.repΓL D.repΓL (D.βA a) = D.βB (D.d₁ a) :=
  (D.cellTotalD_cellOfΓL₃ a).trans (D.ιΓL_cellOfΓ₁ _).symm

lemma hdC (c) : cellTotalD D.repL D.repL (D.αC c) = D.αD (D.d₂ c) :=
  (D.cellTotalD_cellOfL₃ c).trans (D.ιL_cellOf₁ _).symm

lemma hfA (a) : D.fL (D.βA a) = D.αC (D.projX a) := D.fL_cellOfΓL₃ a

lemma hfB (b) : D.fL (D.βB b) = D.αD (D.projY b) := by
  rw [βB_apply, fL_ιΓL, f₁_cellOfΓ₁]
  refine (congrArg (fun P ↦ D.ιL (D.cellOf₁ P)) (D.Φ₁_cycle (D.eqv.symm b.2) b.1)).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem cellElementwise_fL_top : CellElementwise D.fL (-2) ∧ CellElementwise D.fL (-2 - 1) :=
  cellElementwise_top D.fL D.result.qi D.βA D.βB D.αC D.αD (-2)
    (fun a ↦ D.cellOfΓL₃_mem a) (fun _ hx ↦ D.exists_cellOfΓL₃ hx)
    D.βB_injective D.βB_mem D.βB_cycle D.βB_surj
    D.cellOfL₃_injective (fun c ↦ D.cellOfL₃_mem c) (fun _ hy ↦ D.exists_cellOfL₃ hy)
    D.αD_injective D.αD_surj D.hdA D.hdC D.hfA D.hfB
    (fun _ hy ↦ D.labL.eq_zero_of_shift_ne (D.L_shift_ne (by norm_num)) hy)

/-! ### All degrees -/

theorem cellElementwise_fL (n : ℤ) : CellElementwise D.fL n := by
  rcases lt_trichotomy n (-3) with h | rfl | h
  · exact cellElementwise_of_eq_zero _ n
      (fun _ hx ↦ D.labΓL.eq_zero_of_shift_ne (D.L_shift_ne (by omega)) hx)
      (fun _ hy ↦ D.labL.eq_zero_of_shift_ne (D.L_shift_ne (by omega)) hy)
  · exact D.cellElementwise_fL_top.2
  · rcases (show n = -2 ∨ n = -1 ∨ n = 0 ∨ 1 ≤ n by omega) with rfl | rfl | rfl | h'
    · exact D.cellElementwise_fL_top.1
    · exact D.cellElementwise_fL_low (Or.inr rfl)
    · exact D.cellElementwise_fL_low (Or.inl rfl)
    · exact cellElementwise_of_eq_zero _ n
        (fun _ hx ↦ D.labΓL.eq_zero_of_shift_ne (D.L_shift_ne_pos h') hx)
        (fun _ hy ↦ D.labL.eq_zero_of_shift_ne (D.L_shift_ne_pos h') hy)

/-- The derived tensor functor of the substitution of `L` is fully faithful. -/
def fullyFaithful_L : (derivedTensorFunctor D.S_L.P_T).FullyFaithful :=
  D.S_L.fullyFaithful_of_reducedDiagonal_quasiIso' D.πL D.isH0Quotient_πL
    (D.S_L.quasiIso_of_cellElementwise D.πL D.πL D.cellElementwise_fL)

end RelationBlockData

end GorensteinSymmetry.Part23
