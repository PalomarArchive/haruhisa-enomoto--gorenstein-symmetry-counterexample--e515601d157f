module

public import GorensteinSymmetry.Part23.GenExtSpec
public import GorensteinSymmetry.Part23.ReducedFoxCorner
public import GorensteinSymmetry.Part23.GeneratorExtensionSubst

/-! # Reduced derivatives after adjoining generators

Elements above the degrees of the new generators come from the old algebra,
the reduced derivative commutes with the inclusion of the old algebra, and a
graded piece of reduced cells without cells of its degree is zero. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra FoxReduction
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k}

namespace ReducedCellLabels

variable {A : Type u} [Ring A] [Algebra k A] [Finite T.V] [Finite T.G]
variable {E : VertexIdempotents k A} {R₁ R₂ : MatrixRep T (degreeZero k A)}

/-- A graded piece without cells of its degree is zero. -/
theorem eq_zero_of_shift_ne (L : ReducedCellLabels k E R₁ R₂) {n : ℤ}
    (h : ∀ i : CellIdx T R₁ R₂, cellShift k i ≠ n) {x : CellCarrier T R₁ R₂}
    (hx : x ∈ (cellRightModule T R₁ R₂).grading n) : x = 0 := by
  have h0 : L.equiv n ⟨x, hx⟩ = L.equiv n 0 := ProjBimod.ext_val fun s ↦ absurd s.2 (h s.1)
  exact congrArg Subtype.val ((L.equiv n).injective h0)

end ReducedCellLabels

namespace FoxReduction

variable {A : Type u} [Ring A] [Algebra k A] (π : T.toDGA.Hom (degreeZero k A))

/-- The reduced differential of the derivative of an element of nonzero degree. -/
lemma cellTotalD_foxDelta_of_ne {n : ℤ} (hn : n ≠ 0) {x : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.grading n) :
    cellTotalD (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) (foxDelta π x) = - foxDelta π (T.d x) := by
  rw [foxDelta_apply, foxDelta_apply, map_sum]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [cellTotalD, LinearMap.add_apply, cellIntD_cellDeriv, cellPhi_cellDeriv]
  simp only [Fintype.univ_punit, Finset.sum_singleton,
    ofHom_evalEntry_of_mem_ne (π := π) hn hx, cell0_zero_left, cell0_zero_right, sub_self, add_zero]
  rfl

lemma foxDelta_mem_grading {n : ℤ} {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading n) :
    foxDelta π x ∈ (cellRightModule T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)).grading (n - 1) := by
  rw [foxDelta_apply]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦
    (cellDeriv_mem (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit hx).1

end FoxReduction

namespace GenExt

variable (E : GenExt k T)

/-- Above the degrees of the new generators every element comes from the old algebra. -/
lemma incl_retr_of_mem {n : ℤ} (hn : ∀ x, E.deg x < n) (x : PathAlg k E.quiver)
    (hx : x ∈ PathAlg.grading n) : E.incl (E.retr x) = x := by
  have hpath : ∀ {u v : E.quiver.V} (p : GPath E.quiver u v), n ≤ p.deg →
      E.incl (E.retr (PathAlg.ofPath (k := k) (Q := E.quiver) p)) = PathAlg.ofPath p := by
    intro u v p
    induction p with
    | nil v =>
      intro _
      change E.incl (E.retr (PathAlg.e v)) = PathAlg.e v
      rw [E.retr_e, E.incl_e]
    | cons g p ih =>
      intro hdeg
      have hp := p.deg_nonpos
      have hsum : n ≤ E.quiver.deg g + p.deg := hdeg
      cases g with
      | inl g =>
        have h2 : T.deg g ≤ 0 := T.deg_nonpos g
        have h1 : n ≤ T.deg g + p.deg := hsum
        rw [← PathAlg.gen_mul_ofPath, map_mul, map_mul, ih (by omega), E.retr_gen_inl, E.incl_gen]
      | inr x =>
        have := hn x
        change n ≤ E.deg x + p.deg at hsum
        omega
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  rcases w with ⟨u, v, p⟩
  exact hpath p (le_of_eq (hx _ (Finsupp.mem_support_iff.mp hw)).symm)

variable {A : Type u} [Ring A] [Algebra k A]

/-- The reduced derivative commutes with the inclusion of the old algebra. -/
theorem foxDelta_incl (π : T.toDGA.Hom (degreeZero k A)) (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0)
    (x : PathAlg k T.toFreeGradedQuiver) :
    foxDelta (E.extHom π hπ) (E.incl x) =
      E.cellIncl _ _ (cellCast (E.restrictRep_ofHom_extHom π hπ).symm (E.restrictRep_ofHom_extHom π hπ).symm
        (foxDelta π x)) := by
  rw [foxDelta_apply, foxDelta_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [E.cellDeriv_incl]
  congr 1
  exact (cellCast_cellDeriv (T := T) (E.restrictRep_ofHom_extHom π hπ).symm (E.restrictRep_ofHom_extHom π hπ).symm
    (u : T.V) (v : T.V) PUnit.unit PUnit.unit PUnit.unit PUnit.unit HEq.rfl HEq.rfl x).symm

end GenExt

end GorensteinSymmetry.Part23
