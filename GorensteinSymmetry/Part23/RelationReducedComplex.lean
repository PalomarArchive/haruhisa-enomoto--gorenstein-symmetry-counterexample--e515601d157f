module

public import GorensteinSymmetry.Part23.OrdinarySubstitution

/-! # Degrees of the concrete reduced diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGraded DifferentialGradedAlgebra

universe u

variable (k : Type u) [Field k]

private theorem baseChange_degreeZero_eq_zero {A : Type u} [Ring A] [Algebra k A]
    {n : ℤ} (hn : n ≠ 0)
    (x : (baseChangeModule (degreeZero k A) (degreeZero k A)).M)
    (hx : x ∈ (baseChangeModule (degreeZero k A) (degreeZero k A)).grading n) :
    x = 0 := by
  have hs : (baseChangeModule (degreeZero k A) (degreeZero k A)).grading n ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨r, s, a, b, ha, hb, hrs, rfl⟩
    change bcTmul a b = 0
    by_cases hr : r = 0
    · have hs : s ≠ 0 := by omega
      have hb' : b = 0 := by simpa [degreeZero, degreeZeroGrading, hs] using hb
      rw [hb', bcTmul_zero_right]
    · have ha' : a = 0 := by simpa [degreeZero, degreeZeroGrading, hr] using ha
      rw [ha', bcTmul_zero_left]
  exact hs hx

/-- Shift of a vertex or generator cell. -/
abbrev cellShift {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂} :
    CellIdx T R₁ R₂ → ℤ
  | .inl _ => 0
  | .inr ⟨g, _, _⟩ => T.deg g - 1

/-- Over degree-zero coefficient algebras, a cell is concentrated in its
shift degree. -/
theorem cellPiece_eq_zero_of_ne_degreeZero
    {A : Type u} [Ring A] [Algebra k A] {T : FreeGradedQuiverDGA k}
    (R₁ R₂ : MatrixRep T (degreeZero k A)) (i : CellIdx T R₁ R₂) (n : ℤ)
    (hn : n ≠ cellShift k i)
    (x : (cellPiece T R₁ R₂ i).M) (hx : x ∈ (cellPiece T R₁ R₂ i).grading n) :
    x = 0 := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact Subtype.ext (baseChange_degreeZero_eq_zero k (by simpa using hn) x.1 hx)
  · change n ≠ T.deg g - 1 at hn
    exact Subtype.ext (baseChange_degreeZero_eq_zero k (by omega) x.1 hx)

theorem cellPiece_mem_grading_shift
    {A : Type u} [Ring A] [Algebra k A] {T : FreeGradedQuiverDGA k}
    (R₁ R₂ : MatrixRep T (degreeZero k A)) (i : CellIdx T R₁ R₂)
    (x : (cellPiece T R₁ R₂ i).M) : x ∈ (cellPiece T R₁ R₂ i).grading (cellShift k i) := by
  let M := cellPiece T R₁ R₂ i
  change x ∈ M.grading (cellShift k i)
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | @homogeneous n x =>
    by_cases hn : n = cellShift k i
    · exact hn ▸ x.2
    · have hx : x.1 = 0 := cellPiece_eq_zero_of_ne_degreeZero k R₁ R₂ i n hn x.1 x.2
      rw [hx]
      exact Submodule.zero_mem _

/-- A homogeneous component of the reduced cell module consists of the
cells whose shifts agree with that degree. -/
@[expose] def cellGradingEquiv
    {A : Type u} [Ring A] [Algebra k A] {T : FreeGradedQuiverDGA k}
    (R₁ R₂ : MatrixRep T (degreeZero k A)) (n : ℤ) :
    (cellRightModule T R₁ R₂).grading n ≃ₗ[k]
      (∀ i : {i : CellIdx T R₁ R₂ // cellShift k i = n}, (cellPiece T R₁ R₂ i.1).M) where
  toFun x i := x.1 i.1
  invFun x :=
    ⟨fun i ↦ if hi : cellShift k i = n then x ⟨i, hi⟩ else 0, fun i ↦ by
      change (if hi : cellShift k i = n then x ⟨i, hi⟩ else 0) ∈ (cellPiece T R₁ R₂ i).grading n
      by_cases hi : cellShift k i = n
      · rw [dite_eq_left hi]
        exact hi ▸ cellPiece_mem_grading_shift k R₁ R₂ i (x ⟨i, hi⟩)
      · rw [dite_eq_right hi]
        exact Submodule.zero_mem _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if hi : cellShift k i = n then x.1 i else 0) = x.1 i
    split
    · rfl
    · exact (cellPiece_eq_zero_of_ne_degreeZero k R₁ R₂ i n (Ne.symm ‹_›) (x.1 i) (x.2 i)).symm
  right_inv x := by
    funext i
    change (if hi : cellShift k i.1 = n then x ⟨i.1, hi⟩ else 0) = x i
    rw [dite_eq_left i.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "T₀" => relationDGA

/-- The reduced diagonal for the relation presentation has no terms outside
degrees zero, minus one, and minus two. -/
theorem relationCells_eq_zero_outside
    (R₁ R₂ : MatrixRep (T₀ k) (degreeZero k (RelationH0 k))) (n : ℤ)
    (h₀ : n ≠ 0) (h₁ : n ≠ -1) (h₂ : n ≠ -2)
    (x : CellCarrier (T₀ k) R₁ R₂) (hx : x ∈ (cellRightModule (T₀ k) R₁ R₂).grading n) :
    x = 0 := by
  funext i
  apply cellPiece_eq_zero_of_ne_degreeZero k R₁ R₂ i n _ (x i) (hx i)
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact h₀
  · cases g with
    | inl a => exact h₁
    | inr r => exact h₂

/-- Both reduced diagonals are exact away from the three displayed degrees. -/
theorem relationCells_exactAt_outside
    (R₁ R₂ : MatrixRep (T₀ k) (degreeZero k (RelationH0 k))) (n : ℤ)
    (h₀ : n ≠ 0) (h₁ : n ≠ -1) (h₂ : n ≠ -2) :
    (cellRightModule (T₀ k) R₁ R₂).toCochainComplex.ExactAt n :=
  exactAt_of_grading_eq_zero _ n (relationCells_eq_zero_outside k R₁ R₂ n h₀ h₁ h₂)

end GorensteinSymmetry.Part23
