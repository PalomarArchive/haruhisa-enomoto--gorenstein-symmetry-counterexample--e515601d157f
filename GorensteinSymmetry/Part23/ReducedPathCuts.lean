module

public import GorensteinSymmetry.Part23.ReducedRelationComparison

/-! # The cut expansion of a degree-zero path derivative -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra

universe u

/-- A distinguished occurrence of a generator in a graded path, with
its prefix and suffix. -/
structure CellPathCut (Q : FreeGradedQuiver) (u w : Q.V) where
  g : Q.G
  leftPath : GPath Q u (Q.src g)
  rightPath : GPath Q (Q.tgt g) w

namespace CellPathCut

variable {Q : FreeGradedQuiver}

@[expose] def prepend {w : Q.V} (g : Q.G) (c : CellPathCut Q (Q.tgt g) w) :
    CellPathCut Q (Q.src g) w := ⟨c.g, .cons g c.leftPath, c.rightPath⟩

/-- Enumerate all generator occurrences, with their two outside paths. -/
@[expose] def ofPath : {u w : Q.V} → GPath Q u w → List (CellPathCut Q u w)
  | _, _, .nil _ => []
  | _, _, .cons g p => ⟨g, .nil _, p⟩ :: (ofPath p).map (prepend g)

end CellPathCut

variable (k : Type u) [Field k]
variable {T : FreeGradedQuiverDGA k} {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
variable (R₁ : MatrixRep T B₁) (R₂ : MatrixRep T B₂)

/-- The contribution to the derivative from one occurrence in a path. -/
@[expose] def evalCellPathCut {u w : T.V} (α : R₁.Idx u) (β : R₂.Idx w)
    (c : CellPathCut T.toFreeGradedQuiver u w) : CellCarrier T R₁ R₂ :=
  ∑ γ : R₁.Idx (T.src c.g), ∑ δ : R₂.Idx (T.tgt c.g),
    cell1 (R_L := R₁) (R_R := R₂) c.g γ δ (R₁.evalPath c.leftPath α γ) (R₂.evalPath c.rightPath δ β)

private theorem cell1_sum_left {ι : Type*} (s : Finset ι)
    (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) (f : ι → B₁.A) (b : B₂.A) :
    cell1 (R_L := R₁) (R_R := R₂) g α β (∑ i ∈ s, f i) b =
      ∑ i ∈ s, cell1 (R_L := R₁) (R_R := R₂) g α β (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cell1_add_left, ih]

theorem evalCellPathCut_first {w : T.V} (g : T.G) (p : GPath T.toFreeGradedQuiver (T.tgt g) w)
    (α : R₁.Idx (T.src g)) (β : R₂.Idx w) :
    evalCellPathCut k R₁ R₂ α β ⟨g, .nil _, p⟩ =
      ∑ δ : R₂.Idx (T.tgt g), cell1 (R_L := R₁) (R_R := R₂) g α δ (R₁.idem α).val (R₂.evalPath p δ β) := by
  classical
  unfold evalCellPathCut
  rw [Finset.sum_eq_single α]
  · simp [MatrixRep.evalPath_nil]
  · intro γ _ hγ
    simp [MatrixRep.evalPath_nil, hγ.symm]
  · simp

theorem evalCellPathCut_prepend {w : T.V} (g : T.G)
    (c : CellPathCut T.toFreeGradedQuiver (T.tgt g) w) (α : R₁.Idx (T.src g)) (β : R₂.Idx w) :
    evalCellPathCut k R₁ R₂ α β (c.prepend g) =
      ∑ γ : R₁.Idx (T.tgt g), cellLeftSMul (R₁.matGen g α γ) (evalCellPathCut k R₁ R₂ γ β c) := by
  classical
  simp only [evalCellPathCut, CellPathCut.prepend, MatrixRep.evalPath_cons, cell1_sum_left,
    cellLeftSMul_sum, cellLeftSMul_cell1]
  let F (a : R₁.Idx (T.tgt g)) (b : R₁.Idx (T.src c.g)) (d : R₂.Idx (T.tgt c.g)) :=
    cell1 (R_L := R₁) (R_R := R₂) c.g b d
      (R₁.matGen g α a * R₁.evalPath c.leftPath a b) (R₂.evalPath c.rightPath d β)
  change (∑ b, ∑ d, ∑ a, F a b d) = ∑ a, ∑ b, ∑ d, F a b d
  calc
    _ = ∑ b, ∑ a, ∑ d, F a b d := Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem cellLeftSMul_listSum {ι : Type*} (a : B₁.A) (l : List ι) (f : ι → CellCarrier T R₁ R₂) :
    cellLeftSMul a (l.map f).sum = (l.map (fun i ↦ cellLeftSMul a (f i))).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [cellLeftSMul_add, ih]

private theorem listSum_sum {ι X M : Type*} [Fintype ι] [AddCommMonoid M]
    (l : List X) (f : ι → X → M) :
    (∑ i, (l.map (f i)).sum) = (l.map (fun x ↦ ∑ i, f i x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib, ih]

/-- The derivative of a path of degree zero is a sum over its generator
occurrences, evaluating the outside coefficients separately. -/
theorem cellDerivPath_eq_cuts {u w : T.V} (p : GPath T.toFreeGradedQuiver u w) (hp : p.deg = 0)
    (α : R₁.Idx u) (β : R₂.Idx w) :
    cellDerivPath R₁ R₂ p α β = ((CellPathCut.ofPath p).map (evalCellPathCut k R₁ R₂ α β)).sum := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    have hdeg : T.deg g + p.deg = 0 := hp
    have hg := T.deg_nonpos g
    have hp' := p.deg_nonpos
    have h₀ : T.deg g = 0 := by omega
    have hp₀ : p.deg = 0 := by omega
    simp only [cellDerivPath, h₀, Int.negOnePow_zero, Units.val_one, one_zsmul, CellPathCut.ofPath,
      List.map_cons, List.sum_cons, List.map_map, evalCellPathCut_first]
    apply congrArg₂ (· + ·) rfl
    let C := CellPathCut.ofPath p
    let F (γ : R₁.Idx (T.tgt g)) (c : CellPathCut T.toFreeGradedQuiver (T.tgt g) _) :=
      cellLeftSMul (R₁.matGen g α γ) (evalCellPathCut k R₁ R₂ γ β c)
    calc
      _ = ∑ γ, (C.map (F γ)).sum := by
        refine Finset.sum_congr rfl (fun γ _ ↦ ?_)
        rw [ih hp₀]
        exact cellLeftSMul_listSum k R₁ R₂ _ _ _
      _ = (C.map (fun c ↦ ∑ γ, F γ c)).sum := listSum_sum C F
      _ = _ := congrArg (fun f ↦ (C.map f).sum)
        (funext fun c ↦ (evalCellPathCut_prepend k R₁ R₂ g c α β).symm)

/-- All three pieces of a cut of a degree-zero path have degree zero. -/
theorem CellPathCut.degree_zero_of_mem {u w : T.V} {p : GPath T.toFreeGradedQuiver u w}
    (hp : p.deg = 0) {c : CellPathCut T.toFreeGradedQuiver u w} (hc : c ∈ CellPathCut.ofPath p) :
    c.leftPath.deg = 0 ∧ T.deg c.g = 0 ∧ c.rightPath.deg = 0 := by
  induction p with
  | nil => simp [CellPathCut.ofPath] at hc
  | cons g p ih =>
    have hdeg : T.deg g + p.deg = 0 := hp
    have hg := T.deg_nonpos g
    have hp' := p.deg_nonpos
    have h₀ : T.deg g = 0 := by omega
    have hp₀ : p.deg = 0 := by omega
    simp only [CellPathCut.ofPath, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨c', hc', rfl⟩
    · exact ⟨rfl, h₀, hp₀⟩
    · obtain ⟨hL, hG, hR⟩ := ih hp₀ hc'
      refine ⟨?_, hG, hR⟩
      change T.deg g + c'.leftPath.deg = 0
      rw [h₀, hL, add_zero]

end GorensteinSymmetry.Part23
