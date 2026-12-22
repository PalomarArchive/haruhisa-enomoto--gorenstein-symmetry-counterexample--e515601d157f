module

public import GorensteinSymmetry.Part23.RelationDGA
public import GorensteinSymmetry.Part23.MatrixSubstitution

/-! # Matrix substitution on the relation algebra

Read the ordinary arrow matrices and the matrices of relation symbols in
the free graded path algebra. The compatibility of the original substitution
with the relation differential then gives a differential graded substitution.
-/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- Copies of the simple vertex labels in the ordinary substitution. -/
abbrev RelationCopyIdx (v : Vertex) := Σ i : Vertex, Fin (multMatrix m₀ v i)

/-- Identify the copy indices with the coordinates of the ordinary substitution. -/
def relationCopyEquiv (v : Vertex) :
    RelationCopyIdx v ≃ (Σ i : Vertex, CoordIdx m₀ v i) :=
  (Equiv.sigmaCongrRight fun i : Vertex ↦
    (@Fintype.equivFin (CoordIdx m₀ v i) (instFintypeCoordIdx m₀ v i)).symm)

abbrev relationCoord (v : Vertex) (α : RelationCopyIdx v) : CoordIdx m₀ v α.1 :=
  (@Fintype.equivFin (CoordIdx m₀ v α.1) (instFintypeCoordIdx m₀ v α.1)).symm α.2

/-- Image of an arrow or relation generator in a matrix entry. -/
def relationSubstGen : ∀ g : RelationGenerator,
    RelationCopyIdx (relationGradedQuiver.src g) →
    RelationCopyIdx (relationGradedQuiver.tgt g) →
      PathAlg k relationGradedQuiver
  | .inl ⟨v, w, a⟩, α, β =>
      relationOrdinaryPoly k (substArrow k a α.1 β.1
        (relationCoord v α) (relationCoord w β))
  | .inr r, α, β =>
      relationSymbolPoly k (substRel k r α.1 β.1
        (relationCoord r.src α) (relationCoord r.tgt β))

theorem relationSubstGen_corner (g : RelationGenerator)
    (α : RelationCopyIdx (relationGradedQuiver.src g))
    (β : RelationCopyIdx (relationGradedQuiver.tgt g)) :
    relationSubstGen k g α β ∈ PathAlg.corner α.1 β.1 := by
  cases g with
  | inl a => obtain ⟨v, w, a⟩ := a; exact relationOrdinaryPoly_mem_corner k _
  | inr r => exact relationSymbolPoly_mem_corner k _

theorem relationSubstGen_degree (g : RelationGenerator)
    (α : RelationCopyIdx (relationGradedQuiver.src g))
    (β : RelationCopyIdx (relationGradedQuiver.tgt g)) :
    relationSubstGen k g α β ∈ PathAlg.grading (relationGradedQuiver.deg g) := by
  cases g with
  | inl a => obtain ⟨v, w, a⟩ := a; exact relationOrdinaryPoly_mem_grading k _
  | inr r => exact relationSymbolPoly_mem_grading k _

/-- Path evaluation of the chosen generator matrices in traversal order. -/
abbrev relationEvalPath {u v : relationGradedQuiver.V} (p : GPath relationGradedQuiver u v)
    (α : RelationCopyIdx u) (β : RelationCopyIdx v) : PathAlg k relationGradedQuiver :=
  evalMatrixPath (Q := relationGradedQuiver) RelationCopyIdx
    (fun {_} α ↦ PathAlg.e (k := k) (Q := relationGradedQuiver) α.1) (relationSubstGen k) p α β

@[simp]
theorem relationEvalPath_single (g : RelationGenerator)
    (α : RelationCopyIdx (relationGradedQuiver.src g))
    (β : RelationCopyIdx (relationGradedQuiver.tgt g)) :
    relationEvalPath k (GPath.single (Q := relationGradedQuiver) g) α β =
      relationSubstGen k g α β := by
  classical
  change (∑ γ, relationSubstGen k g α γ * (if γ = β then PathAlg.e (k := k) γ.1 else 0)) = _
  rw [Finset.sum_eq_single β]
  · rw [ite_eq_left rfl]
    exact PathAlg.mul_e_of_mem_corner (relationSubstGen_corner k g α β)
  · intro γ _ h
    rw [ite_eq_right h, mul_zero]
  · simp

private theorem relationEvalPath_e_mul {u v : relationGradedQuiver.V} (p : GPath relationGradedQuiver u v)
    (α : RelationCopyIdx u) (β : RelationCopyIdx v) :
    PathAlg.e (k := k) (Q := relationGradedQuiver) α.1 * relationEvalPath k p α β = relationEvalPath k p α β := by
  cases p with
  | nil v =>
    change _ * (if α = β then PathAlg.e (Q := relationGradedQuiver) α.1 else 0) = _
    by_cases h : α = β
    · subst β
      simp [relationEvalPath, evalMatrixPath, PathAlg.e_mul_e]
    · simp [relationEvalPath, evalMatrixPath, h]
  | cons g p =>
    change _ * (∑ γ, relationSubstGen k g α γ * relationEvalPath k p γ β) = _
    rw [Finset.mul_sum]
    change (∑ γ, PathAlg.e α.1 * (relationSubstGen k g α γ * relationEvalPath k p γ β)) =
      ∑ γ, relationSubstGen k g α γ * relationEvalPath k p γ β
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← mul_assoc, PathAlg.e_mul_of_mem_corner (relationSubstGen_corner k g α γ)]

theorem relationEvalPath_append {u v w : relationGradedQuiver.V}
    (p : GPath relationGradedQuiver u v) (q : GPath relationGradedQuiver v w)
    (α : RelationCopyIdx u) (β : RelationCopyIdx w) :
    relationEvalPath k (p.append q) α β =
      ∑ γ : RelationCopyIdx v, relationEvalPath k p α γ * relationEvalPath k q γ β := by
  classical
  induction p with
  | nil v =>
    change relationEvalPath k q α β =
      ∑ γ, (if α = γ then PathAlg.e (k := k) (Q := relationGradedQuiver) α.1 else 0) * relationEvalPath k q γ β
    rw [Finset.sum_eq_single α]
    · rw [ite_eq_left rfl, relationEvalPath_e_mul]
    · intro γ _ h
      rw [ite_eq_right (Ne.symm h), zero_mul]
    · simp
  | cons h p ih =>
    rw [GPath.append]
    change (∑ δ, relationSubstGen k h α δ * relationEvalPath k (p.append q) δ β) =
      ∑ γ, (∑ δ, relationSubstGen k h α δ * relationEvalPath k p δ γ) * relationEvalPath k q γ β
    simp_rw [ih, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- Evaluation of the chosen graded matrices on an ordinary path gives the
already constructed ordinary matrix substitution. -/
theorem relationEvalPath_ordinary {v w : Vertex} (p : CPath m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    relationEvalPath k (relationOrdinaryPath p) α β =
      relationOrdinaryPoly k (substPath k p α.1 β.1
        (relationCoord v α) (relationCoord w β)) := by
  classical
  induction p with
  | nil =>
    rcases α with ⟨i, a⟩
    rcases β with ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      by_cases hab : a = b
      · subst b
        simp [relationOrdinaryPath, relationEvalPath, evalMatrixPath, substPath,
          PathMat.id, PathPoly.one, PathAlg.e, PathWord.nilWord]
        rfl
      · have hαβ : (⟨i, a⟩ : RelationCopyIdx v) ≠ ⟨i, b⟩ :=
          fun h ↦ hab (eq_of_heq (Sigma.mk.inj h).2)
        have hcoord : relationCoord v ⟨i, a⟩ ≠ relationCoord v ⟨i, b⟩ :=
          fun h ↦ hαβ ((relationCopyEquiv v).injective (Sigma.ext rfl (heq_of_eq h)))
        simp [relationOrdinaryPath, relationEvalPath, evalMatrixPath, substPath,
          PathMat.id, hαβ]
        rw [ite_eq_right hcoord, map_zero]
    · have hαβ : (⟨i, a⟩ : RelationCopyIdx v) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      simp [relationOrdinaryPath, relationEvalPath, evalMatrixPath, substPath, PathMat.id, hαβ, hij]
  | @cons u w a p ih =>
    let g : RelationGenerator := .inl ⟨u, w, a⟩
    rw [relationOrdinaryPath]
    change _ = relationOrdinaryPoly k (PathMat.mul (substArrow k a) (substPath k p) α.1 β.1
        (relationCoord v α) (relationCoord w β))
    rw [relationEvalPath_append]
    simp only [PathMat.mul, map_sum]
    let terms (δ : Σ i : Vertex, CoordIdx m₀ u i) :=
      relationOrdinaryPoly k ((substArrow k a δ.1 β.1 δ.2 (relationCoord w β)).comp
        (substPath k p α.1 δ.1 (relationCoord v α) δ.2))
    have hsum : (∑ δ, terms δ) = ∑ i, ∑ η : CoordIdx m₀ u i, terms ⟨i, η⟩ :=
      Fintype.sum_sigma terms
    change _ = ∑ i, ∑ η : CoordIdx m₀ u i, terms ⟨i, η⟩
    rw [← hsum]
    apply Fintype.sum_equiv (relationCopyEquiv u) _ terms
    intro γ
    rw [ih, relationEvalPath_single]
    change relationOrdinaryPoly k (substPath k p α.1 γ.1
        (relationCoord v α) (relationCoord u γ)) *
        relationOrdinaryPoly k (substArrow k a γ.1 β.1
          (relationCoord u γ) (relationCoord w β)) = _
    exact (relationOrdinaryPoly_comp k _ _).symm

/-- Linear evaluation in one matrix entry of the relation substitution. -/
abbrev relationEvalEntry (v w : Vertex) (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    PathAlg k relationGradedQuiver →ₗ[k] PathAlg k relationGradedQuiver :=
  evalMatrixAlg (Q := relationGradedQuiver) RelationCopyIdx
    (fun {_} α ↦ PathAlg.e (k := k) α.1) (relationSubstGen k) v w α β

@[simp]
theorem relationEvalEntry_ofPath {v w : Vertex} (p : GPath relationGradedQuiver v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    relationEvalEntry k v w α β (PathAlg.ofPath (k := k) p) = relationEvalPath k p α β := by
  simp [relationEvalEntry, evalMatrixAlg, PathAlg.ofPath]

theorem relationEvalEntry_ordinaryPoly {v w : Vertex} (p : PathPoly k m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    relationEvalEntry k v w α β (relationOrdinaryPoly k p) =
      relationOrdinaryPoly k (substPoly k p α.1 β.1
        (relationCoord v α) (relationCoord w β)) := by
  classical
  induction p using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, substPoly_zero]
    exact (map_zero (relationOrdinaryPoly k)).symm
  | add p q hp hq =>
    rw [map_add, map_add, substPoly_add]
    change _ = relationOrdinaryPoly k
      (substPoly k p α.1 β.1 (relationCoord v α) (relationCoord w β) +
        substPoly k q α.1 β.1 (relationCoord v α) (relationCoord w β))
    rw [map_add, hp, hq]
  | single p c =>
    have hpoly : (Finsupp.single p c : PathPoly k m₀ v w) = c • PathPoly.ofPath p := by
      simp [PathPoly.ofPath, Finsupp.smul_single]
    rw [relationOrdinaryPoly_single, map_smul, relationEvalEntry_ofPath, relationEvalPath_ordinary]
    rw [hpoly, substPoly_smul, substPoly_ofPath]
    exact (map_smul (relationOrdinaryPoly k) c _).symm

/-- The matrix substitution of the ordinary presentation lifts to its
relation dg algebra, using the displayed matrices of relation symbols. -/
def relationMatrixSubst : DGMatrixSubst (relationDGA k) where
  mult := multMatrix m₀
  substGen := relationSubstGen k
  substGen_corner := relationSubstGen_corner k
  substGen_deg := relationSubstGen_degree k
  substGen_d g α β := by
    cases g with
    | inl a =>
      obtain ⟨v, w, a⟩ := a
      let p := substArrow k a α.1 β.1 (relationCoord v α) (relationCoord w β)
      change (relationDGA k).d (relationOrdinaryPoly k p) = relationEvalEntry k v w α β 0
      rw [map_zero]
      have hp : relationOrdinaryPoly k p ∈ (relationDGA k).toDGA.grading 0 :=
        relationOrdinaryPoly_mem_grading k p
      have hd := (relationDGA k).toDGA.d_mem 0 _ hp
      have hbot := (relationDGA k).toDGA_connective 1 (by decide)
      have hz : (relationDGA k).toDGA.d (relationOrdinaryPoly k p) = 0 := by
        have ht : (relationDGA k).toDGA.d (relationOrdinaryPoly k p) ∈
            (relationDGA k).toDGA.grading 1 := by simpa only [zero_add] using hd
        rw [hbot, Submodule.mem_bot] at ht
        exact ht
      exact hz
    | inr r =>
      change (relationDGA k).d (relationSymbolPoly k (substRel k r α.1 β.1
        (relationCoord r.src α) (relationCoord r.tgt β))) =
          relationEvalEntry k r.src r.tgt α β (relationOrdinaryPoly k (aRelPoly k r))
      rw [d_relationSymbolPoly, relationEvalEntry_ordinaryPoly, substRel_compat_diff]

end GorensteinSymmetry.Part23
