module

public import GorensteinSymmetry.Part23.BlockCoordinates
public import GorensteinSymmetry.Part23.OrdinarySubstitution

/-! # Ordinary paths and prescribed matrices for block elimination -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- The concrete arrows of the ordinary quotient. -/
abbrev RelationArrowIdx := Σ v : Vertex, Σ w : Vertex, CArrow m₀ v w

abbrev relationArrowSrc (a : RelationArrowIdx) : Vertex := a.1

abbrev relationArrowTgt (a : RelationArrowIdx) : Vertex := a.2.1

/-- The arrow class in the ordinary quotient. -/
def relationArrowVal (a : RelationArrowIdx) : RelationH0 k :=
  relationH0Poly k (PathPoly.ofArrow a.2.2)

theorem relationH0Poly_corner {v w : Vertex} (p : PathPoly k m₀ v w) :
    relationVertex k v * relationH0Poly k p * relationVertex k w = relationH0Poly k p := by
  rw [relationVertex_mul_path, relationPath_mul_vertex]

theorem relationArrowVal_corner (a : RelationArrowIdx) :
    (relationVertexIdempotents k).e (relationArrowSrc a) * relationArrowVal k a *
      (relationVertexIdempotents k).e (relationArrowTgt a) = relationArrowVal k a := by
  simpa only [relationVertexIdempotents_e, relationArrowVal] using
    relationH0Poly_corner k (PathPoly.ofArrow a.2.2)

private def appendRelationArrow {v w s : Vertex}
    (p : GenPath relationArrowSrc relationArrowTgt v w) (a : CArrow m₀ w s) :
    GenPath relationArrowSrc relationArrowTgt v s :=
  match p with
  | .nil v => .cons (⟨v, s, a⟩ : RelationArrowIdx) (.nil s)
  | .cons b q => .cons b (appendRelationArrow q a)

/-- The same ordinary path, now in the generator format for block elimination. -/
def relationGenPath {v w : Vertex} (p : CPath m₀ v w) :
    GenPath relationArrowSrc relationArrowTgt v w :=
  match p with
  | .nil => .nil _
  | .cons a q => appendRelationArrow (relationGenPath q) a

private theorem evalRelationGenPath_appendArrow {v w s : Vertex}
    (p : GenPath relationArrowSrc relationArrowTgt v w) (a : CArrow m₀ w s) :
    evalPath (relationVertexIdempotents k) (relationArrowVal k) (appendRelationArrow p a) =
      evalPath (relationVertexIdempotents k) (relationArrowVal k) p * relationArrowVal k ⟨w, s, a⟩ := by
  induction p with
  | nil v =>
    simp only [appendRelationArrow, evalPath, relationVertexIdempotents_e, relationArrowVal]
    rw [relationVertex_mul_path, relationPath_mul_vertex]
  | cons b q ih =>
    rw [appendRelationArrow, evalPath, evalPath, ih, mul_assoc]

theorem evalRelationGenPath {v w : Vertex} (p : CPath m₀ v w) :
    evalPath (relationVertexIdempotents k) (relationArrowVal k) (relationGenPath p) =
      relationH0Poly k (PathPoly.ofPath p) := by
  induction p with
  | nil =>
    rw [relationGenPath, evalPath]
    exact relationVertexIdempotents_e k _
  | cons a p ih =>
    rw [relationGenPath, evalRelationGenPath_appendArrow, ih]
    change relationH0Poly k (PathPoly.ofPath p) * relationH0Poly k (PathPoly.ofArrow a) = _
    rw [← relationH0Poly_comp, PathPoly.ofArrow, PathPoly.ofPath_comp]
    rfl

/-- The ordinary quotient corners are spanned by lists of paths of the concrete arrows. -/
theorem relationCorner_span (v w : Vertex) (a : RelationH0 k)
    (ha : (relationVertexIdempotents k).e v * a * (relationVertexIdempotents k).e w = a) :
    ∃ l : List (k × GenPath relationArrowSrc relationArrowTgt v w),
      a = (l.map fun p ↦ p.1 • evalPath (relationVertexIdempotents k) (relationArrowVal k) p.2).sum := by
  rw [relationVertexIdempotents_e, relationVertexIdempotents_e] at ha
  obtain ⟨p, rfl⟩ := exists_relationH0Poly_of_corner k a ha
  clear ha
  classical
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨[], (relationH0Poly k).map_zero⟩
  | add p q hp hq =>
    obtain ⟨l, hl⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨l ++ m, by rw [List.map_append, List.sum_append, map_add, hl, hm]⟩
  | single p c =>
    refine ⟨[(c, relationGenPath p)], ?_⟩
    have hc : (Finsupp.single p c : PathPoly k m₀ v w) = c • PathPoly.ofPath p := by
      simp [PathPoly.ofPath, Finsupp.smul_single]
    rw [hc, map_smul]
    simp [evalRelationGenPath]

/-- The distinguished common coordinates from the ordinary path construction. -/
@[expose] def relationSpecialCoords : SpecialCoords m₀ where
  cCoord := specialH
  cCoord_inj := specialH_injective

private theorem relationPathMat_eq_single {v w i j : Vertex}
    (P : PathMat k m₀ v w) (a : CoordIdx m₀ v i) (b : CoordIdx m₀ w j)
    (p : RelationH0 k)
    (hvalue : relationH0Poly k (P i j a b) = p)
    (hzero : ∀ (i' j' : Vertex) (a' : CoordIdx m₀ v i') (b' : CoordIdx m₀ w j'),
      (⟨i', a'⟩ : Σ i : Vertex, CoordIdx m₀ v i) ≠ ⟨i, a⟩ ∨
        (⟨j', b'⟩ : Σ j : Vertex, CoordIdx m₀ w j) ≠ ⟨j, b⟩ →
      P i' j' a' b' = 0) :
    relationPathMat k P = Matrix.single ⟨v, i, a⟩ ⟨w, j, b⟩ p := by
  ext ⟨v', c⟩ ⟨w', d⟩
  by_cases hv : v' = v
  · subst v'
    by_cases hw : w' = w
    · subst w'
      rw [relationPathMat_inside]
      by_cases hc : c = ⟨i, a⟩
      · subst c
        by_cases hd : d = ⟨j, b⟩
        · subst d
          simpa using hvalue
        · rw [hzero _ _ _ _ (Or.inr hd), map_zero]
          simp [Matrix.single, Ne.symm hd]
      · rw [hzero _ _ _ _ (Or.inl hc), map_zero]
        simp [Matrix.single, Ne.symm hc]
    · rw [relationPathMat_outside k P _ _ (Or.inr hw)]
      simp [Matrix.single, Ne.symm hw]
  · rw [relationPathMat_outside k P _ _ (Or.inl hv)]
    simp [Matrix.single, Ne.symm hv]

theorem relationPathMat_kUnit {v w : Vertex} (e : KUnit m₀ v w) :
    relationPathMat k (kUnitPathMat k e) =
      Matrix.single ⟨v, e.label, e.srcCoord⟩ ⟨w, e.label, e.dstCoord⟩
        (relationVertex k e.label) := by
  apply relationPathMat_eq_single
  · simp [kUnitPathMat, relationVertex]
  · intro i j a b h
    by_cases hi : i = e.label
    · subst i
      by_cases hj : j = e.label
      · subst j
        cases h with
        | inl h => simp [kUnitPathMat, show a ≠ e.srcCoord from fun he ↦ h (by rw [he])]
        | inr h => simp [kUnitPathMat, show b ≠ e.dstCoord from fun he ↦ h (by rw [he])]
      · simp [kUnitPathMat, hj]
    · simp [kUnitPathMat, hi]

/-- The scalar path from `p` realizes the requested input matrix unit. -/
theorem relationFromPUnit_subst (v : Vertex) (hv : v ≠ .p) (i : Vertex) (a : CoordIdx m₀ v i) :
    (relationOrdinarySubst k).F (relationH0Poly k (fromPUnit k v hv i a)) =
      Matrix.single (pPos m₀ i) ⟨v, i, a⟩ (relationVertex k i) := by
  rw [relationOrdinarySubst_poly, substPoly_fromPUnit, relationPathMat_kUnit]
  rfl

/-- The scalar path into `t` realizes the requested output matrix unit. -/
theorem relationToTUnit_subst (v : Vertex) (hv : v ≠ .t) (i : Vertex) (a : CoordIdx m₀ v i) :
    (relationOrdinarySubst k).F (relationH0Poly k (toTUnit k v hv i a)) =
      Matrix.single ⟨v, i, a⟩ ⟨Vertex.t, i, .common ()⟩ (relationVertex k i) := by
  rw [relationOrdinarySubst_poly, substPoly_toTUnit, relationPathMat_kUnit]

private theorem relationPathMat_placeArrow {v w : Vertex} (a : CArrow m₀ v w) (idx : Fin 22) :
    relationPathMat k (placeArrow k a idx) =
      Matrix.single (pPos m₀ v) ⟨cVtx, w, .common (specialH idx)⟩
        (relationH0Poly k (PathPoly.ofArrow a)) := by
  apply relationPathMat_eq_single
  · simp [placeArrow]
    split
    · rfl
    · contradiction
  · intro i j α β h
    by_cases hi : i = v
    · subst i
      by_cases hj : j = w
      · subst j
        have hα : α = (CoordIdx.common () : CoordIdx m₀ .p v) := by
          cases α with
          | common x => cases x; rfl
          | extra _ hp => exact (hp rfl).elim
        subst α
        have hb : β ≠ .common (specialH idx) := by
          intro he
          subst β
          exact h.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
        simp [placeArrow, hb]
      · simp [placeArrow, hj]
    · simp [placeArrow, hi]

/-- The arrow-reading path places its arrow in the distinguished coordinate. -/
theorem relationQPath_subst (a : RelationArrowIdx) :
    (relationOrdinarySubst k).F (relationH0Poly k (qPath k a.2.2)) =
      Matrix.single (pPos m₀ (relationArrowSrc a))
        (relationSpecialCoords.physPos (relationArrowTgt a) relationSpecialCoords.xIdx)
        (relationArrowVal k a) := by
  rw [relationOrdinarySubst_poly, substPoly_qPath, relationPathMat_placeArrow]
  have h : relationSpecialCoords.xIdx ≠ relationSpecialCoords.exchIdx := by
    change idxX ≠ idxExch
    intro he
    have hj := idxAtC_injective he
    exact (by decide : spX ≠ spExch) hj
  have hm : relationSpecialCoords.physPos (relationArrowTgt a) relationSpecialCoords.xIdx =
      ⟨cVtx, relationArrowTgt a, .common (specialH spX)⟩ := by
    unfold SpecialCoords.physPos
    rw [dite_eq_right (fun he ↦ h he.2)]
    rfl
  simp only [hm, relationArrowVal]

end GorensteinSymmetry.Part23
