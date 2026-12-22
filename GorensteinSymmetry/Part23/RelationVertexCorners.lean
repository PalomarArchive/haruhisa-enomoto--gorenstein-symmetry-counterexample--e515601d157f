module

public import GorensteinSymmetry.Part23.RelationCohomology

/-! # The scalar diagonal corners of the ordinary relation algebra -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

private theorem stepInterval_src_lt_tgt (J : StepInterval) : J.src < J.tgt := by
  rw [Vertex.lt_iff_idx_lt]
  change J.start.val + 2 < J.start.val + J.len + 2
  have h := J.hpos
  omega

private theorem aRel_src_lt_tgt (r : ARel) : r.src < r.tgt := by
  rcases r with r | r
  · cases r with
    | kComp u v w huv hvw _ _ => exact Vertex.level_lt_imp_lt (lt_trans huv hvw)
    | stepExtraIn a v _ => exact Vertex.level_lt_imp_lt (v.level_lt_line a.succ)
    | stepExtraOut a w _ => exact Vertex.level_lt_imp_lt (w.line_lt_level a.castSucc)
    | constActionEq a base _ _ => exact Vertex.level_lt_imp_lt (base.v.level_lt_line a.succ)
    | shortLine I _ => exact stepInterval_src_lt_tgt I.1
    | longLineStruct I _ => exact stepInterval_src_lt_tgt I.1
  · cases r with
    | longLineTest I _ => exact stepInterval_src_lt_tgt I.1

private theorem relationGenerator_src_lt_tgt (g : RelationGenerator) :
    relationGradedQuiver.src g < relationGradedQuiver.tgt g := by
  rcases g with ⟨v, w, a⟩ | r
  · exact a.src_lt_tgt
  · exact aRel_src_lt_tgt r

private theorem relationPath_src_le_tgt {v w : relationGradedQuiver.V}
    (p : GPath relationGradedQuiver v w) : (v : Vertex) ≤ w := by
  induction p with
  | nil => exact le_rfl
  | cons g _ ih => exact (relationGenerator_src_lt_tgt g).le.trans ih

variable (k : Type u) [Field k]

private def vertexCoefficient (v : Vertex) : PathAlg k relationGradedQuiver →ₗ[k] k where
  toFun x := x.coeff (PathWord.nilWord v)
  map_add' x y := PathAlg.coeff_add x y _
  map_smul' c x := PathAlg.coeff_smul c x _

private theorem vertexCoefficient_d (v : Vertex) (x : PathAlg k relationGradedQuiver) :
    vertexCoefficient k v ((relationDGA k).toDGA.d x) = 0 := by
  let L : PathAlg k relationGradedQuiver →ₗ[k] k :=
    (vertexCoefficient k v).comp (relationDGA k).toDGA.d
  change L x = 0
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum L]
  apply Finset.sum_eq_zero
  rintro ⟨u, w, p⟩ _
  rw [map_smul, smul_eq_mul]
  apply mul_eq_zero_of_right
  change vertexCoefficient k v
    (PathAlg.gradedLeibnizExtend (relationDGA k).dGen (PathAlg.ofWord ⟨u, w, p⟩)) = 0
  rw [PathAlg.gradedLeibnizExtend_ofWord]
  cases p with
  | nil => exact map_zero _
  | cons g p =>
    by_contra hn
    have h := PathAlg.dPath_mem_corner (relationDGA k).dGen (relationDGA k).dGen_corner (.cons g p)
    obtain ⟨hs, ht⟩ := h (PathWord.nilWord v) hn
    have hst := lt_of_lt_of_le (relationGenerator_src_lt_tgt g) (relationPath_src_le_tgt p)
    change v = relationGradedQuiver.src g at hs
    change v = _ at ht
    exact (ne_of_lt hst) (hs.symm.trans ht)

/-- Every vertex idempotent survives in the ordinary quotient. -/
theorem relationVertex_ne_zero (v : Vertex) : relationVertex k v ≠ 0 := by
  intro h
  change H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
    (relationDegreeZeroPoly k (PathPoly.one v)) = 0 at h
  obtain ⟨x, _, hx⟩ := (H0Alg.mkAlgHom_eq_zero_iff _ _ _).mp h
  have hcoeff := (vertexCoefficient_d k v x).symm.trans (congrArg (vertexCoefficient k v) hx)
  change 0 = vertexCoefficient k v (relationOrdinaryPoly k (PathPoly.one v)) at hcoeff
  have he : relationOrdinaryPoly k (PathPoly.one v) = PathAlg.e (Q := relationGradedQuiver) (k := k) v := by
    simp [PathPoly.one, relationOrdinaryPath, PathAlg.ofPath, PathAlg.e, PathWord.nilWord]
  rw [he] at hcoeff
  change 0 = (PathAlg.single (PathWord.nilWord (Q := relationGradedQuiver) v) (1 : k)).coeff
    (PathWord.nilWord v) at hcoeff
  exact zero_ne_one (hcoeff.trans (PathAlg.coeff_single_self _ _))

/-- A reverse corner in the directed presentation is zero. -/
theorem relationVertexCorner_eq_zero {v w : Vertex} (h : w < v) (x : RelationH0 k)
    (hx : relationVertex k v * x * relationVertex k w = x) : x = 0 := by
  obtain ⟨p, hp⟩ := exists_relationH0Poly_of_corner k x hx
  have hzero : p = 0 := by
    ext q
    exact (not_le_of_gt h q.src_le_tgt).elim
  rw [← hp, hzero, map_zero]

/-- The diagonal corner at a vertex is spanned by that vertex idempotent. -/
theorem relationVertexCorner_eq_smul (v : Vertex) (x : RelationH0 k)
    (hx : relationVertex k v * x * relationVertex k v = x) :
    ∃ c : k, x = c • relationVertex k v := by
  obtain ⟨p, hp⟩ := exists_relationH0Poly_of_corner k x hx
  have hnil (q : CPath m₀ v v) : q = .nil := by
    cases q with
    | nil => rfl
    | cons a q => exact (not_lt_of_ge q.src_le_tgt a.src_lt_tgt).elim
  have hp' : p = p .nil • PathPoly.one v := by
    ext q
    rw [hnil q]
    simp [PathPoly.one]
  exact ⟨p .nil, hp.symm.trans ((congrArg (relationH0Poly k) hp').trans (map_smul _ _ _))⟩

end GorensteinSymmetry.Part23
