module

public import GorensteinSymmetry.Part23.RelationDGA
public import GorensteinSymmetry.Part23.ConnectiveReduction
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.BigOperators

/-! # Degree-zero cohomology of the relation algebra

The degree-zero part has the ordinary paths as a basis. A word of degree
minus one contains exactly one relation symbol, so the boundaries in degree
zero are the two-sided ideal of the displayed relations. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

/-- A degree-zero graded path consists entirely of ordinary arrows. -/
theorem exists_relationOrdinaryPath_of_degree_zero {v w : relationGradedQuiver.V}
    (p : GPath relationGradedQuiver v w) (hp : p.deg = 0) :
    ∃ q : CPath m₀ v w, relationOrdinaryPath q = p := by
  induction p with
  | nil v => exact ⟨.nil, by simp [relationOrdinaryPath]⟩
  | cons g p ih =>
    have hsum : relationGradedQuiver.deg g + p.deg = 0 := hp
    have hg := relationGradedQuiver.deg_nonpos g
    have hp₀ := p.deg_nonpos
    have hg0 : relationGradedQuiver.deg g = 0 := by omega
    have hp0 : p.deg = 0 := by omega
    cases g with
    | inr r => change (-1 : ℤ) = 0 at hg0; omega
    | inl g =>
      obtain ⟨v, u, a⟩ := g
      obtain ⟨q, rfl⟩ := ih hp0
      refine ⟨q.comp (CPath.single a), ?_⟩
      rw [relationOrdinaryPath_comp]
      simp [relationOrdinaryPath, CPath.single, GPath.single, GPath.append]

/-- A graded path of degree minus one consists of an ordinary prefix, one
relation symbol, and an ordinary suffix. -/
theorem exists_relationSymbol_factorization {v w : relationGradedQuiver.V}
    (p : GPath relationGradedQuiver v w) (hp : p.deg = -1) :
    ∃ (r : ARel) (q₁ : CPath m₀ v r.src) (q₂ : CPath m₀ r.tgt w),
      p = ((relationOrdinaryPath q₁).append
        (GPath.single (Q := relationGradedQuiver) (Sum.inr r))).append
          (relationOrdinaryPath q₂) := by
  induction p with
  | nil v => change (0 : ℤ) = -1 at hp; omega
  | cons g p ih =>
    have hsum : relationGradedQuiver.deg g + p.deg = -1 := hp
    cases g with
    | inr r =>
      have hp0 : p.deg = 0 := by
        change -1 + p.deg = -1 at hsum
        omega
      obtain ⟨q, rfl⟩ := exists_relationOrdinaryPath_of_degree_zero p hp0
      exact ⟨r, .nil, q, by simp [relationOrdinaryPath, GPath.single, GPath.append]⟩
    | inl g =>
      obtain ⟨v, u, a⟩ := g
      have hp1 : p.deg = -1 := by change 0 + p.deg = -1 at hsum; omega
      obtain ⟨r, q₁, q₂, hq⟩ := ih hp1
      refine ⟨r, q₁.comp (CPath.single a), q₂, ?_⟩
      rw [relationOrdinaryPath_comp, hq]
      simp [relationOrdinaryPath, CPath.single, GPath.single, GPath.append]

variable (k : Type u) [Field k]

/-- The degree-zero cohomology of the relation dg algebra. -/
abbrev RelationH0 := H0Alg (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))

instance : FiniteDimensional k (RelationH0 k) := inferInstance

/-- A path polynomial as an element of the degree-zero subalgebra. -/
def relationDegreeZeroPoly {v w : Vertex} :
    PathPoly k m₀ v w →ₗ[k] degZeroSubalgebra (relationDGA k).toDGA where
  toFun p := ⟨relationOrdinaryPoly k p, relationOrdinaryPoly_mem_grading k p⟩
  map_add' p q := Subtype.ext (map_add (relationOrdinaryPoly k) p q)
  map_smul' c p := Subtype.ext (map_smul (relationOrdinaryPoly k) c p)

/-- The image in degree-zero cohomology of an ordinary path polynomial. -/
def relationH0Poly {v w : Vertex} : PathPoly k m₀ v w →ₗ[k] RelationH0 k :=
  (H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))).toLinearMap.comp
    (relationDegreeZeroPoly k)

@[simp]
theorem relationH0Poly_aRelPoly (r : ARel) : relationH0Poly k (aRelPoly k r) = 0 := by
  change H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
    (relationDegreeZeroPoly k (aRelPoly k r)) = 0
  rw [H0Alg.mkAlgHom_eq_zero_iff]
  refine ⟨PathAlg.gen (Q := relationGradedQuiver) (Sum.inr r), PathAlg.gen_mem_grading (Q := relationGradedQuiver) (Sum.inr r), ?_⟩
  exact (relationDGA k).d_gen (Sum.inr r)

theorem relationH0Poly_comp {u v w : Vertex} (q : PathPoly k m₀ v w) (p : PathPoly k m₀ u v) :
    relationH0Poly k (q.comp p) = relationH0Poly k p * relationH0Poly k q := by
  have he : relationDegreeZeroPoly k (q.comp p) = relationDegreeZeroPoly k p * relationDegreeZeroPoly k q :=
    Subtype.ext (relationOrdinaryPoly_comp k q p)
  let π := H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
  change π (relationDegreeZeroPoly k (q.comp p)) = π (relationDegreeZeroPoly k p) * π (relationDegreeZeroPoly k q)
  rw [he, map_mul]

/-- The image of the trivial path at a vertex. -/
def relationVertex (v : Vertex) : RelationH0 k :=
  relationH0Poly k (PathPoly.one v)

@[simp]
theorem relationVertex_sq (v : Vertex) : relationVertex k v * relationVertex k v = relationVertex k v := by
  unfold relationVertex
  rw [← relationH0Poly_comp, PathPoly.comp_one]

@[simp]
theorem relationVertex_mul_path {v w : Vertex} (p : PathPoly k m₀ v w) :
    relationVertex k v * relationH0Poly k p = relationH0Poly k p := by
  unfold relationVertex
  rw [← relationH0Poly_comp, PathPoly.comp_one]

@[simp]
theorem relationPath_mul_vertex {v w : Vertex} (p : PathPoly k m₀ v w) :
    relationH0Poly k p * relationVertex k w = relationH0Poly k p := by
  unfold relationVertex
  rw [← relationH0Poly_comp, PathPoly.one_comp]

theorem relationVertex_orthogonal {v w : Vertex} (h : v ≠ w) :
    relationVertex k v * relationVertex k w = 0 := by
  let π := H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
  let a (i : Vertex) := relationDegreeZeroPoly k (PathPoly.one i)
  change π (a v) * π (a w) = 0
  rw [← map_mul]
  have hmul : a v * a w = 0 := by
    apply Subtype.ext
    change relationOrdinaryPoly k (PathPoly.one v) * relationOrdinaryPoly k (PathPoly.one w) = 0
    simp only [PathPoly.one, relationOrdinaryPoly_single, one_smul, relationOrdinaryPath]
    change PathAlg.e (k := k) (Q := relationGradedQuiver) v * PathAlg.e w = 0
    rw [PathAlg.e_mul_e, ite_eq_right h]
  rw [hmul, map_zero]

theorem relationVertex_sum : ∑ v : Vertex, relationVertex k v = 1 := by
  let π := H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
  let a (v : Vertex) := relationDegreeZeroPoly k (PathPoly.one v)
  change (∑ v, π (a v)) = 1
  rw [← map_sum]
  have ha : (∑ v, a v) = 1 := by
    apply Subtype.ext
    have hsum := map_sum ((degZeroSubalgebra (relationDGA k).toDGA).val.toLinearMap) a Finset.univ
    change (∑ v, a v).1 = (1 : PathAlg k relationGradedQuiver)
    refine hsum.trans ?_
    change (∑ v, relationOrdinaryPoly k (PathPoly.one v)) = (1 : PathAlg k relationGradedQuiver)
    simp only [PathPoly.one, relationOrdinaryPoly_single, relationOrdinaryPath, one_smul]
    exact PathAlg.sum_e (k := k) (Q := relationGradedQuiver)
  rw [ha, map_one]

/-- The degree-zero corner is spanned by the ordinary paths between its two
vertices. -/
theorem exists_relationOrdinaryPoly_of_corner {u v : Vertex} (x : PathAlg k relationGradedQuiver)
    (hx : x ∈ PathAlg.grading 0) (hcorner : x ∈ PathAlg.corner u v) :
    ∃ p : PathPoly k m₀ u v, relationOrdinaryPoly k p = x := by
  classical
  let w₀ := x.toFinsupp.support
  have hterm (w : PathWord relationGradedQuiver) (hw : w ∈ w₀) :
      ∃ p : PathPoly k m₀ u v, relationOrdinaryPoly k p = PathAlg.ofWord w := by
    have hne := Finsupp.mem_support_iff.mp hw
    obtain ⟨hs, ht⟩ := hcorner w hne
    rcases w with ⟨s, t', path⟩
    change s = u at hs
    change t' = v at ht
    subst s
    subst t'
    have hdeg := (PathAlg.mem_grading_iff _ _).mp hx ⟨u, v, path⟩ hne
    obtain ⟨q, hq⟩ := exists_relationOrdinaryPath_of_degree_zero path hdeg
    refine ⟨PathPoly.ofPath q, ?_⟩
    rw [PathPoly.ofPath, relationOrdinaryPoly_single, one_smul, hq]
    rfl
  choose p hp using hterm
  refine ⟨∑ w ∈ w₀.attach, x.coeff w.1 • p w.1 w.2, ?_⟩
  simp only [map_sum, map_smul, hp]
  exact (Finset.sum_attach (s := w₀)
    (f := fun w ↦ x.coeff w • PathAlg.ofWord w)).trans (PathAlg.sum_coeff_smul_ofWord x)

/-- Each corner of the ordinary quotient is spanned by the images of its
ordinary paths. -/
theorem exists_relationH0Poly_of_corner {u v : Vertex} (x : RelationH0 k)
    (hx : relationVertex k u * x * relationVertex k v = x) :
    ∃ p : PathPoly k m₀ u v, relationH0Poly k p = x := by
  let π := H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
  obtain ⟨y, hy⟩ := H0Alg.mkAlgHom_surjective (relationDGA k).toDGA
    (isConnective_freeQuiver (relationDGA k)) x
  let a (i : Vertex) := relationDegreeZeroPoly k (PathPoly.one i)
  let z := a u * y * a v
  have hz : π z = x := by
    dsimp only [z]
    rw [map_mul, map_mul]
    change relationVertex k u * π y * relationVertex k v = x
    exact (congrArg (fun y ↦ relationVertex k u * y * relationVertex k v) hy).trans hx
  have ha (i : Vertex) : (a i).1 = PathAlg.e (Q := relationGradedQuiver) (k := k) i := by
    change relationOrdinaryPoly k (PathPoly.one i) = _
    simp [PathPoly.one, relationOrdinaryPath, PathAlg.ofPath, PathAlg.e, PathWord.nilWord]
  have hc : (z.1 : PathAlg k relationGradedQuiver) ∈ PathAlg.corner u v := by
    change (a u).1 * y.1 * (a v).1 ∈ PathAlg.corner (Q := relationGradedQuiver) u v
    rw [ha u, ha v]
    let y' : PathAlg k relationGradedQuiver := y.1
    change PathAlg.e u * y' * PathAlg.e v ∈ PathAlg.corner u v
    rw [← PathAlg.sum_coeff_smul_ofWord y', Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    apply Submodule.smul_mem
    by_cases hs : w.src = u
    · by_cases ht : w.tgt = v
      · rw [PathAlg.e_mul_ofWord, ite_eq_left hs.symm, PathAlg.ofWord_mul_e, ite_eq_left ht]
        exact PathAlg.single_mem_corner hs ht 1
      · rw [PathAlg.e_mul_ofWord, ite_eq_left hs.symm, PathAlg.ofWord_mul_e, ite_eq_right ht]
        exact Submodule.zero_mem _
    · rw [PathAlg.e_mul_ofWord, ite_eq_right (Ne.symm hs), zero_mul]
      exact Submodule.zero_mem _
  obtain ⟨p, hp⟩ := exists_relationOrdinaryPoly_of_corner k z.1 z.2 hc
  exact ⟨p, (congrArg π (Subtype.ext hp : relationDegreeZeroPoly k p = z)).trans hz⟩

private theorem d_ordinaryBasis {v w : Vertex} (p : CPath m₀ v w) :
    (relationDGA k).toDGA.d (PathAlg.ofPath (relationOrdinaryPath p)) = 0 := by
  have hp := PathAlg.ofPath_mem_grading (k := k) (relationOrdinaryPath p)
  rw [degree_relationOrdinaryPath] at hp
  exact (isConnective_freeQuiver (relationDGA k)).d_eq_zero_of_mem_zero hp

/-- The ideal of the displayed relations inside the ordinary path algebra,
realized as the degree-zero subalgebra of the relation algebra. -/
def displayedRelationIdeal : TwoSidedIdeal (degZeroSubalgebra (relationDGA k).toDGA) :=
  TwoSidedIdeal.span (Set.range fun r : ARel ↦ relationDegreeZeroPoly k (aRelPoly k r))

set_option maxHeartbeats 1000000 in
/-- Each degree-minus-one basis word differentiates to a product of one
displayed relation with an ordinary path on either side. -/
theorem d_degreeNegOne_word {v w : Vertex}
    (p : GPath relationGradedQuiver v w) (hp : p.deg = -1) :
    ∃ (r : ARel) (q₁ : CPath m₀ v r.src) (q₂ : CPath m₀ r.tgt w),
      (relationDGA k).toDGA.d (PathAlg.ofPath p) =
        PathAlg.ofPath (relationOrdinaryPath q₁) *
          relationOrdinaryPoly k (aRelPoly k r) * PathAlg.ofPath (relationOrdinaryPath q₂) := by
  obtain ⟨r, q₁, q₂, rfl⟩ := exists_relationSymbol_factorization p hp
  refine ⟨r, q₁, q₂, ?_⟩
  let p₁ := relationOrdinaryPath q₁
  let p₂ := relationOrdinaryPath q₂
  let g : RelationGenerator := Sum.inr r
  let h : GPath relationGradedQuiver r.src r.tgt := GPath.single (Q := relationGradedQuiver) g
  let d := relationDGA_dGen k
  have dc : ∀ g : RelationGenerator, d g ∈
      PathAlg.corner (Q := relationGradedQuiver) (relationGradedQuiver.src g) (relationGradedQuiver.tgt g) :=
    (relationDGA k).dGen_corner
  have h₁ : PathAlg.dPath d p₁ = 0 := by
    rw [← PathAlg.gradedLeibnizExtend_ofPath]
    exact d_ordinaryBasis k q₁
  have h₂ : PathAlg.dPath d p₂ = 0 := by
    rw [← PathAlg.gradedLeibnizExtend_ofPath]
    exact d_ordinaryBasis k q₂
  have hgen : PathAlg.dPath d h = relationOrdinaryPoly k (aRelPoly k r) := by
    rw [← PathAlg.gradedLeibnizExtend_ofPath]
    exact (relationDGA k).d_gen g
  change PathAlg.gradedLeibnizExtend d (PathAlg.ofPath ((p₁.append h).append p₂)) = _
  have hword := PathAlg.gradedLeibnizExtend_ofPath (Q := relationGradedQuiver) d ((p₁.append h).append p₂)
  refine hword.trans ?_
  refine (PathAlg.dPath_append (Q := relationGradedQuiver) d dc (p₁.append h) p₂).trans ?_
  rw [PathAlg.dPath_append (Q := relationGradedQuiver) d dc p₁ h, h₁, h₂, hgen]
  have hdeg : p₁.deg = 0 := degree_relationOrdinaryPath q₁
  rw [hdeg, zero_mul, zero_add, mul_zero, smul_zero, add_zero,
    Int.negOnePow_zero, Units.val_one, one_zsmul]
  rfl

private def degreeNegOneBoundary :
    ((relationDGA k).toDGA.grading (-1)) →ₗ[k] degZeroSubalgebra (relationDGA k).toDGA where
  toFun x := ⟨(relationDGA k).toDGA.d x.1, by
    have h := (relationDGA k).toDGA.d_mem (-1) x.1 x.2
    exact h⟩
  map_add' x y := Subtype.ext (map_add (relationDGA k).toDGA.d x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (relationDGA k).toDGA.d c x.1)

private theorem mem_relationBoundaries_iff (x : degZeroSubalgebra (relationDGA k).toDGA) :
    x ∈ degZeroBoundaries (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k)) ↔
      ∃ y ∈ (relationDGA k).toDGA.grading (-1), (relationDGA k).toDGA.d y = x.1 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- The boundaries are precisely the ideal of the displayed ordinary
relations, so the connective cohomology quotient is the intended
ordinary algebra. -/
theorem degZeroBoundaries_eq_displayedRelationIdeal :
    degZeroBoundaries (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k)) =
      displayedRelationIdeal k := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, hdy⟩ := (mem_relationBoundaries_iff k x).mp hx
    classical
    let support := y.toFinsupp.support
    have hw (w : PathWord relationGradedQuiver) (hw : w ∈ support) : w.path.deg = -1 :=
      (PathAlg.mem_grading_iff _ _).mp hy w (Finsupp.mem_support_iff.mp hw)
    let term (w : PathWord relationGradedQuiver) :
        (relationDGA k).toDGA.grading (-1) :=
      if hw' : w ∈ support then ⟨PathAlg.ofWord w, PathAlg.single_mem_grading (hw w hw') 1⟩ else 0
    have hd : (⟨y, hy⟩ : (relationDGA k).toDGA.grading (-1)) =
        ∑ w ∈ support, y.coeff w • term w := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      have he : (∑ w ∈ support, (y.coeff w • term w : (relationDGA k).toDGA.grading (-1)).1) =
          ∑ w ∈ support, y.coeff w • PathAlg.ofWord w := by
        refine Finset.sum_congr rfl fun w hw' ↦ ?_
        simp [term, hw']
        rfl
      rw [he]
      exact (PathAlg.sum_coeff_smul_ofWord y).symm
    have hx' : x = degreeNegOneBoundary k ⟨y, hy⟩ := Subtype.ext hdy.symm
    rw [hx', hd, map_sum]
    apply TwoSidedIdeal.finsetSum_mem
    intro w hw'
    rw [map_smul, Algebra.smul_def]
    apply TwoSidedIdeal.mul_mem_left
    obtain ⟨r, q₁, q₂, hrel⟩ := d_degreeNegOne_word k w.path (hw w hw')
    let a := relationDegreeZeroPoly k (PathPoly.ofPath q₁)
    let b := relationDegreeZeroPoly k (PathPoly.ofPath q₂)
    have hv : degreeNegOneBoundary k (term w) = a * relationDegreeZeroPoly k (aRelPoly k r) * b := by
      rw [show term w = ⟨PathAlg.ofWord w, PathAlg.single_mem_grading (hw w hw') 1⟩ from
        dite_eq_left hw']
      apply Subtype.ext
      change (relationDGA k).toDGA.d (PathAlg.ofWord w) = _
      refine hrel.trans ?_
      change _ = relationOrdinaryPoly k (PathPoly.ofPath q₁) *
        relationOrdinaryPoly k (aRelPoly k r) * relationOrdinaryPoly k (PathPoly.ofPath q₂)
      simp [PathPoly.ofPath]
      rfl
    rw [hv]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span ⟨r, rfl⟩))
  · rw [displayedRelationIdeal, TwoSidedIdeal.span_le]
    rintro _ ⟨r, rfl⟩
    apply (mem_relationBoundaries_iff k _).mpr
    exact ⟨PathAlg.gen (Q := relationGradedQuiver) (Sum.inr r),
      PathAlg.gen_mem_grading (Q := relationGradedQuiver) (Sum.inr r), (relationDGA k).d_gen (Sum.inr r)⟩

end GorensteinSymmetry.Part23
