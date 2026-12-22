module

public import GorensteinSymmetry.Part23.RelationCohomology
public import GorensteinSymmetry.Part23.RelationSubstitution
public import GorensteinSymmetry.Part23.ProjectiveSubstitution

/-! # Substitution on the ordinary relation quotient -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

private abbrev Z := degZeroSubalgebra (relationDGA k).toDGA

private abbrev π : Z k →ₐ[k] RelationH0 k :=
  H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))

private abbrev R := (relationMatrixSubst k).toMatrixRep

/-- Evaluate a degree-zero path polynomial at a matrix entry, before taking its
cohomology class. -/
private def matrixEntryZero (v w : Vertex) (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    Z k →ₗ[k] Z k where
  toFun x := ⟨(R k).evalEntry v w α β x.1, (R k).evalEntry_mem v w α β x.2⟩
  map_add' x y := Subtype.ext (map_add ((R k).evalEntry v w α β) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul ((R k).evalEntry v w α β) c x.1)

private theorem matrixEntryZero_boundary
    (v w : Vertex) (α : RelationCopyIdx v) (β : RelationCopyIdx w) {a : Z k}
    (ha : π k a = 0) : π k (matrixEntryZero k v w α β a) = 0 := by
  obtain ⟨x, hx, hdx⟩ := (H0Alg.mkAlgHom_eq_zero_iff _ _ _).mp ha
  apply (H0Alg.mkAlgHom_eq_zero_iff _ _ _).mpr
  refine ⟨(R k).evalEntry v w α β x, (R k).evalEntry_mem v w α β hx, ?_⟩
  change (relationDGA k).toDGA.d ((R k).evalEntry v w α β x) = (R k).evalEntry v w α β a.1
  exact ((R k).evalEntry_d v w α β x).trans (congrArg ((R k).evalEntry v w α β) hdx)

private def matrixEntryQuot (v w : Vertex) (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    RelationH0 k → RelationH0 k :=
  Quotient.lift (fun a ↦ π k (matrixEntryZero k v w α β a)) fun a b hab ↦ by
    have hπ : π k a = π k b := Quotient.sound hab
    have hsub : π k (a - b) = 0 := by rw [map_sub, hπ, sub_self]
    have h := matrixEntryZero_boundary k v w α β hsub
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h

/-- The matrix entry of the induced map on the ordinary quotient. -/
def relationH0Entry (v w : Vertex) (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    RelationH0 k →ₗ[k] RelationH0 k where
  toFun := matrixEntryQuot k v w α β
  map_add' a b := by
    obtain ⟨a, rfl⟩ := H0Alg.mkAlgHom_surjective _ _ a
    obtain ⟨b, rfl⟩ := H0Alg.mkAlgHom_surjective _ _ b
    change matrixEntryQuot k v w α β (π k a + π k b) = _
    rw [← map_add]
    change π k (matrixEntryZero k v w α β (a + b)) =
      π k (matrixEntryZero k v w α β a) + π k (matrixEntryZero k v w α β b)
    rw [map_add, map_add]
  map_smul' c a := by
    obtain ⟨a, rfl⟩ := H0Alg.mkAlgHom_surjective _ _ a
    change matrixEntryQuot k v w α β (c • π k a) = _
    rw [← map_smul]
    change π k (matrixEntryZero k v w α β (c • a)) = c • π k (matrixEntryZero k v w α β a)
    rw [map_smul, map_smul]

set_option maxHeartbeats 1000000 in
theorem relationH0Entry_mul
    (v w : Vertex) (α : RelationCopyIdx v) (β : RelationCopyIdx w) (x y : RelationH0 k) :
    relationH0Entry k v w α β (x * y) =
      ∑ i : Vertex, ∑ γ : RelationCopyIdx i, relationH0Entry k v i α γ x * relationH0Entry k i w γ β y := by
  obtain ⟨a, rfl⟩ := H0Alg.mkAlgHom_surjective _ _ x
  obtain ⟨b, rfl⟩ := H0Alg.mkAlgHom_surjective _ _ y
  rw [← map_mul]
  change π k (matrixEntryZero k v w α β (a * b)) = ∑ i : Vertex, ∑ γ : RelationCopyIdx i,
    π k (matrixEntryZero k v i α γ a) * π k (matrixEntryZero k i w γ β b)
  simp_rw [← map_mul (π k), ← map_sum (π k)]
  apply congrArg (π k)
  apply Subtype.ext
  change _ = (degZeroSubalgebra (relationDGA k).toDGA).val
    (∑ i : Vertex, ∑ γ : RelationCopyIdx i, matrixEntryZero k v i α γ a * matrixEntryZero k i w γ β b)
  simp_rw [map_sum (degZeroSubalgebra (relationDGA k).toDGA).val,
    map_mul (degZeroSubalgebra (relationDGA k).toDGA).val]
  change (R k).evalEntry v w α β (a.1 * b.1) =
    ∑ i : Vertex, ∑ γ : RelationCopyIdx i, (R k).evalEntry v i α γ a.1 * (R k).evalEntry i w γ β b.1
  exact (R k).evalEntry_mul v w α β a.1 b.1

theorem relationH0Entry_poly {v w : Vertex} (α : RelationCopyIdx v) (β : RelationCopyIdx w)
    (p : PathPoly k m₀ v w) :
    relationH0Entry k v w α β (relationH0Poly k p) =
      relationH0Poly k (substPoly k p α.1 β.1 (relationCoord v α) (relationCoord w β)) := by
  change π k (matrixEntryZero k v w α β (relationDegreeZeroPoly k p)) = _
  apply congrArg (π k)
  apply Subtype.ext
  exact relationEvalEntry_ordinaryPoly k p α β

/-- The vertex idempotents of the ordinary relation quotient. -/
@[expose] def relationVertexIdempotents : VertexIdempotents k (RelationH0 k) where
  e := relationVertex k
  mul_e v w := by
    by_cases h : v = w
    · subst w
      rw [ite_eq_left rfl]
      exact relationVertex_sq k v
    · rw [ite_eq_right h]
      exact relationVertex_orthogonal k h
  sum_e := relationVertex_sum k

@[simp]
theorem relationVertexIdempotents_e (v : Vertex) :
    (relationVertexIdempotents k).e v = relationVertex k v := rfl

private def relationFullCopyEquiv : (Σ v : Vertex, RelationCopyIdx v) ≃ FullCoord m₀ :=
  Equiv.sigmaCongrRight relationCopyEquiv

private abbrev copyOf (c : FullCoord m₀) : RelationCopyIdx c.1 :=
  (relationCopyEquiv c.1).symm c.2

/-- The ordinary matrix substitution of Part 3 on the quotient algebra. -/
def relationOrdinarySubst : MatrixSubst (relationVertexIdempotents k) m₀ where
  F :=
    { toFun := fun a c d ↦ relationH0Entry k c.1 d.1 (copyOf c) (copyOf d) a
      map_add' := by intro a b; ext c d; exact map_add (relationH0Entry k _ _ _ _) a b
      map_smul' := by intro t a; ext c d; exact map_smul (relationH0Entry k _ _ _ _) t a }
  F_mul a b := by
    ext c d
    rw [Matrix.mul_apply]
    change relationH0Entry k c.1 d.1 (copyOf c) (copyOf d) (a * b) =
      ∑ f : FullCoord m₀, relationH0Entry k c.1 f.1 (copyOf c) (copyOf f) a *
        relationH0Entry k f.1 d.1 (copyOf f) (copyOf d) b
    rw [relationH0Entry_mul]
    let f (e : Σ i : Vertex, RelationCopyIdx i) :=
      relationH0Entry k c.1 e.1 (copyOf c) e.2 a * relationH0Entry k e.1 d.1 e.2 (copyOf d) b
    refine (Fintype.sum_sigma f).symm.trans ?_
    refine Fintype.sum_equiv relationFullCopyEquiv f _ ?_
    rintro ⟨i, γ⟩
    change relationH0Entry k c.1 i (copyOf c) γ a * relationH0Entry k i d.1 γ (copyOf d) b =
      relationH0Entry k c.1 i (copyOf c) ((relationCopyEquiv i).symm (relationCopyEquiv i γ)) a *
        relationH0Entry k i d.1 ((relationCopyEquiv i).symm (relationCopyEquiv i γ)) (copyOf d) b
    rw [Equiv.symm_apply_apply]
  F_e v := by
    ext c d
    change π k (matrixEntryZero k c.1 d.1 (copyOf c) (copyOf d)
      (relationDegreeZeroPoly k (PathPoly.one v))) = diagE (relationVertexIdempotents k) m₀ v c d
    have he : (relationDegreeZeroPoly k (PathPoly.one v)).1 =
        PathAlg.e (Q := relationGradedQuiver) v := by
      change relationOrdinaryPoly k (PathPoly.one v) = _
      simp [PathPoly.one, relationOrdinaryPath, PathAlg.ofPath, PathAlg.e, PathWord.nilWord]
    rcases c with ⟨w, c⟩
    rcases d with ⟨z, d⟩
    by_cases hw : v = w
    · subst w
      by_cases hz : v = z
      · subst z
        by_cases hc : c = d
        · subst d
          have h : matrixEntryZero k v v (copyOf ⟨v, c⟩) (copyOf ⟨v, c⟩)
              (relationDegreeZeroPoly k (PathPoly.one v)) = relationDegreeZeroPoly k (PathPoly.one c.1) := by
            apply Subtype.ext
            change (R k).evalEntry v v _ _ _ = _
            rw [he]
            refine ((R k).evalEntry_e_same v _ _).trans ?_
            split
            · change PathAlg.e (Q := relationGradedQuiver) c.1 = _
              simp [relationDegreeZeroPoly, PathPoly.one, relationOrdinaryPath, PathAlg.ofPath,
                PathAlg.e, PathWord.nilWord]
            · contradiction
          rw [h]
          simp [diagE, relationVertexIdempotents, relationVertex, relationH0Poly]
        · have hn : copyOf ⟨v, c⟩ ≠ copyOf ⟨v, d⟩ := (relationCopyEquiv v).symm.injective.ne hc
          have h : matrixEntryZero k v v (copyOf ⟨v, c⟩) (copyOf ⟨v, d⟩)
              (relationDegreeZeroPoly k (PathPoly.one v)) = 0 := by
            apply Subtype.ext
            change (R k).evalEntry v v _ _ _ = 0
            rw [he]
            exact ((R k).evalEntry_e_same v _ _).trans (ite_eq_right hn)
          rw [h, map_zero]
          simp [diagE, hc]
      · have h : matrixEntryZero k v z (copyOf ⟨v, c⟩) (copyOf ⟨z, d⟩)
            (relationDegreeZeroPoly k (PathPoly.one v)) = 0 := by
          apply Subtype.ext
          change (R k).evalEntry v z _ _ _ = 0
          rw [he]
          exact ((R k).evalEntry_e v z v _ _).trans (by simp [hz])
        rw [h, map_zero]
        simp [diagE, hz]
    · have h : matrixEntryZero k w z (copyOf ⟨w, c⟩) (copyOf ⟨z, d⟩)
          (relationDegreeZeroPoly k (PathPoly.one v)) = 0 := by
        apply Subtype.ext
        change (R k).evalEntry w z _ _ _ = 0
        rw [he]
        exact ((R k).evalEntry_e w z v _ _).trans (by simp [hw])
      rw [h, map_zero]
      simp [diagE, Ne.symm hw]

private def pathMatEntry {v w : Vertex} (P : PathMat k m₀ v w) (c d : FullCoord m₀) :
    RelationH0 k :=
  if hc : c.1 = v then
    if hd : d.1 = w then relationH0Poly k (P c.2.1 d.2.1 (hc ▸ c.2.2) (hd ▸ d.2.2))
    else 0
  else 0

/-- Embed a matrix of ordinary paths into the full matrix over their quotient. -/
def relationPathMat {v w : Vertex} :
    PathMat k m₀ v w →ₗ[k] Matrix (FullCoord m₀) (FullCoord m₀) (RelationH0 k) where
  toFun P := Matrix.of (pathMatEntry k P)
  map_add' P Q := by
    ext c d
    change pathMatEntry k (P + Q) c d = pathMatEntry k P c d + pathMatEntry k Q c d
    unfold pathMatEntry
    split_ifs <;> simp [map_add]
  map_smul' t P := by
    ext c d
    change pathMatEntry k (t • P) c d = t • pathMatEntry k P c d
    unfold pathMatEntry
    split_ifs <;> simp [map_smul]

theorem relationPathMat_inside {v w : Vertex} (P : PathMat k m₀ v w)
    (i j : Vertex) (a : CoordIdx m₀ v i) (b : CoordIdx m₀ w j) :
    relationPathMat k P ⟨v, i, a⟩ ⟨w, j, b⟩ = relationH0Poly k (P i j a b) := by
  change pathMatEntry k P ⟨v, i, a⟩ ⟨w, j, b⟩ = _
  simp [pathMatEntry]

theorem relationPathMat_outside {v w : Vertex} (P : PathMat k m₀ v w) (c d : FullCoord m₀)
    (h : c.1 ≠ v ∨ d.1 ≠ w) : relationPathMat k P c d = 0 := by
  change pathMatEntry k P c d = 0
  rcases h with h | h <;> simp [pathMatEntry, h]

private theorem relationCoord_copyOf (v i : Vertex) (a : CoordIdx m₀ v i) :
    relationCoord v (copyOf ⟨v, i, a⟩) = a := by
  exact (@Fintype.equivFin (CoordIdx m₀ v i) (instFintypeCoordIdx m₀ v i)).symm_apply_apply a

/-- Evaluation of an ordinary polynomial commutes with the substitution and
projection of each matrix entry. -/
theorem relationOrdinarySubst_poly {v w : Vertex} (p : PathPoly k m₀ v w) :
    (relationOrdinarySubst k).F (relationH0Poly k p) = relationPathMat k (substPoly k p) := by
  ext c d
  rcases c with ⟨v', i, a⟩
  rcases d with ⟨w', j, b⟩
  by_cases hv : v' = v
  · subst v'
    by_cases hw : w' = w
    · subst w'
      rw [relationPathMat_inside]
      change relationH0Entry k v w (copyOf ⟨v, i, a⟩) (copyOf ⟨w, j, b⟩) (relationH0Poly k p) =
        relationH0Poly k (substPoly k p i j a b)
      rw [relationH0Entry_poly]
      change relationH0Poly k (substPoly k p i j
        (relationCoord v (copyOf ⟨v, i, a⟩)) (relationCoord w (copyOf ⟨w, j, b⟩))) = _
      rw [relationCoord_copyOf, relationCoord_copyOf]
    · have h := (relationOrdinarySubst k).F_mul_e (relationH0Poly k p) w
        (⟨v, i, a⟩ : FullCoord m₀) (⟨w', j, b⟩ : FullCoord m₀)
      change (relationOrdinarySubst k).F (relationH0Poly k p * relationVertex k w) ⟨v, i, a⟩ ⟨w', j, b⟩ =
        (if w' = w then _ else 0) at h
      rw [relationPath_mul_vertex, ite_eq_right hw] at h
      exact h.trans (relationPathMat_outside k _ _ _ (Or.inr hw)).symm
  · have h := (relationOrdinarySubst k).F_e_mul v (relationH0Poly k p)
      (⟨v', i, a⟩ : FullCoord m₀) (⟨w', j, b⟩ : FullCoord m₀)
    change (relationOrdinarySubst k).F (relationVertex k v * relationH0Poly k p) ⟨v', i, a⟩ ⟨w', j, b⟩ =
      (if v' = v then _ else 0) at h
    rw [relationVertex_mul_path, ite_eq_right hv] at h
    exact h.trans (relationPathMat_outside k _ _ _ (Or.inl hv)).symm

end GorensteinSymmetry.Part23
