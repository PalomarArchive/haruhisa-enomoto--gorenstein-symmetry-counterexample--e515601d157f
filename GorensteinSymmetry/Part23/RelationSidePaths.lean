module

public import GorensteinSymmetry.Part23.RelationPathPrescriptions

/-! # Left and right path prescriptions on the ordinary quotient -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- Sum the ordinary quotient classes of all components of a tuple of paths. -/
@[expose] def relationTupleVal : TuplePath k →ₗ[k] RelationH0 k where
  toFun f := ∑ i : Vertex, relationH0Poly k (f i)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

theorem relationTupleVal_apply (f : TuplePath k) :
    relationTupleVal k f = ∑ i : Vertex, relationH0Poly k (f i) := rfl

@[simp]
theorem relationTupleVal_single (w : Vertex) (p : PathPoly k m₀ .p w) :
    relationTupleVal k (TuplePath.single k w p) = relationH0Poly k p := by
  rw [relationTupleVal_apply, Finset.sum_eq_single w]
  · simp [TuplePath.single]
  · intro v _ hv
    simp [TuplePath.single, hv]
  · simp

theorem relationTupleVal_mul_vertex (f : TuplePath k) (w : Vertex) :
    relationTupleVal k f * relationVertex k w = relationH0Poly k (f w) := by
  rw [relationTupleVal_apply, Finset.sum_mul, Finset.sum_eq_single w]
  · exact relationPath_mul_vertex k _
  · intro v _ hv
    rw [← relationPath_mul_vertex k (f v), mul_assoc, relationVertex_orthogonal k hv, mul_zero]
  · simp

private theorem relationPhysPos_special (idx : Fin 22) (hi : idx ≠ spExch) (j : Vertex) :
    relationSpecialCoords.physPos j (idxAtC idx) = ⟨cVtx, j, .common (specialH idx)⟩ := by
  have hn : idxAtC idx ≠ relationSpecialCoords.exchIdx := fun h ↦ hi (idxAtC_injective h)
  rw [SpecialCoords.physPos, dite_eq_right (fun h ↦ hn h.2)]
  rfl

theorem relationPathMat_placeTuple (f : TuplePath k) (idx : Fin 22) (hi : idx ≠ spExch) :
    relationPathMat k (placeTuple k f idx) =
      placeAt (relationVertexIdempotents k) relationSpecialCoords (relationTupleVal k f) (idxAtC idx) := by
  ext ⟨v, i, a⟩ ⟨w, j, b⟩
  rw [placeAt, relationPhysPos_special idx hi j]
  by_cases hv : v = .p
  · subst v
    by_cases hw : w = cVtx
    · subst w
      refine (relationPathMat_inside k (placeTuple k f idx) i j a b).trans ?_
      by_cases hp : i = .p
      · subst i
        have ha : a = (CoordIdx.common () : CoordIdx m₀ .p .p) := by
          cases a with
          | common z => cases z; rfl
          | extra _ hn => exact (hn rfl).elim
        subst a
        by_cases hb : b = .common (specialH idx)
        · subst b
          have h : placeTuple k f idx .p j (.common ()) (.common (specialH idx)) = f j := by
            unfold placeTuple
            split
            · split
              · rfl
              · contradiction
            · contradiction
          refine (congrArg (relationH0Poly k) h).trans ?_
          simp [pPos, relationTupleVal_mul_vertex]
        · have hneq : (⟨cVtx, j, b⟩ : FullCoord m₀) ≠ ⟨cVtx, j, .common (specialH idx)⟩ := by
            intro he
            exact hb (eq_of_heq ((Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp he).2)).2))
          have he : placeTuple k f idx .p j (.common ()) b = 0 := by
            unfold placeTuple
            split
            · split
              · contradiction
              · rfl
            · rfl
          refine (congrArg (relationH0Poly k) he).trans ?_
          simp [hneq]
      · have hneq : (⟨Vertex.p, i, a⟩ : FullCoord m₀) ≠ pPos m₀ .p := by
          intro he
          exact hp (congrArg (fun z : FullCoord m₀ ↦ z.2.1) he)
        have he : placeTuple k f idx i j a b = 0 := by simp [placeTuple, hp]
        simp [hneq, he]
    · rw [relationPathMat_outside k _ _ _ (Or.inr hw)]
      have hneq : (⟨w, j, b⟩ : FullCoord m₀) ≠ ⟨cVtx, j, .common (specialH idx)⟩ :=
        fun he ↦ hw (congrArg Sigma.fst he)
      simp [hneq]
  · rw [relationPathMat_outside k _ _ _ (Or.inl hv)]
    have hneq : (⟨v, i, a⟩ : FullCoord m₀) ≠ pPos m₀ .p :=
      fun he ↦ hv (congrArg Sigma.fst he)
    simp [hneq]

theorem relationPathMat_placePoly {w : Vertex} (p : PathPoly k m₀ .p w)
    (idx : Fin 22) (hi : idx ≠ spExch) :
    relationPathMat k (placePoly k p idx) =
      placeAt (relationVertexIdempotents k) relationSpecialCoords (relationH0Poly k p) (idxAtC idx) := by
  rw [placePoly, relationPathMat_placeTuple k _ _ hi, relationTupleVal_single]

/-- The ordinary quotient generators allowed as coefficients in a side path. -/
def RelationAllowed : Submodule k (RelationH0 k) :=
  Submodule.span k
    (Set.range (fun p : PathIdx × Vertex ↦ relationH0Poly k (Part1.gPath k p.1 p.2)) ∪
      Set.range (fun a : RelationArrowIdx ↦ relationH0Poly k (qPath k a.2.2)) ∪
      {relationH0Poly k (ePath k)})

theorem map_allowedTarget : (AllowedTarget k).map (relationTupleVal k) = RelationAllowed k := by
  rw [AllowedTarget, Submodule.map_span, RelationAllowed]
  congr 1
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    rcases hf with ⟨z, a, rfl⟩ | ⟨v, w, a, rfl⟩ | rfl
    · exact Or.inl (Or.inl ⟨(z, a), (relationTupleVal_single k _ _).symm⟩)
    · exact Or.inl (Or.inr ⟨⟨v, w, a⟩, (relationTupleVal_single k _ _).symm⟩)
    · exact Or.inr (relationTupleVal_single k _ _)
  · rintro ((⟨⟨z, a⟩, rfl⟩ | ⟨⟨v, w, a⟩, rfl⟩) | rfl)
    · exact ⟨_, Or.inl ⟨z, a, rfl⟩, relationTupleVal_single k _ _⟩
    · exact ⟨_, Or.inr (Or.inl ⟨v, w, a, rfl⟩), relationTupleVal_single k _ _⟩
    · exact ⟨_, Or.inr (Or.inr rfl), relationTupleVal_single k _ _⟩

theorem relationH0Poly_gPath (y : PathIdx) (a : Vertex) :
    relationH0Poly k (Part1.gPath k y a) =
      if h : a ≠ Vertex.p ∧ y = relationSpecialCoords.exchIdx then
        relationH0Poly k (fromPUnit k a h.1 a (.extra rfl h.1))
      else relationH0Poly k (fromPUnit k y.1.1 y.1.2 a (.common y.2)) := by
  unfold Part1.gPath
  by_cases h : a ≠ .p ∧ y = idxExch
  · have h' : a ≠ .p ∧ y = relationSpecialCoords.exchIdx := h
    rw [dite_eq_left h']
    exact congrArg
      (fun pa : Σ v : NonP, CoordIdx m₀ v.1 a ↦
        relationH0Poly k (fromPUnit k pa.1.1 pa.1.2 a pa.2))
      (physPair_of_exch h)
  · have h' : ¬(a ≠ .p ∧ y = relationSpecialCoords.exchIdx) := h
    rw [dite_eq_right h']
    exact congrArg
      (fun pa : Σ v : NonP, CoordIdx m₀ v.1 a ↦
        relationH0Poly k (fromPUnit k pa.1.1 pa.1.2 a pa.2))
      (physPair_of_not_exch h)

theorem relationH0Poly_ePath :
    relationH0Poly k (ePath k) =
      ∑ i : NonP, relationH0Poly k
        (fromPUnit k cVtx cVtx_ne_p i.1 (.common relationSpecialCoords.exchCoord)) := by
  rw [ePath, map_sum]
  rfl

/-- The allowable span in the form used by the block-elimination input. -/
theorem relationAllowed_eq :
    RelationAllowed k = Submodule.span k
      (Set.range (fun p : CoordIndex m₀ × Vertex ↦
          if h : p.2 ≠ Vertex.p ∧ p.1 = relationSpecialCoords.exchIdx then
            relationH0Poly k (fromPUnit k p.2 h.1 p.2 (.extra rfl h.1))
          else
            relationH0Poly k (fromPUnit k p.1.1.1 p.1.1.2 p.2 (.common p.1.2))) ∪
       Set.range (fun a : RelationArrowIdx ↦ relationH0Poly k (qPath k a.2.2)) ∪
       {∑ i : NonP, relationH0Poly k (fromPUnit k cVtx cVtx_ne_p i.1
          (.common relationSpecialCoords.exchCoord))}) := by
  unfold RelationAllowed
  simp_rw [relationH0Poly_gPath, relationH0Poly_ePath]

private theorem spD_ne_spExch (i : Fin 16) : spD i ≠ spExch := by
  intro h
  have hn := congrArg Fin.val h
  simp [spD, spExch] at hn

/-- Each side prescription holds for arbitrary allowable coefficients in the
ordinary quotient. -/
theorem relationExistsSidePath (side : Side) (a : k) (f : Fin 16 → RelationH0 k)
    (hf : ∀ d, f d ∈ RelationAllowed k) :
    ∃ l : RelationH0 k, relationVertex k .p * l * relationVertex k cVtx = l ∧
      (relationOrdinarySubst k).F l =
        placeAt (relationVertexIdempotents k) relationSpecialCoords l (idxAtC (spBSelf side)) +
        a • (placeAt (relationVertexIdempotents k) relationSpecialCoords (relationVertex k .p)
          (idxAtC (spSSelf side)) -
          placeAt (relationVertexIdempotents k) relationSpecialCoords (relationH0Poly k (ePath k))
            (idxAtC (spBOther side))) +
        ∑ d : Fin 16, placeAt (relationVertexIdempotents k) relationSpecialCoords (f d)
          (relationSpecialCoords.dIdx d) := by
  have hm (d : Fin 16) : f d ∈ (AllowedTarget k).map (relationTupleVal k) := by
    rw [map_allowedTarget]
    exact hf d
  choose F hF hFval using hm
  obtain ⟨p, hp⟩ := exists_side_path k side a (fun d ↦ ⟨F d, hF d⟩)
  refine ⟨relationH0Poly k p, relationH0Poly_corner k p, ?_⟩
  have hb : spBSelf side ≠ spExch := by cases side <;> decide
  have hc : spBOther side ≠ spExch := by cases side <;> decide
  have hs : spSSelf side ≠ spExch := by cases side <;> decide
  rw [relationOrdinarySubst_poly, hp, map_add, map_add, map_smul, map_sub,
    relationPathMat_placePoly k _ _ hb, relationPathMat_placePoly k _ _ hc,
    relationPathMat_placePoly k _ _ hs, map_sum]
  change _ + _ + _ = _ + _ + _
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [relationPathMat_placeTuple k _ _ (spD_ne_spExch d), hFval d]
  have hd : idxAtC (spD d) = relationSpecialCoords.dIdx d := by
    change idxAtC (spD d) = idxAtC ⟨d.val + 6, by omega⟩
    exact congrArg idxAtC (Fin.ext (Nat.add_comm _ _))
  rw [hd]

end GorensteinSymmetry.Part23
