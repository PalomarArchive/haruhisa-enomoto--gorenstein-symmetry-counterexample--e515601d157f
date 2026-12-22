module

public import GorensteinSymmetry.Part23.ComparisonCone
public import GorensteinSymmetry.Part23.ProjectiveComplexSplitting
public import GorensteinSymmetry.Part23.RelationProjectiveComparison
public import GorensteinSymmetry.Part23.ReducedVertexHomology

/-! # The comparison cone for the reduced relation diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

universe u

variable (k : Type u) [Field k]

instance VertexIdempotents.elemProj_projective {A : Type u} [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) (a b : Part1.Vertex) : Module.Projective (EnvAlg k A) (E.elemProj a b) := by
  let p : EnvAlg k A →ₗ[EnvAlg k A] E.elemProj a b :=
    (LinearMap.mulRight (EnvAlg k A) (E.ePair a b)).codRestrict _ (fun x ↦ by
      change x * E.ePair a b * E.ePair a b = x * E.ePair a b
      rw [mul_assoc, E.ePair_mul_self])
  refine Module.Projective.of_split (E.elemProj a b).subtype p (LinearMap.ext fun x ↦ ?_)
  exact Subtype.ext x.2

/-- The ordinary arrow differential on projective bimodules. -/
abbrev relationProjectiveArrowD := relationProjectiveD k (relationDiagLabels k) (-1) 0 (by decide)

/-- The ordinary relation differential on projective bimodules. -/
abbrev relationProjectiveRelationD := relationProjectiveD k (relationDiagLabels k) (-2) (-1) (by decide)

/-- The substituted arrow differential on projective bimodules. -/
abbrev relationProjectiveGammaArrowD := relationProjectiveD k (relationGammaLabels k) (-1) 0 (by decide)

/-- The substituted relation differential on projective bimodules. -/
abbrev relationProjectiveGammaRelationD := relationProjectiveD k (relationGammaLabels k) (-2) (-1) (by decide)

private theorem projArrowD_eval (x : (cellRightModule (relationDGA k) (relationReducedRep k)
    (relationReducedRep k)).grading (-1)) :
    relationProjectiveArrowD k ((relationDiagLabels k).equiv (-1) x) =
      (relationDiagLabels k).equiv 0 (relationReducedArrowD k x) :=
  relationProjectiveD_apply k (relationDiagLabels k) (-1) 0 (by decide) x

private theorem projRelationD_eval (x : (cellRightModule (relationDGA k) (relationReducedRep k)
    (relationReducedRep k)).grading (-2)) :
    relationProjectiveRelationD k ((relationDiagLabels k).equiv (-2) x) =
      (relationDiagLabels k).equiv (-1) (relationReducedRelationD k x) :=
  relationProjectiveD_apply k (relationDiagLabels k) (-2) (-1) (by decide) x

private theorem projGammaArrowD_eval (x : (cellRightModule (relationDGA k) (relationGammaRep k)
    (relationGammaRep k)).grading (-1)) :
    relationProjectiveGammaArrowD k ((relationGammaLabels k).equiv (-1) x) =
      (relationGammaLabels k).equiv 0 (relationGammaArrowD k x) :=
  relationProjectiveD_apply k (relationGammaLabels k) (-1) 0 (by decide) x

private theorem projGammaRelationD_eval (x : (cellRightModule (relationDGA k) (relationGammaRep k)
    (relationGammaRep k)).grading (-2)) :
    relationProjectiveGammaRelationD k ((relationGammaLabels k).equiv (-2) x) =
      (relationGammaLabels k).equiv (-1) (relationGammaRelationD k x) :=
  relationProjectiveD_apply k (relationGammaLabels k) (-2) (-1) (by decide) x

abbrev relationProjectiveConeD₁ := comparisonConeD₁ (relationProjectiveArrowD k) (relationProjectiveMap k 0)
abbrev relationProjectiveConeD₂ := comparisonConeD₂ (relationProjectiveGammaArrowD k)
  (relationProjectiveRelationD k) (relationProjectiveMap k (-1))
abbrev relationProjectiveConeD₃ := comparisonConeD₃ (relationProjectiveGammaRelationD k) (relationProjectiveMap k (-2))

private theorem relationProjectiveD_comp_D {R₁ R₂ : MatrixRep (relationDGA k)
    (DifferentialGradedAlgebra.degreeZero k (RelationH0 k))}
    (L : ReducedCellLabels k (relationVertexIdempotents k) R₁ R₂) (x : _) :
    relationProjectiveD k L (-1) 0 (by decide) (relationProjectiveD k L (-2) (-1) (by decide) x) = 0 := by
  obtain ⟨z, rfl⟩ := (L.equiv (-2)).surjective x
  rw [relationProjectiveD_apply, relationProjectiveD_apply, ← map_zero (L.equiv 0)]
  apply congrArg (L.equiv 0)
  apply Subtype.ext
  exact LinearMap.congr_fun (cellTotalD_sq R₁ R₂) z.1

private theorem relationProjectiveD_comm (n m : ℤ) (hn : n + 1 = m) (x : _) :
    relationProjectiveD k (relationDiagLabels k) n m hn (relationProjectiveMap k n x) =
      relationProjectiveMap k m (relationProjectiveD k (relationGammaLabels k) n m hn x) := by
  obtain ⟨z, rfl⟩ := ((relationGammaLabels k).equiv n).surjective x
  rw [relationProjectiveMap_apply, relationProjectiveD_apply, relationProjectiveD_apply, relationProjectiveMap_apply]
  apply congrArg ((relationDiagLabels k).equiv m)
  apply Subtype.ext
  exact ((relationMatrixSubst k).diagComparisonLin_cellTotalD (relationQuotHom k) (relationQuotHom k) z.1).symm

/-- Surjectivity at the bottom of the projective comparison cone. -/
theorem relationProjectiveConeD₁_surjective : Function.Surjective (relationProjectiveConeD₁ k) := by
  apply comparisonConeD₁_surjective
  intro y
  obtain ⟨u, rfl⟩ := ((relationDiagLabels k).equiv 0).surjective y
  obtain ⟨x, z, hz⟩ := relationReducedVertexHomology_lift k u
  refine ⟨(relationGammaLabels k).equiv 0 x, (relationDiagLabels k).equiv (-1) z, ?_⟩
  rw [projArrowD_eval, relationProjectiveMap_apply, ← map_add]
  exact congrArg ((relationDiagLabels k).equiv 0) hz

/-- Exactness at the first positive term of the comparison cone. -/
theorem relationProjectiveCone_exact₁ : Function.Exact (relationProjectiveConeD₂ k) (relationProjectiveConeD₁ k) := by
  apply comparisonCone_exact₁ (relationProjectiveGammaArrowD k) (relationProjectiveArrowD k)
    (relationProjectiveRelationD k) (relationProjectiveMap k 0) (relationProjectiveMap k (-1))
    (relationProjectiveD_comp_D k (relationDiagLabels k))
    (relationProjectiveD_comm k (-1) 0 (by decide))
  · intro x hx
    obtain ⟨u, rfl⟩ := ((relationGammaLabels k).equiv 0).surjective x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨v, rfl⟩ := ((relationDiagLabels k).equiv (-1)).surjective y
    rw [projArrowD_eval, relationProjectiveMap_apply] at hy
    obtain ⟨z, hz⟩ := relationReducedVertexHomology_reflects_boundary k u
      ⟨v, ((relationDiagLabels k).equiv 0).injective hy⟩
    refine ⟨(relationGammaLabels k).equiv (-1) z, ?_⟩
    rw [projGammaArrowD_eval]
    exact congrArg ((relationGammaLabels k).equiv 0) hz
  · intro y hy
    obtain ⟨v, rfl⟩ := ((relationDiagLabels k).equiv (-1)).surjective y
    rw [projArrowD_eval, ← map_zero ((relationDiagLabels k).equiv 0)] at hy
    obtain ⟨x, hx, z, hz⟩ := relationReducedArrowHomology_lift k v (((relationDiagLabels k).equiv 0).injective hy)
    refine ⟨(relationGammaLabels k).equiv (-1) x, ?_, (relationDiagLabels k).equiv (-2) z, ?_⟩
    · rw [projGammaArrowD_eval]
      exact (congrArg ((relationGammaLabels k).equiv 0) hx).trans (map_zero _)
    · rw [projRelationD_eval, relationProjectiveMap_apply, ← map_add]
      exact congrArg ((relationDiagLabels k).equiv (-1)) hz

/-- Exactness at the relation and substituted arrow term of the comparison cone. -/
theorem relationProjectiveCone_exact₂ : Function.Exact (relationProjectiveConeD₃ k) (relationProjectiveConeD₂ k) := by
  apply comparisonCone_exact₂ (relationProjectiveGammaArrowD k) (relationProjectiveGammaRelationD k)
    (relationProjectiveRelationD k) (relationProjectiveMap k (-1)) (relationProjectiveMap k (-2))
    (relationProjectiveD_comp_D k (relationGammaLabels k))
    (relationProjectiveD_comm k (-2) (-1) (by decide))
  · intro x hx h
    obtain ⟨u, rfl⟩ := ((relationGammaLabels k).equiv (-1)).surjective x
    obtain ⟨y, hy⟩ := h
    obtain ⟨v, rfl⟩ := ((relationDiagLabels k).equiv (-2)).surjective y
    rw [projGammaArrowD_eval, ← map_zero ((relationGammaLabels k).equiv 0)] at hx
    rw [projRelationD_eval, relationProjectiveMap_apply] at hy
    obtain ⟨z, hz⟩ := relationReducedArrowHomology_reflects_boundary k u
      (((relationGammaLabels k).equiv 0).injective hx) ⟨v, ((relationDiagLabels k).equiv (-1)).injective hy⟩
    refine ⟨(relationGammaLabels k).equiv (-2) z, ?_⟩
    rw [projGammaRelationD_eval]
    exact congrArg ((relationGammaLabels k).equiv (-1)) hz
  · intro y hy
    obtain ⟨v, rfl⟩ := ((relationDiagLabels k).equiv (-2)).surjective y
    rw [projRelationD_eval, ← map_zero ((relationDiagLabels k).equiv (-1))] at hy
    have hv := ((relationDiagLabels k).equiv (-1)).injective hy
    obtain ⟨x, hx⟩ := relationReducedRelationCycleMap_surjective k ⟨v, LinearMap.mem_ker.mpr hv⟩
    refine ⟨(relationGammaLabels k).equiv (-2) x.1, ?_, ?_⟩
    · rw [projGammaRelationD_eval]
      exact (congrArg ((relationGammaLabels k).equiv (-1)) (LinearMap.mem_ker.mp x.2)).trans (map_zero _)
    · rw [relationProjectiveMap_apply]
      exact congrArg ((relationDiagLabels k).equiv (-2))
        ((relationReducedRelationCycleMap_val k x).symm.trans (congrArg Subtype.val hx))

/-- The discrepancy is the highest homology of the projective comparison cone. -/
abbrev relationProjectiveDiscrepancy := LinearMap.ker (relationProjectiveConeD₃ k)

/-- The discrepancy is a direct summand of the substituted relation term. -/
theorem relationProjectiveDiscrepancy_split :
    ∃ p : _ →ₗ[EnvAlg k (RelationH0 k)] relationProjectiveDiscrepancy k,
      ∀ x : relationProjectiveDiscrepancy k, p x.1 = x :=
  (splitTopOfProjectiveComplex (relationProjectiveConeD₁ k) (relationProjectiveConeD₂ k)
    (relationProjectiveConeD₃ k) (relationProjectiveConeD₁_surjective k)
    (relationProjectiveCone_exact₁ k) (relationProjectiveCone_exact₂ k)).1

instance : Module.Projective (EnvAlg k (RelationH0 k)) (relationProjectiveDiscrepancy k) := by
  obtain ⟨p, hp⟩ := relationProjectiveDiscrepancy_split k
  exact Module.Projective.of_split (relationProjectiveDiscrepancy k).subtype p (LinearMap.ext hp)

/-- Ordinary and substituted relation cycles, as bimodules. -/
abbrev relationProjectiveCycles := LinearMap.ker (relationProjectiveRelationD k)
abbrev relationProjectiveGammaCycles := LinearMap.ker (relationProjectiveGammaRelationD k)

/-- The reduced comparison restricted to relation cycles. -/
@[expose] def relationProjectiveCycleMap : relationProjectiveGammaCycles k →ₗ[EnvAlg k (RelationH0 k)]
    relationProjectiveCycles k :=
  ((relationProjectiveMap k (-2)).comp (relationProjectiveGammaCycles k).subtype).codRestrict _ (fun x ↦ by
    change relationProjectiveRelationD k (relationProjectiveMap k (-2) x.1) = 0
    rw [relationProjectiveD_comm k (-2) (-1) (by decide), LinearMap.mem_ker.mp x.2, map_zero])

theorem relationProjectiveCycleMap_surjective : Function.Surjective (relationProjectiveCycleMap k) := by
  intro y
  have hy : relationProjectiveConeD₂ k (y.1, 0) = 0 := by
    change (relationProjectiveRelationD k y.1 + relationProjectiveMap k (-1) 0,
      -relationProjectiveGammaArrowD k 0) = (0, 0)
    rw [LinearMap.mem_ker.mp y.2, map_zero, map_zero, neg_zero, add_zero]
  obtain ⟨x, hx⟩ := (relationProjectiveCone_exact₂ k (y.1, 0)).mp hy
  have hx₁ : relationProjectiveMap k (-2) x = y.1 := congrArg Prod.fst hx
  have hx₂ : -relationProjectiveGammaRelationD k x = 0 := congrArg Prod.snd hx
  exact ⟨⟨x, LinearMap.mem_ker.mpr (neg_eq_zero.mp hx₂)⟩, Subtype.ext hx₁⟩

/-- The discrepancy embeds in the substituted relation cycles. -/
@[expose] def relationProjectiveDiscrepancyIncl : relationProjectiveDiscrepancy k →ₗ[EnvAlg k (RelationH0 k)]
    relationProjectiveGammaCycles k :=
  (relationProjectiveDiscrepancy k).subtype.codRestrict _ (fun x ↦ by
    have hx : -relationProjectiveGammaRelationD k x.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp x.2)
    exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hx))

theorem relationProjectiveDiscrepancy_exact :
    Function.Exact (relationProjectiveDiscrepancyIncl k) (relationProjectiveCycleMap k) := by
  intro x
  constructor
  · intro h
    have hx₁ : relationProjectiveMap k (-2) x.1 = 0 := congrArg Subtype.val h
    have hx₂ := LinearMap.mem_ker.mp x.2
    have hx : x.1 ∈ relationProjectiveDiscrepancy k := LinearMap.mem_ker.mpr
      (Prod.ext hx₁ (by change -relationProjectiveGammaRelationD k x.1 = 0; rw [hx₂, neg_zero]))
    exact ⟨⟨x.1, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact congrArg Prod.fst (LinearMap.mem_ker.mp y.2)

/-- The split relation comparison is projection to the ordinary cycles. -/
theorem relationProjectiveCycleMap_split :
    ∃ e : relationProjectiveGammaCycles k ≃ₗ[EnvAlg k (RelationH0 k)]
      relationProjectiveDiscrepancy k × relationProjectiveCycles k,
      ∀ x, (e x).2 = relationProjectiveCycleMap k x := by
  obtain ⟨p, hp⟩ := relationProjectiveDiscrepancy_split k
  let r := p.comp (relationProjectiveGammaCycles k).subtype
  let i := relationProjectiveDiscrepancyIncl k
  let m := relationProjectiveCycleMap k
  let f := r.prod m
  have hi (x : relationProjectiveDiscrepancy k) : r (i x) = x := hp x
  have hm (x : relationProjectiveDiscrepancy k) : m (i x) = 0 :=
    (relationProjectiveDiscrepancy_exact k (i x)).mpr ⟨x, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hx : f (x - y) = 0 := (map_sub f x y).trans (sub_eq_zero.mpr hxy)
      have h₁ : r (x - y) = 0 := congrArg Prod.fst hx
      have h₂ : m (x - y) = 0 := congrArg Prod.snd hx
      obtain ⟨z, hz⟩ := (relationProjectiveDiscrepancy_exact k (x - y)).mp h₂
      rw [← hz] at h₁
      rw [hi] at h₁
      exact sub_eq_zero.mp (hz.symm.trans ((congrArg i h₁).trans (map_zero i)))
    · rintro ⟨x, y⟩
      obtain ⟨z, hz⟩ := relationProjectiveCycleMap_surjective k y
      refine ⟨i x + z - i (r z), Prod.ext ?_ ?_⟩
      · change r (i x + z - i (r z)) = x
        exact (map_sub r (i x + z) (i (r z))).trans (by
          rw [map_add r (i x) z, hi, hi]
          exact add_sub_cancel_right x (r z))
      · change m (i x + z - i (r z)) = y
        exact (map_sub m (i x + z) (i (r z))).trans (by
          rw [map_add m (i x) z, hm, hm, zero_add]
          exact (sub_zero (m z)).trans hz)
  exact ⟨LinearEquiv.ofBijective f hf, fun _ ↦ rfl⟩

/-- The alternating-sum equivalence of projective terms for the discrepancy. -/
theorem relationProjectiveDiscrepancy_stableEquiv :
    Nonempty ((ProjBimod (relationVertexIdempotents k) (relationGammaSpec k (-2)) ×
      (ProjBimod (relationVertexIdempotents k) (relationDiagSpec k (-1)) ×
        ProjBimod (relationVertexIdempotents k) (relationGammaSpec k 0))) ≃ₗ[EnvAlg k (RelationH0 k)]
      ((relationProjectiveDiscrepancy k ×
        (ProjBimod (relationVertexIdempotents k) (relationDiagSpec k (-2)) ×
          ProjBimod (relationVertexIdempotents k) (relationGammaSpec k (-1)))) ×
        ProjBimod (relationVertexIdempotents k) (relationDiagSpec k 0))) :=
  (splitTopOfProjectiveComplex (relationProjectiveConeD₁ k) (relationProjectiveConeD₂ k)
    (relationProjectiveConeD₃ k) (relationProjectiveConeD₁_surjective k)
    (relationProjectiveCone_exact₁ k) (relationProjectiveCone_exact₂ k)).2

end GorensteinSymmetry.Part23
