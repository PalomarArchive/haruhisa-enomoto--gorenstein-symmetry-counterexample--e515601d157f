module

public import GorensteinSymmetry.Part1.RelationIdentities

/-! # Comparison on raw assignments and variations -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- The derivative of a substituted polynomial is obtained by evaluating
the old derivative in each entry of its path matrix. -/
theorem evalPolyDeriv_F'_variationFun (X Y : CRep k m₀) (η : CVariation k X Y)
    {v w : Vertex} (p : PathPoly k m₀ v w) (f : (F'_obj k X).X v)
    (j : Vertex) (β : CoordIdx m₀ w j) :
    evalPolyDeriv k (F'_obj k X).toCRep (F'_obj k Y).toCRep
      (F'_variationFun k X Y η) p f j β =
      ∑ i : Vertex, ∑ α : CoordIdx m₀ v i,
        evalPolyDeriv k X Y η (substPoly k p i j α β) (f i α) := by
  let Z := triangCRep k X Y η
  let Z' := triangCRep k (F'_obj k X).toCRep (F'_obj k Y).toCRep (F'_variationFun k X Y η)
  let e := F'_triangIso k X Y η
  let g : (F'_obj k Z).X v := fun i α ↦ (0, f i α)
  have h := LinearMap.congr_fun (e.toHom.comm_evalPoly p) g
  have h' := congrArg (fun x : Z'.X w ↦ x.1 j β) h
  change ((F'_obj k Z).toCRep.evalPoly p g j β).1 = (Z'.evalPoly p (0, f)).1 j β at h'
  have hsub : (F'_obj k Z).toCRep.evalPoly p = Z.evalMat (substPoly k p) :=
    F'_toCRep_evalPoly k Z p
  rw [hsub, show Z'.evalPoly p (0, f) = _ from
    triangCRep_evalPoly k (F'_obj k X).toCRep (F'_obj k Y).toCRep
      (F'_variationFun k X Y η) p (0, f)] at h'
  simp only [map_zero, zero_add] at h'
  rw [← h']
  let a (i : Vertex) (α : CoordIdx m₀ v i) : Y.X j × X.X j :=
    Z.evalPoly (substPoly k p i j α β) (0, f i α)
  change (∑ i : Vertex, ∑ α : CoordIdx m₀ v i, a i α).1 = _
  rw [Prod.fst_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Prod.fst_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change ((triangCRep k X Y η).evalPoly (substPoly k p i j α β) (0, f i α)).1 = _
  rw [triangCRep_evalPoly]
  simp

private theorem evalRelPoly_variation (X Y : CRep k m₀) (η : CVariation k X Y)
    {v w : Vertex} (p : RelPoly k v w) :
    evalRelPoly k (varToRelAssign k η) p = evalPolyDeriv k X Y η (relDiff k p) := by
  classical
  unfold evalRelPoly relDiff
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, evalPolyDeriv_poly_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases r with ⟨r, rfl, rfl⟩
  exact (evalPolyDeriv_poly_smul k X Y η _ _).symm

/-- Substitution of relation assignments carries the derivative of an old
arrow variation to the derivative of its substituted variation. -/
theorem substRelPullback_variation (X Y : CRep k m₀) (η : CVariation k X Y) :
    substRelPullback k X Y (varToRelAssign k η) = varToRelAssign k (F'_variationFun k X Y η) := by
  funext r
  apply LinearMap.ext
  intro f
  funext j β
  change (∑ i : Vertex, ∑ α : CoordIdx m₀ r.src i,
    evalRelPoly k (varToRelAssign k η) (substRel k r i j α β) (f i α)) = _
  rw [varToRelAssign, evalPolyDeriv_F'_variationFun]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [evalRelPoly_variation, substRel_compat_diff]

/-- The coboundary of a vertex map has zero derivative on every relation. -/
theorem varToRelAssign_coboundary {X Y : ARep k} (φ : CVertexMap k X.toCRep Y.toCRep) :
    varToRelAssign k (CVertexMap.coboundary k φ) = 0 := by
  funext r
  rw [varToRelAssign, evalPolyDeriv_coboundary, X.evalPoly_aRelPoly k, Y.evalPoly_aRelPoly k]
  simp

/-- A structural cocycle after substitution comes from an old variation,
up to a vertex change. -/
theorem exists_variation_of_structuralCocycle {X Y : CRep k m₀}
    (ξ : CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep)
    (hc : (ξ : CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep) ∈
      A'Cocycle k (F'_obj k X) (F'_obj k Y)) :
    ∃ (η : CVariation k X Y) (φ : CVertexMap k (F'_obj k X).toCRep (F'_obj k Y).toCRep),
      @Eq (CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep)
        (F'_variationFun k X Y η) (Add.add (CVertexMap.coboundary k φ) ξ) := by
  let ξ' : A'Cocycle k (F'_obj k X) (F'_obj k Y) := ⟨ξ, hc⟩
  obtain ⟨a, ha⟩ := (F'_ext1Equiv k X Y).surjective (Submodule.Quotient.mk ξ')
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [F'_ext1Equiv_mk] at ha
  rw [Submodule.Quotient.eq] at ha
  obtain ⟨φ, hφ⟩ := ha
  let W := CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep
  let ζ : W := F'_variationFun k X Y η
  let δ : W := CVertexMap.coboundary k φ
  have hφ' : @Eq W δ (Sub.sub ζ ξ) := by
    have hval := congrArg Subtype.val hφ
    rw [Submodule.coe_sub] at hval
    funext v w a
    exact congrFun (congrFun (congrFun hval v) w) a
  have hshift : @Eq W ζ (Add.add δ ξ) := (eq_sub_iff_add_eq.mp hφ').symm
  exact ⟨η, φ, hshift⟩

/-- If a substituted relation assignment is an arrow variation, then the
original assignment is an arrow variation. -/
theorem exists_variation_of_substRelPullback {X Y : ARep k}
    (Φ : ARelAssign k X.toCRep Y.toCRep)
    (ξ : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (hξ : varToRelAssign k ξ = substRelPullback k X.toCRep Y.toCRep Φ) :
    ∃ η : CVariation k X.toCRep Y.toCRep, varToRelAssign k η = Φ := by
  have hc :
      (ξ : CVariation k (F'_obj k X.toCRep).toCRep (F'_obj k Y.toCRep).toCRep) ∈
        A'Cocycle k (F'_obj k X.toCRep) (F'_obj k Y.toCRep) := by
    intro r
    have hr := congrFun hξ (Sum.inl r)
    change evalPolyDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep ξ (structRelPoly k r) = _
      at hr ⊢
    rw [hr]
    apply LinearMap.ext
    intro f
    funext j β
    change ∑ i : Vertex, ∑ α : CoordIdx m₀ r.src i,
      evalRelPoly k Φ (substRel k (Sum.inl r) i j α β) (f i α) = 0
    simp [substRel, evalRelPoly]
  obtain ⟨η, φ, hshift⟩ := exists_variation_of_structuralCocycle k ξ hc
  refine ⟨η, substRelPullback_injective k X.toCRep Y.toCRep ?_⟩
  rw [substRelPullback_variation]
  rw [show @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep)
      (F'_variationFun k X.toCRep Y.toCRep η) (Add.add (CVertexMap.coboundary k φ) ξ) from hshift]
  refine (varToRelAssign_add k (CVertexMap.coboundary k φ) ξ).trans ?_
  have hd := varToRelAssign_coboundary k (X := F_obj k X) (Y := F_obj k Y) φ
  exact (congrArg (fun x : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep ↦
    x + varToRelAssign k ξ) hd).trans ((zero_add _).trans hξ)

/-- If a substituted variation annihilates all displayed relations,
then the original variation annihilates them. -/
theorem variation_zero_of_substituted_zero {X Y : CRep k m₀} (η : CVariation k X Y)
    (h : varToRelAssign k (F'_variationFun k X Y η) = 0) :
    varToRelAssign k η = 0 :=
  substRelPullback_injective k X Y (by rw [substRelPullback_variation, h, map_zero])

/-- If a substituted variation is a coboundary, the original variation
is a coboundary. -/
theorem exists_vertexMap_of_substituted_coboundary {X Y : CRep k m₀} (η : CVariation k X Y)
    (φ : CVertexMap k (F'_obj k X).toCRep (F'_obj k Y).toCRep)
    (h : @Eq (CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep)
      (F'_variationFun k X Y η) (CVertexMap.coboundary k φ)) :
    ∃ ψ : CVertexMap k X Y, @Eq (CVariation k X Y) (CVertexMap.coboundary k ψ) η := by
  have hm : F'_variationLM k X Y η ∈
      LinearMap.range (A'VertexMap.coboundaryLM k (F'_obj k X) (F'_obj k Y)) :=
    ⟨φ, Subtype.ext h.symm⟩
  have hz : (Submodule.Quotient.mk η : Ext1_C k X Y) = 0 := by
    apply (F'_ext1Equiv k X Y).injective
    rw [F'_ext1Equiv_mk, map_zero]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr hm
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

/-- A cocycle for the full substituted presentation lifts to an original
cocycle up to a vertex coboundary. -/
theorem exists_variation_of_substituted_cocycle {X Y : ARep k}
    (ξ : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (hξ : varToRelAssign k ξ = 0) :
    ∃ η : CVariation k X.toCRep Y.toCRep, varToRelAssign k η = 0 ∧
      ∃ φ : CVertexMap k (F_obj k X).toCRep (F_obj k Y).toCRep,
        @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep)
          (F'_variationFun k X.toCRep Y.toCRep η) (Add.add (CVertexMap.coboundary k φ) ξ) := by
  have hc : (ξ : CVariation k (F'_obj k X.toCRep).toCRep (F'_obj k Y.toCRep).toCRep) ∈
      A'Cocycle k (F'_obj k X.toCRep) (F'_obj k Y.toCRep) := fun r ↦ congrFun hξ (Sum.inl r)
  obtain ⟨η, φ, hη⟩ := exists_variation_of_structuralCocycle k ξ hc
  refine ⟨η, variation_zero_of_substituted_zero k η ?_, φ, hη⟩
  rw [hη]
  refine (varToRelAssign_add k (CVertexMap.coboundary k φ) ξ).trans ?_
  have hd := varToRelAssign_coboundary k (X := F_obj k X) (Y := F_obj k Y) φ
  exact (congrArg (fun x : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep ↦
    x + varToRelAssign k ξ) hd).trans ((zero_add _).trans hξ)

end GorensteinSymmetry.Part1
