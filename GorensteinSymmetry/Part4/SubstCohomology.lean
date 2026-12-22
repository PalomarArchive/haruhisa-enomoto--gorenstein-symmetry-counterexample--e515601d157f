module

public import GorensteinSymmetry.Part4.ARepModule
public import GorensteinSymmetry.Part23.FinalAlgebraFF

/-! # Cohomology of the matrix substitution on the final algebra

For block data `D`, the dg matrix substitution `D.S_L` on the final algebra `L` acts on the
cohomology representations by the ordinary matrix substitution `F`:
`cohARep (matrixSubstMod M) q ≅ F (cohARep M q)`. The ordinary arrows of `L` substitute to the
ordinary matrices `substArrow`, and the degree-zero quotient `πL` reads them as the arrows of
the ordinary quotient. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

open Part23 Part1 DGMatrixSubst

universe u

variable {k : Type u} [Field k] (D : RelationBlockData k)

/-! ### Generic helpers -/

section Helpers

lemma Hq.sum_mk {L : DifferentialGradedAlgebra.{u, u} k} (M : DifferentialGradedModule.{u, u, u} L)
    (q : ℤ) {ι : Type*} (s : Finset ι) (x : ι → M.M) (hx : ∀ i, x i ∈ M.grading q)
    (hd : ∀ i, M.d (x i) = 0) :
    ∑ i ∈ s, Hq.mk M q (x i) (hx i) (hd i) =
      Hq.mk M q (∑ i ∈ s, x i) (Submodule.sum_mem _ fun i _ ↦ hx i)
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ hd i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Submodule.Quotient.mk_zero _).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    exact (Submodule.Quotient.mk_add _).symm.trans
      (congrArg _ (Subtype.ext (Subtype.ext (Finset.sum_insert ha).symm)))

lemma cohAct_congr {L : DifferentialGradedAlgebra.{u, u} k} (M : DifferentialGradedModule.{u, u, u} L)
    (q : ℤ) {t t' : L.A} (h : t = t') (ht hdt ht' hdt') :
    cohAct M q t ht hdt = cohAct M q t' ht' hdt' := by
  subst h; rfl

lemma evalMatrixAlg_eq_zero_of_corner {Q : FreeGradedQuiver} {B : Type u} [Ring B] [Algebra k B]
    (Idx : Q.V → Type) [∀ v, Fintype (Idx v)] [∀ v, DecidableEq (Idx v)]
    (idem : ∀ {v : Q.V}, Idx v → B) (matGen : ∀ g : Q.G, Idx (Q.src g) → Idx (Q.tgt g) → B)
    {u v u' v' : Q.V} (α : Idx u) (β : Idx v) {x : PathAlg k Q}
    (hx : x ∈ PathAlg.corner (k := k) u' v') (h : u ≠ u' ∨ v ≠ v') :
    evalMatrixAlg Idx idem matGen u v α β x = 0 := by
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  obtain ⟨h1, h2⟩ := hx w (Finsupp.mem_support_iff.1 hw)
  rw [map_smul]
  simp only [evalMatrixAlg, PathAlg.liftWord_ofWord]
  split_ifs with hu hv
  · rcases h with h | h
    · exact absurd (hu.symm.trans h1) h
    · exact absurd (hv.symm.trans h2) h
  · rw [smul_zero]
  · rw [smul_zero]

/-- An additive map out of `RelationH0` is determined by its values on ordinary
polynomials between vertices. -/
lemma relationH0_addHom_ext {G : Type*} [AddCommGroup G] {f g : RelationH0 k →+ G}
    (h : ∀ u v (P : PathPoly k m₀ u v), f (relationH0Poly k P) = g (relationH0Poly k P)) :
    f = g := by
  ext a
  have ha : a = ∑ u : Vertex, ∑ v : Vertex, relationVertex k u * a * relationVertex k v := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, relationVertex_sum, one_mul, mul_one]
  rw [ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨P, hP⟩ := exists_relationH0Poly_of_corner k (relationVertex k u * a * relationVertex k v)
    (by
      calc _ = (relationVertex k u * relationVertex k u) * a *
            (relationVertex k v * relationVertex k v) := by noncomm_ring
        _ = _ := by rw [relationVertex_sq, relationVertex_sq])
  rw [← hP, h]

end Helpers

/-! ### Ordinary elements of the final algebra -/

section Ordinary

/-- The relation algebra inside the final algebra. -/
abbrev inclL : PathAlg k relationGradedQuiver →ₐ[k] PathAlg k D.L.toFreeGradedQuiver :=
  D.E₂.incl.comp D.E₁.incl

lemma πL_inclL (x : PathAlg k relationGradedQuiver) :
    D.πL.toAlgebraHom (inclL D x) = (relationQuotHom k).toAlgebraHom x := by
  change (D.E₂.extHom D.π₁ D.E₂_dX_quot).toAlgebraHom (D.E₂.incl (D.E₁.incl x)) = _
  rw [GenExt.extHom_incl, GenExt.extHom_incl]

lemma relationQuotHom_ordinaryPoly {v w : Vertex} (P : PathPoly k m₀ v w) :
    (relationQuotHom k).toAlgebraHom (relationOrdinaryPoly k P) = relationH0Poly k P := by
  change H0Alg.mkAlgHom _ _ (H0Alg.projZero (relationDGA k).toDGA (relationOrdinaryPoly k P)) =
    H0Alg.mkAlgHom _ _ (relationDegreeZeroPoly k P)
  exact congrArg _ (H0Alg.projZero_of_mem_zero _ (relationOrdinaryPoly_mem_grading k P))

lemma πL_ordinary {v w : Vertex} (P : PathPoly k m₀ v w) :
    D.πL.toAlgebraHom (inclL D (relationOrdinaryPoly k P)) = relationH0Poly k P := by
  rw [πL_inclL, relationQuotHom_ordinaryPoly]

lemma inclL_ordinary_mem {v w : Vertex} (P : PathPoly k m₀ v w) :
    inclL D (relationOrdinaryPoly k P) ∈ D.L.toDGA.grading 0 :=
  D.E₂.incl_mem_grading _ _ (D.E₁.incl_mem_grading _ _ (relationOrdinaryPoly_mem_grading k P))

/-- **The substitution of an ordinary polynomial is the ordinary substitution.** -/
lemma evalEntry_inclL (u v : Vertex) (α : RelationCopyIdx u) (β : RelationCopyIdx v)
    (x : PathAlg k relationGradedQuiver) :
    D.S_L.toMatrixRep.evalEntry u v α β (inclL D x) = inclL D (relationEvalEntry k u v α β x) := by
  have h1 := D.E₂.evalMatrixAlg_incl (B := PathAlg k D.L.toFreeGradedQuiver) RelationCopyIdx
    (fun {_} α ↦ PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1)
    D.S_L.substGen u v α β (D.E₁.incl x)
  have h2 := D.E₁.evalMatrixAlg_incl (B := PathAlg k D.L.toFreeGradedQuiver) RelationCopyIdx
    (fun {_} α ↦ PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1)
    (fun g ↦ D.S_L.substGen (Sum.inl g)) u v α β x
  have hmat : ∀ (g : RelationGenerator) α β, inclL D (relationSubstGen k g α β) =
      D.S_L.substGen (Sum.inl (Sum.inl g)) α β := fun g α β ↦ by
    rw [D.E₂.extendSubst_substGen_inl D.S₁ D.substW (Sum.inl g) α β,
      D.E₁.extendSubst_substGen_inl (relationMatrixSubst k) D.substH g α β]
    rfl
  have h3 := evalMatrixAlg_algHom (inclL D) RelationCopyIdx
    (fun {_} α ↦ PathAlg.e (k := k) (Q := relationGradedQuiver) α.1) (relationSubstGen k)
    (fun {_} α ↦ PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1)
    (fun g ↦ D.S_L.substGen (Sum.inl (Sum.inl g)))
    (fun _ α ↦ by
      change D.E₂.incl (D.E₁.incl (PathAlg.e α.1)) = PathAlg.e α.1
      rw [GenExt.incl_e, GenExt.incl_e]) hmat u v α β x
  change evalMatrixAlg (k := k) (Q := D.L.toFreeGradedQuiver) RelationCopyIdx
    (fun {_} α ↦ PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1) D.S_L.substGen u v α β
    (D.E₂.incl (D.E₁.incl x)) = inclL D (evalMatrixAlg (k := k) (Q := relationGradedQuiver)
      RelationCopyIdx (fun {_} α ↦ PathAlg.e (k := k) (Q := relationGradedQuiver) α.1)
      (relationSubstGen k) u v α β x)
  rw [h1, h2, h3]

end Ordinary

/-! ### Components of the cohomology of the substituted module -/

section Components

variable (M : DifferentialGradedModule.{u, u, u} D.L.toDGA) (q : ℤ)

/-- The `(v, α)` component of the substituted module. -/
def compAt (v : Vertex) (α : CopyIdx D.L D.S_L.mult v) :
    MatrixSubstCarrier D.S_L M →ₗ[k] M.M where
  toFun f := (f v α).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `(v, α)` component on cohomology. -/
def compHq (v : Vertex) (α : CopyIdx D.L D.S_L.mult v) :
    Hq (D.S_L.matrixSubstMod M) q →ₗ[k] Hq M q :=
  Hq.map _ q (compAt D M v α) (fun _ _ hf ↦ hf v α) (fun _ ↦ rfl)

variable {M q}

lemma compHq_mk (v : Vertex) (α : CopyIdx D.L D.S_L.mult v)
    (f : MatrixSubstCarrier D.S_L M) (hf hd) (hd' : M.d (f v α).1 = 0) :
    compHq D M q v α (Hq.mk (D.S_L.matrixSubstMod M) q f hf hd) = Hq.mk M q (f v α).1 (hf v α) hd' :=
  rfl

lemma compHq_eq (v : Vertex) (α : CopyIdx D.L D.S_L.mult v) (c : Hq (D.S_L.matrixSubstMod M) q) :
    compHq D M q v α c = (D.S_L.matrixSubstGradedCohomologyEquiv M q c v α).1 := by
  induction c using Hq.induction with
  | h f hf hd => rfl

lemma compHq_ext {c c' : Hq (D.S_L.matrixSubstMod M) q}
    (h : ∀ v α, compHq D M q v α c = compHq D M q v α c') : c = c' := by
  apply (D.S_L.matrixSubstGradedCohomologyEquiv M q).injective
  funext v α
  apply Subtype.ext
  rw [← compHq_eq, ← compHq_eq, h]

lemma cohomologyVertexIdem_eq (i : Vertex) :
    cohomologyVertexIdem M q i =
      h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q (relationVertex k i) := by
  rw [h0Act_eq _ _ M q _ (D.L.vertexIdem i).mem_zero (D.πL_e i)]
  refine LinearMap.ext fun c ↦ ?_
  induction c using Hq.induction with
  | h x hx hd => rw [cohAct_mk]; rfl

variable (M q) in
/-- **Degree-zero elements act on the components through the matrix entries.** -/
lemma compHq_cohAct (t : D.L.toDGA.A) (ht : t ∈ D.L.toDGA.grading 0) (hdt) (v : D.L.V)
    (β : CopyIdx D.L D.S_L.mult v) (c : Hq (D.S_L.matrixSubstMod M) q) :
    compHq D M q v β (cohAct (D.S_L.matrixSubstMod M) q t ht hdt c) =
      ∑ u : D.L.V, ∑ α : CopyIdx D.L D.S_L.mult u,
        cohAct M q (D.S_L.toMatrixRep.evalEntry u v α β t)
          (D.S_L.toMatrixRep.evalEntry_mem u v α β ht)
          (d_eq_zero_of_mem_zero (isConnective_freeQuiver D.L)
            (D.S_L.toMatrixRep.evalEntry_mem u v α β ht)) (compHq D M q u α c) := by
  induction c using Hq.induction with
  | h f hf hd =>
    have h1 : ∀ u α, cohAct M q (D.S_L.toMatrixRep.evalEntry u v α β t)
        (D.S_L.toMatrixRep.evalEntry_mem u v α β ht)
        (d_eq_zero_of_mem_zero (isConnective_freeQuiver D.L)
          (D.S_L.toMatrixRep.evalEntry_mem u v α β ht))
        (compHq D M q u α (Hq.mk (D.S_L.matrixSubstMod M) q f hf hd)) =
        Hq.mk M q (MulOpposite.op (D.S_L.toMatrixRep.evalEntry u v α β t) • (f u α).1)
          (smul_cocycle (D.S_L.toMatrixRep.evalEntry_mem u v α β ht)
            (d_eq_zero_of_mem_zero (isConnective_freeQuiver D.L)
              (D.S_L.toMatrixRep.evalEntry_mem u v α β ht)) (hf u α)
            (congrArg (fun g : MatrixSubstCarrier D.S_L M ↦ (g u α).1) hd)).1
          (smul_cocycle (D.S_L.toMatrixRep.evalEntry_mem u v α β ht)
            (d_eq_zero_of_mem_zero (isConnective_freeQuiver D.L)
              (D.S_L.toMatrixRep.evalEntry_mem u v α β ht)) (hf u α)
            (congrArg (fun g : MatrixSubstCarrier D.S_L M ↦ (g u α).1) hd)).2 :=
      fun u α ↦ cohAct_mk _ _ _ (f u α).1 (hf u α)
        (congrArg (fun g : MatrixSubstCarrier D.S_L M ↦ (g u α).1) hd)
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ h1 u α,
      Finset.sum_congr rfl fun u _ ↦ Hq.sum_mk M q _ _ _ _, Hq.sum_mk M q _ _ _ _]
    rfl

lemma ordEntry_mem {u w : Vertex} (P : PathPoly k m₀ u w) (u' v : Vertex) (α : RelationCopyIdx u')
    (β : RelationCopyIdx v) :
    inclL D (relationEvalEntry k u' v α β (relationOrdinaryPoly k P)) ∈ D.L.toDGA.grading 0 := by
  rw [← evalEntry_inclL]
  exact D.S_L.toMatrixRep.evalEntry_mem u' v α β (inclL_ordinary_mem D P)

variable (M q) in
lemma compHq_h0Act_poly {u w : Vertex} (P : PathPoly k m₀ u w) (v : D.L.V)
    (β : CopyIdx D.L D.S_L.mult v) (c : Hq (D.S_L.matrixSubstMod M) q) :
    compHq D M q v β (h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL
        (D.S_L.matrixSubstMod M) q (relationH0Poly k P) c) =
      ∑ u' : D.L.V, ∑ α : CopyIdx D.L D.S_L.mult u',
        cohAct M q (inclL D (relationEvalEntry k u' v α β (relationOrdinaryPoly k P)))
          (ordEntry_mem D P u' v α β)
          (d_eq_zero_of_mem_zero (isConnective_freeQuiver D.L) (ordEntry_mem D P u' v α β))
          (compHq D M q u' α c) := by
  rw [h0Act_eq _ _ _ q _ (inclL_ordinary_mem D P) (πL_ordinary D P)]
  refine (compHq_cohAct D M q _ _ _ v β c).trans ?_
  exact Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun α _ ↦
    LinearMap.congr_fun (cohAct_congr M q (evalEntry_inclL D u' v α β _) _ _ _ _) _

lemma ordTerm_eq_zero {u w : Vertex} (P : PathPoly k m₀ u w) {u' v : Vertex} (α : RelationCopyIdx u')
    (β : RelationCopyIdx v) (h : u' ≠ u ∨ v ≠ w) (y : Hq M q) :
    cohAct M q (inclL D (relationEvalEntry k u' v α β (relationOrdinaryPoly k P)))
      (ordEntry_mem D P u' v α β)
      (d_eq_zero_of_mem_zero (isConnective_freeQuiver D.L) (ordEntry_mem D P u' v α β)) y = 0 := by
  have h0 : inclL D (relationEvalEntry k u' v α β (relationOrdinaryPoly k P)) = 0 := by
    rw [evalMatrixAlg_eq_zero_of_corner _ _ _ α β (relationOrdinaryPoly_mem_corner k P) h, map_zero]
  rw [cohAct_congr M q h0 _ _ (Submodule.zero_mem _) (map_zero _)]
  exact LinearMap.congr_fun (cohAct_zero (M := M) (q := q) _ _) y

lemma compHq_h0Act_poly_ne {u w : Vertex} (P : PathPoly k m₀ u w) {v : D.L.V}
    (β : CopyIdx D.L D.S_L.mult v) (hv : v ≠ w) (c : Hq (D.S_L.matrixSubstMod M) q) :
    compHq D M q v β (h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL
        (D.S_L.matrixSubstMod M) q (relationH0Poly k P) c) = 0 := by
  rw [compHq_h0Act_poly]
  exact Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun α _ ↦
    ordTerm_eq_zero D P α β (Or.inr hv) _

lemma compHq_h0Act_poly_eq {u w : Vertex} (P : PathPoly k m₀ u w)
    (β : CopyIdx D.L D.S_L.mult w) (c : Hq (D.S_L.matrixSubstMod M) q) :
    compHq D M q w β (h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL
        (D.S_L.matrixSubstMod M) q (relationH0Poly k P) c) =
      ∑ α : CopyIdx D.L D.S_L.mult u,
        h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q
          (relationH0Poly k (substPoly k P α.1 β.1 (relationCoord u α) (relationCoord w β)))
          (compHq D M q u α c) := by
  rw [compHq_h0Act_poly]
  refine (Finset.sum_eq_single u (fun u' _ hu' ↦ Finset.sum_eq_zero fun α _ ↦
    ordTerm_eq_zero D P α β (Or.inl hu') _) (fun h ↦ absurd (Finset.mem_univ u) h)).trans ?_
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [h0Act_eq _ _ _ q _ (inclL_ordinary_mem D _) (πL_ordinary D _)]
  exact LinearMap.congr_fun (cohAct_congr M q
    (congrArg (inclL D) (relationEvalEntry_ordinaryPoly k P α β)) _ _ _ _) _

lemma compHq_fix (v : D.L.V) (α : CopyIdx D.L D.S_L.mult v) (c : Hq (D.S_L.matrixSubstMod M) q) :
    h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q (relationVertex k α.1)
      (compHq D M q v α c) = compHq D M q v α c := by
  rw [← cohomologyVertexIdem_eq, compHq_eq]
  have h := LinearMap.mem_ker.1 (D.S_L.matrixSubstGradedCohomologyEquiv M q c v α).2
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
  exact h

end Components

/-! ### The comparison with the ordinary substitution -/

section Comparison

/-- The copy index of a coordinate. -/
abbrev copyOf (v i : Vertex) (γ : CoordIdx m₀ v i) : RelationCopyIdx v :=
  (relationCopyEquiv v).symm ⟨i, γ⟩

lemma relationCoord_copyOf (v i : Vertex) (γ : CoordIdx m₀ v i) :
    relationCoord v (copyOf v i γ) = γ :=
  Equiv.symm_apply_apply _ _

lemma copyOf_coord (v : Vertex) (α : RelationCopyIdx v) : copyOf v α.1 (relationCoord v α) = α :=
  (relationCopyEquiv v).symm_apply_apply α

variable (M : DifferentialGradedModule.{u, u, u} D.L.toDGA) (q : ℤ)

/-- The cohomology representation of `M` over the final algebra. -/
abbrev cohL : ARep k := cohARep (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q

/-- The components of a class of the substituted module, as a matrix of vectors. -/
def substPsi : Hq (D.S_L.matrixSubstMod M) q →ₗ[k] (∀ v, MatrixSpace m₀ (cohL D M q).X v) where
  toFun c v i γ := cohARepMk (compHq D M q v (copyOf v i γ) c) (compHq_fix D v (copyOf v i γ) c)
  map_add' c c' := by
    funext v i γ
    exact cohARep_ext (map_add (compHq D M q v (copyOf v i γ)) c c')
  map_smul' r c := by
    funext v i γ
    exact cohARep_ext (map_smul (compHq D M q v (copyOf v i γ)) r c)

variable {D M q}

lemma substPsi_val (c : Hq (D.S_L.matrixSubstMod M) q) (v i : Vertex) (γ : CoordIdx m₀ v i) :
    (substPsi D M q c v i γ).1 = compHq D M q v (copyOf v i γ) c := rfl

lemma substPsi_injective : Function.Injective (substPsi D M q) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  refine compHq_ext D fun v α ↦ ?_
  have h := congrArg Subtype.val (congrFun (congrFun (congrFun (LinearMap.mem_ker.1 hc) v) α.1)
    (relationCoord v α))
  refine (congrArg (fun β ↦ compHq D M q v β c) (copyOf_coord v α)).symm.trans (h.trans ?_)
  rw [map_zero]
  rfl

lemma substPsi_surjective : Function.Surjective (substPsi D M q) := by
  intro g
  refine ⟨(D.S_L.matrixSubstGradedCohomologyEquiv M q).symm fun v α ↦
    ⟨(g v α.1 (relationCoord v α)).1, LinearMap.mem_ker.2 ?_⟩, ?_⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, cohomologyVertexIdem_eq, cohARep_fix, sub_self]
  · funext v i γ
    apply cohARep_ext
    refine (compHq_eq D _ _ _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    change (g v i (relationCoord v (copyOf v i γ))).1 = (g v i γ).1
    rw [relationCoord_copyOf]

lemma compHq_h0Act_copyOf {u w : Vertex} (P : PathPoly k m₀ u w) (i : Vertex) (γ : CoordIdx m₀ w i)
    (c : Hq (D.S_L.matrixSubstMod M) q) :
    compHq D M q w (copyOf w i γ) (h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL
        (D.S_L.matrixSubstMod M) q (relationH0Poly k P) c) =
      ∑ i' : Vertex, ∑ γ' : CoordIdx m₀ u i',
        h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q
          (relationH0Poly k (substPoly k P i' i γ' γ)) (compHq D M q u (copyOf u i' γ') c) := by
  refine (compHq_h0Act_poly_eq D P (copyOf w i γ) c).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  refine (Equiv.sum_comp (@Fintype.equivFin (CoordIdx m₀ u i') (instFintypeCoordIdx m₀ u i')) _).symm.trans ?_
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  have h : substPoly k P i' i (relationCoord u (copyOf u i' γ')) (relationCoord w (copyOf w i γ)) =
      substPoly k P i' i γ' γ := by
    rw [relationCoord_copyOf, relationCoord_copyOf]
  exact congrArg (fun p : PathPoly k m₀ i' i ↦ h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q
    (relationH0Poly k p) (compHq D M q u (copyOf u i' γ') c)) h

lemma F_evalPoly_val {u w : Vertex} (P : PathPoly k m₀ u w) (x : MatrixSpace m₀ (cohL D M q).X u)
    (i : Vertex) (γ : CoordIdx m₀ w i) :
    (((F_obj k (cohL D M q)).evalPoly P x) i γ).1 =
      ∑ i' : Vertex, ∑ γ' : CoordIdx m₀ u i',
        h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q
          (relationH0Poly k (substPoly k P i' i γ' γ)) (x i' γ').1 := by
  rw [show (F_obj k (cohL D M q)).evalPoly P = (cohL D M q).evalMat (substPoly k P) from
    F'_toCRep_evalPoly k _ P]
  change (∑ i' : Vertex, ∑ γ' : CoordIdx m₀ u i',
    (cohL D M q).evalPoly (substPoly k P i' i γ' γ) (x i' γ')).1 = _
  let := hqModule (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q
  have := hqTower (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q
  have := hqComm (isConnective_freeQuiver D.L) D.isH0Quotient_πL M q
  erw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  erw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  exact congrArg Subtype.val (LinearMap.congr_fun (relationModuleCRep_evalPoly k (Hq M q) _) _)

lemma substPsi_poly {u w : Vertex} (P : PathPoly k m₀ u w) (c : Hq (D.S_L.matrixSubstMod M) q) :
    substPsi D M q (h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL
        (D.S_L.matrixSubstMod M) q (relationH0Poly k P) c) =
      Pi.single (M := fun v ↦ (F_obj k (cohL D M q)).X v) w
        ((F_obj k (cohL D M q)).evalPoly P (substPsi D M q c u)) := by
  funext v i γ
  apply cohARep_ext
  by_cases hv : v = w
  · subst hv
    rw [Pi.single_eq_same, F_evalPoly_val]
    exact compHq_h0Act_copyOf P i γ c
  · rw [Pi.single_eq_of_ne hv]
    exact compHq_h0Act_poly_ne D P _ hv c

lemma substPsi_h0Act (a : RelationH0 k) (c : Hq (D.S_L.matrixSubstMod M) q) :
    substPsi D M q (h0Act (isConnective_freeQuiver D.L) D.isH0Quotient_πL
        (D.S_L.matrixSubstMod M) q a c) =
      (h0RepHom (F_obj k (cohL D M q)) a).unop (substPsi D M q c) := by
  let hL := isConnective_freeQuiver D.L
  let hπ := D.isH0Quotient_πL
  let f : RelationH0 k →+ (Hq (D.S_L.matrixSubstMod M) q →ₗ[k]
      (∀ v, (F_obj k (cohL D M q)).X v)) :=
    { toFun := fun a ↦ (substPsi D M q).comp (h0Act hL hπ (D.S_L.matrixSubstMod M) q a)
      map_zero' := by
        have h : h0Act hL hπ (D.S_L.matrixSubstMod M) q 0 = 0 :=
          map_zero (h0RingHom hL hπ (D.S_L.matrixSubstMod M) q)
        rw [h, LinearMap.comp_zero]
        rfl
      map_add' := fun a b ↦ by
        have h : h0Act hL hπ (D.S_L.matrixSubstMod M) q (a + b) =
            h0Act hL hπ (D.S_L.matrixSubstMod M) q a + h0Act hL hπ (D.S_L.matrixSubstMod M) q b :=
          map_add (h0RingHom hL hπ (D.S_L.matrixSubstMod M) q) (MulOpposite.op a) (MulOpposite.op b)
        rw [h, LinearMap.comp_add]
        rfl }
  let g : RelationH0 k →+ (Hq (D.S_L.matrixSubstMod M) q →ₗ[k]
      (∀ v, (F_obj k (cohL D M q)).X v)) :=
    { toFun := fun a ↦ (h0RepHom (F_obj k (cohL D M q)) a).unop.comp (substPsi D M q)
      map_zero' := by
        rw [map_zero, MulOpposite.unop_zero]
        exact LinearMap.zero_comp _
      map_add' := fun a b ↦ by
        rw [map_add, MulOpposite.unop_add]
        exact LinearMap.add_comp _ _ _ }
  have hfg : f = g := relationH0_addHom_ext fun u w P ↦ LinearMap.ext fun c ↦ by
    change substPsi D M q (h0Act hL hπ (D.S_L.matrixSubstMod M) q (relationH0Poly k P) c) =
      (h0RepHom (F_obj k (cohL D M q)) (relationH0Poly k P)).unop (substPsi D M q c)
    rw [substPsi_poly]
    exact (arepModule_smul_relationH0Poly _ P _).symm
  exact LinearMap.congr_fun (DFunLike.congr_fun hfg a) c

variable (D M q) in
/-- **The cohomology of the substituted module is the ordinary substitution of the
cohomology.** -/
def substCohIso :
    ARepIso (cohARep (isConnective_freeQuiver D.L) D.isH0Quotient_πL (D.S_L.matrixSubstMod M) q)
      (F_obj k (cohL D M q)) :=
  CRepIso.trans
    (@relationModuleARepIso k _ (Hq (D.S_L.matrixSubstMod M) q) (∀ v, (F_obj k (cohL D M q)).X v)
      _ _ (hqModule (isConnective_freeQuiver D.L) D.isH0Quotient_πL (D.S_L.matrixSubstMod M) q)
      (hqComm (isConnective_freeQuiver D.L) D.isH0Quotient_πL (D.S_L.matrixSubstMod M) q)
      (hqTower (isConnective_freeQuiver D.L) D.isH0Quotient_πL (D.S_L.matrixSubstMod M) q)
      _ _ (arepModule (F_obj k (cohL D M q))) (arepComm _) (arepTower _)
      (LinearEquiv.ofBijective (substPsi D M q) ⟨substPsi_injective, substPsi_surjective⟩)
      fun a y ↦ substPsi_h0Act a y)
    (arepModuleIso (F_obj k (cohL D M q)))

end Comparison

end GorensteinSymmetry.Part4
