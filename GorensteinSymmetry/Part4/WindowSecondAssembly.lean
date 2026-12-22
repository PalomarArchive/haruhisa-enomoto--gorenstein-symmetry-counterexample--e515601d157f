module

public import GorensteinSymmetry.Part4.SubstCohomology
public import GorensteinSymmetry.Part4.WindowSecondLocalization
public import GorensteinSymmetry.Part4.TruncationGeneration
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective
public import GorensteinSymmetry.Part4.WindowKernel

/-! # The second localization for block data

For block data `D` with final algebra `L`, the fully faithful functor
`f = - ⊗^L P_T : D(L) ⥤ D(L)` of the matrix substitution has essential image the objects
passing all window tests (`essImage_f_of_testS`). Its image passes the tests because the
cohomology of `f (Q M)` is the ordinary substitution of the cohomology of `M`, whose
`K`-diagrams are matrix diagrams. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Part1 DirectedStructure Window

universe u

variable {k : Type u} [Field k]

/-! ### Modules concentrated in degree zero -/

section HeartG

variable {T : DifferentialGradedAlgebra.{u, u} k} {H : DifferentialGradedModule.{u, u, u} T}
  (hH : ∀ q : ℤ, q ≠ 0 → H.grading q = ⊥)
include hH

lemma heartG_eq_zero {n : ℤ} (hn : n ≠ 0) {x : H.M} (hx : x ∈ H.grading n) : x = 0 := by
  rw [hH n hn] at hx
  exact hx

lemma heartG_mem (x : H.M) : x ∈ H.grading 0 := by
  induction x using DirectSum.Decomposition.inductionOn H.grading with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | @homogeneous i x =>
    by_cases hi : i = 0
    · subst hi; exact x.2
    · rw [heartG_eq_zero hH hi x.2]; exact zero_mem _

lemma heartG_d (x : H.M) : H.d x = 0 :=
  heartG_eq_zero hH one_ne_zero (by simpa using H.d_mem 0 x (heartG_mem hH x))

lemma heartG_smul_eq_zero {n : ℤ} (hn : n ≠ 0) {t : T.A} (ht : t ∈ T.grading n) (x : H.M) :
    MulOpposite.op t • x = 0 :=
  heartG_eq_zero hH hn (by simpa using H.smul_mem 0 n x t (heartG_mem hH x) ht)

/-- The class map `H → H⁰(H)`. -/
def heartMk : H.M →ₗ[k] Hq H 0 where
  toFun x := Hq.mk H 0 x (heartG_mem hH x) (heartG_d hH x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma heartMk_bijective : Function.Bijective (heartMk hH) := by
  refine ⟨?_, fun c ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (Hq.mk_eq_zero_iff H 0 x (heartG_mem hH x) (heartG_d hH x)).1 (LinearMap.mem_ker.1 hx)
    rw [← hyx, heartG_eq_zero hH (by norm_num) hy, map_zero]
  · induction c using Hq.induction with
    | h x hx hd => exact ⟨x, rfl⟩

/-- `H ≃ H⁰(H)` for a module concentrated in degree zero. -/
def heartEquiv : H.M ≃ₗ[k] Hq H 0 := LinearEquiv.ofBijective _ (heartMk_bijective hH)

lemma heartEquiv_apply (x : H.M) : heartEquiv hH x = heartMk hH x := rfl

lemma cohAct_heartMk {t : T.A} (ht : t ∈ T.grading 0) (hdt) (x : H.M) :
    cohAct H 0 t ht hdt (heartMk hH x) = heartMk hH (MulOpposite.op t • x) :=
  cohAct_mk _ _ _ x (heartG_mem hH x) (heartG_d hH x)

end HeartG

section Pull

variable {T : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]
  (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀))
  (V : Type u) [AddCommGroup V] [Module k V] [Module A₀ᵐᵒᵖ V] [IsScalarTower k A₀ᵐᵒᵖ V]

/-- `T` acts on an `A₀`-module through `π`. -/
abbrev pullAct : Module T.Aᵐᵒᵖ V := Module.compHom V π.toAlgebraHom.toRingHom.op

omit [Module k V] [IsScalarTower k A₀ᵐᵒᵖ V] in
lemma pullAct_smul (t : T.A) (v : V) :
    (letI := pullAct π V; MulOpposite.op t • v) = MulOpposite.op (π.toAlgebraHom t) • v := rfl

lemma pullTower : letI := pullAct π V; IsScalarTower k T.Aᵐᵒᵖ V :=
  letI := pullAct π V
  ⟨fun c a v ↦ by
    change MulOpposite.op (π.toAlgebraHom (c • a.unop)) • v = c • MulOpposite.op (π.toAlgebraHom a.unop) • v
    rw [map_smul, MulOpposite.op_smul, smul_assoc]⟩

omit [Module A₀ᵐᵒᵖ V] [IsScalarTower k A₀ᵐᵒᵖ V] in
lemma π_eq_zero_of_ne {n : ℤ} (hn : n ≠ 0) {t : T.A} (ht : t ∈ T.grading n) : π.toAlgebraHom t = 0 := by
  have h := π.map_grading n t ht
  change π.toAlgebraHom t ∈ DifferentialGradedAlgebra.degreeZeroGrading k A₀ n at h
  rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k A₀ hn] at h
  exact h

/-- **An `A₀`-module as a dg `T`-module in degree zero.** -/
def pullModule : DifferentialGradedModule.{u, u, u} T :=
  letI := pullAct π V
  haveI := pullTower π V
  concentratedModule T V
    (fun n hn t ht v ↦ by rw [pullAct_smul, π_eq_zero_of_ne π hn ht, MulOpposite.op_zero, zero_smul])
    (fun t _ v ↦ by
      rw [pullAct_smul, π.map_d]
      change MulOpposite.op (0 : A₀) • v = 0
      rw [MulOpposite.op_zero, zero_smul])

lemma pullModule_grading (q : ℤ) (hq : q ≠ 0) : (pullModule π V).grading q = ⊥ := by
  change (if q = 0 then ⊤ else ⊥ : Submodule k V) = ⊥
  simp [hq]

section PullRelation

variable {T : DifferentialGradedAlgebra.{u, u} k} (hT : IsConnective T)
  {π : T.Hom (DifferentialGradedAlgebra.degreeZero k (RelationH0 k))} (hπ : IsH0Quotient π)
  (V : Type u) [AddCommGroup V] [Module k V] [Module (RelationH0 k)ᵐᵒᵖ V]
  [IsScalarTower k (RelationH0 k)ᵐᵒᵖ V] [SMulCommClass (RelationH0 k)ᵐᵒᵖ k V]

omit [SMulCommClass (RelationH0 k)ᵐᵒᵖ k V] in
lemma h0Act_pull_heartMk (a : RelationH0 k) (x : V) :
    h0Act hT hπ (pullModule π V) 0 a (heartMk (pullModule_grading π V) x) =
      heartMk (pullModule_grading π V) (MulOpposite.op a • x) := by
  refine (cohAct_heartMk (pullModule_grading π V) _ _ x).trans (congrArg _ ?_)
  change MulOpposite.op (π.toAlgebraHom (h0Lift hπ a)) • x = _
  rw [π_h0Lift]

/-- **The cohomology representation of a module in degree zero is its representation.** -/
def pullARepIso :
    ARepIso (cohARep hT hπ (pullModule π V) 0) (relationModuleARep k V) :=
  @relationModuleARepIso k _ (Hq (pullModule π V) 0) V _ _ (hqModule hT hπ (pullModule π V) 0)
    (hqComm hT hπ (pullModule π V) 0) (hqTower hT hπ (pullModule π V) 0) _ _ _ _ _
    (heartEquiv (pullModule_grading π V)).symm fun a y ↦ by
      obtain ⟨x, rfl⟩ := (heartMk_bijective (pullModule_grading π V)).2 y
      have h1 := h0Act_pull_heartMk hT hπ V a x
      exact (congrArg (heartEquiv (pullModule_grading π V)).symm h1).trans
        (((heartEquiv (pullModule_grading π V)).symm_apply_apply _).trans
          (congrArg (fun z : V ↦ MulOpposite.op a • z)
            ((heartEquiv (pullModule_grading π V)).symm_apply_apply x).symm))

end PullRelation

end Pull

/-! ### Isomorphisms of representations of modules are module isomorphisms -/

section ModuleOfARepIso

variable {Y : Type u} [AddCommGroup Y] [Module k Y] [Module (RelationH0 k)ᵐᵒᵖ Y]
  [SMulCommClass (RelationH0 k)ᵐᵒᵖ k Y] [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y]
  {Y' : Type u} [AddCommGroup Y'] [Module k Y'] [Module (RelationH0 k)ᵐᵒᵖ Y']
  [SMulCommClass (RelationH0 k)ᵐᵒᵖ k Y'] [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y']

variable (Y) in
/-- The projection `y ↦ y e_v`. -/
def vproj (v : Vertex) : Y →ₗ[k] relationVertexSpace k Y v where
  toFun y := ⟨MulOpposite.op (relationVertex k v) • y, (mem_relationVertexSpace k Y v _).2 (by
    rw [← mul_smul, ← MulOpposite.op_mul, relationVertex_sq])⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_comm _ _ _)

omit [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y] in
lemma vertex_smul_of_mem {v w : Vertex} {z : Y} (hz : z ∈ relationVertexSpace k Y w) :
    MulOpposite.op (relationVertex k v) • z = if v = w then z else 0 := by
  have hz' := (mem_relationVertexSpace k Y w z).1 hz
  split_ifs with h
  · subst h; exact hz'
  · rw [← hz', ← mul_smul, ← MulOpposite.op_mul, relationVertex_orthogonal k (Ne.symm h),
      MulOpposite.op_zero, zero_smul]

omit [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y] in
lemma vproj_sum (v : Vertex) (z : ∀ w, relationVertexSpace k Y w) :
    vproj Y v (∑ w, (z w).1) = z v := by
  apply Subtype.ext
  change MulOpposite.op (relationVertex k v) • ∑ w, (z w).1 = _
  rw [Finset.smul_sum]
  simp only [fun w ↦ vertex_smul_of_mem (v := v) (z w).2, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

omit [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y] in
lemma sum_vproj (y : Y) : ∑ v, (vproj (k := k) Y v y).1 = y := by
  change ∑ v, MulOpposite.op (relationVertex k v) • y = y
  rw [← Finset.sum_smul]
  have h1 : (∑ i, MulOpposite.op (relationVertex k i)) = MulOpposite.op (∑ i, relationVertex k i) :=
    (map_sum (MulOpposite.opAddEquiv : RelationH0 k ≃+ (RelationH0 k)ᵐᵒᵖ) _ _).symm
  rw [h1, relationVertex_sum]
  exact one_smul _ y

variable (e : ARepIso (relationModuleARep k Y) (relationModuleARep k Y'))

/-- The module map of an isomorphism of representations. -/
def arepIsoFwd : Y →ₗ[k] Y' :=
  ∑ v, (relationVertexSpace k Y' v).subtype ∘ₗ (e.equiv v).toLinearMap ∘ₗ vproj Y v

lemma arepIsoFwd_apply (y : Y) : arepIsoFwd e y = ∑ v, (e.equiv v (vproj Y v y)).1 := by
  simp [arepIsoFwd]
  rfl

lemma arepIsoFwd_symm_left (y : Y) : arepIsoFwd e.symm (arepIsoFwd e y) = y := by
  rw [arepIsoFwd_apply, arepIsoFwd_apply]
  conv_rhs => rw [← sum_vproj (k := k) y]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [vproj_sum v fun w ↦ e.equiv w (vproj Y w y)]
  exact congrArg Subtype.val ((e.equiv v).symm_apply_apply (vproj Y v y))

/-- **An isomorphism of representations of modules is a module isomorphism.** -/
def arepIsoEquiv : Y ≃ₗ[k] Y' :=
  { arepIsoFwd e with
    invFun := arepIsoFwd e.symm
    left_inv := arepIsoFwd_symm_left e
    right_inv := fun y ↦ by
      have h := arepIsoFwd_symm_left e.symm y
      exact h }

lemma poly_mul_vertex_ne {u w v : Vertex} (P : PathPoly k m₀ u w) (h : v ≠ w) :
    relationH0Poly k P * relationVertex k v = 0 := by
  rw [← relationPath_mul_vertex k P, mul_assoc, relationVertex_orthogonal k (Ne.symm h), mul_zero]

lemma vertex_mul_poly_ne {u w v : Vertex} (P : PathPoly k m₀ u w) (h : v ≠ u) :
    relationVertex k v * relationH0Poly k P = 0 := by
  rw [← relationVertex_mul_path k P, ← mul_assoc, relationVertex_orthogonal k h, zero_mul]

lemma vproj_poly {u w : Vertex} (P : PathPoly k m₀ u w) (y : Y) :
    vproj Y w (MulOpposite.op (relationH0Poly k P) • y) = relationPolyAction k Y P (vproj Y u y) := by
  apply Subtype.ext
  change MulOpposite.op (relationVertex k w) • MulOpposite.op (relationH0Poly k P) • y =
    MulOpposite.op (relationH0Poly k P) • MulOpposite.op (relationVertex k u) • y
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, relationPath_mul_vertex,
    relationVertex_mul_path]

omit [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y] in
lemma vproj_poly_ne {u w v : Vertex} (P : PathPoly k m₀ u w) (h : v ≠ w) (y : Y) :
    vproj (k := k) Y v (MulOpposite.op (relationH0Poly k P) • y) = 0 := by
  apply Subtype.ext
  change MulOpposite.op (relationVertex k v) • MulOpposite.op (relationH0Poly k P) • y = 0
  rw [← mul_smul, ← MulOpposite.op_mul, poly_mul_vertex_ne P h, MulOpposite.op_zero, zero_smul]

omit [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y] in
lemma poly_smul_of_mem_ne {u w v : Vertex} (P : PathPoly k m₀ u w) (h : v ≠ u) {z : Y}
    (hz : z ∈ relationVertexSpace k Y v) : MulOpposite.op (relationH0Poly k P) • z = 0 := by
  rw [← (mem_relationVertexSpace k Y v z).1 hz, ← mul_smul, ← MulOpposite.op_mul,
    vertex_mul_poly_ne P h, MulOpposite.op_zero, zero_smul]

lemma arepIsoFwd_poly {u w : Vertex} (P : PathPoly k m₀ u w) (y : Y) :
    arepIsoFwd e (MulOpposite.op (relationH0Poly k P) • y) =
      MulOpposite.op (relationH0Poly k P) • arepIsoFwd e y := by
  rw [arepIsoFwd_apply, arepIsoFwd_apply, Finset.smul_sum,
    Finset.sum_eq_single w (fun v _ hv ↦ by rw [vproj_poly_ne P hv]; exact congrArg Subtype.val (map_zero (e.equiv v)))
      (fun h ↦ absurd (Finset.mem_univ w) h),
    Finset.sum_eq_single (f := fun v ↦ MulOpposite.op (relationH0Poly k P) • (e.equiv v (vproj Y v y)).1)
      u (fun v _ hv ↦ poly_smul_of_mem_ne P hv (e.equiv v _).2)
      (fun h ↦ absurd (Finset.mem_univ u) h), vproj_poly]
  have h := LinearMap.congr_fun (CRepHom.comm_evalPoly e.toHom P) (vproj Y u y)
  rw [← relationModuleCRep_evalPoly]
  exact congrArg Subtype.val (h.trans (LinearMap.congr_fun (relationModuleCRep_evalPoly k Y' P) _))

lemma arepIsoFwd_smul (a : RelationH0 k) (y : Y) :
    arepIsoFwd e (MulOpposite.op a • y) = MulOpposite.op a • arepIsoFwd e y := by
  let f : RelationH0 k →+ (Y →ₗ[k] Y') :=
    { toFun := fun a ↦ arepIsoFwd e ∘ₗ DistribSMul.toLinearMap k Y (MulOpposite.op a)
      map_zero' := LinearMap.ext fun y ↦ by simp
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by simp [add_smul] }
  let g : RelationH0 k →+ (Y →ₗ[k] Y') :=
    { toFun := fun a ↦ DistribSMul.toLinearMap k Y' (MulOpposite.op a) ∘ₗ arepIsoFwd e
      map_zero' := LinearMap.ext fun y ↦ by simp
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by simp [add_smul] }
  have hfg : f = g := relationH0_addHom_ext fun u w P ↦ LinearMap.ext fun y ↦ arepIsoFwd_poly e P y
  exact LinearMap.congr_fun (DFunLike.congr_fun hfg a) y

end ModuleOfARepIso

/-- The ordinary substitution of an isomorphism. -/
def F_mapIso {X X' : ARep k} (e : ARepIso X X') : ARepIso (F_obj k X) (F_obj k X') where
  equiv _ := LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun _ ↦ e.equiv i
  comm α := (F'_map k e.toHom).comm α

/-! ### Modules in degree zero with isomorphic cohomology representations -/

section HeartIso

variable {T : DifferentialGradedAlgebra.{u, u} k} (hT : IsConnective T)
  {π : T.Hom (DifferentialGradedAlgebra.degreeZero k (RelationH0 k))} (hπ : IsH0Quotient π)
  {A A' : DifferentialGradedModule.{u, u, u} T} (hA : ∀ q : ℤ, q ≠ 0 → A.grading q = ⊥)
  (hA' : ∀ q : ℤ, q ≠ 0 → A'.grading q = ⊥) (φ : Hq A 0 ≃ₗ[k] Hq A' 0)
  (hφ : ∀ a c, φ (h0Act hT hπ A 0 a c) = h0Act hT hπ A' 0 a (φ c))

/-- The underlying map of modules. -/
def heartPsi : A.M ≃ₗ[k] A'.M := (heartEquiv hA).trans (φ.trans (heartEquiv hA').symm)

include hφ in
lemma heartPsi_smul (x : A.M) (t : T.A) :
    heartPsi hA hA' φ (MulOpposite.op t • x) = MulOpposite.op t • heartPsi hA hA' φ x := by
  induction t using DirectSum.Decomposition.inductionOn T.grading with
  | zero => simp
  | add t₁ t₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
  | @homogeneous i t =>
    by_cases hi : i = 0
    · subst hi
      have hdt := d_eq_zero_of_mem_zero hT t.2
      apply (heartEquiv hA').injective
      change heartEquiv hA' ((heartEquiv hA').symm (φ (heartMk hA (MulOpposite.op t.1 • x)))) =
        heartMk hA' (MulOpposite.op t.1 • heartPsi hA hA' φ x)
      rw [LinearEquiv.apply_symm_apply, ← cohAct_heartMk hA t.2 hdt, ← cohAct_heartMk hA' t.2 hdt,
        ← h0Act_eq hT hπ A 0 _ t.2 rfl, ← h0Act_eq hT hπ A' 0 _ t.2 rfl, hφ]
      congr 1
      change φ (heartEquiv hA x) = heartEquiv hA' ((heartEquiv hA').symm (φ (heartEquiv hA x)))
      rw [LinearEquiv.apply_symm_apply]
    · rw [heartG_smul_eq_zero hA hi t.2, heartG_smul_eq_zero hA' hi t.2, map_zero]

/-- **Two modules in degree zero with `H⁰`-isomorphic cohomology are isomorphic.** -/
def heartIso : A ≅ A' :=
  Hom.isoOfBijective
    { toFun := (heartPsi hA hA' φ).toLinearMap
      map_smul := fun x t ↦ heartPsi_smul hT hπ hA hA' φ hφ x t
      map_grading := fun n x hx ↦ by
        by_cases hn : n = 0
        · subst hn; exact heartG_mem hA' _
        · rw [heartG_eq_zero hA hn hx, map_zero]; exact zero_mem _
      map_d := LinearMap.ext fun x ↦ by
        change heartPsi hA hA' φ (A.d x) = A'.d (heartPsi hA hA' φ x)
        rw [heartG_d hA x, heartG_d hA' _, map_zero] }
    (heartPsi hA hA' φ).bijective

end HeartIso

variable (D : RelationBlockData k)

attribute [local instance] Part5.hasFiniteBiproducts_derivedCategory'

lemma hevL (v : Vertex) : D.πL.toAlgebraHom (D.L.vertexIdem v).val = relationVertex k v :=
  D.πL_e v

/-- The objects of `D(L)` passing all window tests. -/
abbrev testSL : ObjectProperty (derivedCategory' D.L.toDGA) :=
  testS (isConnective_freeQuiver D.L) D.isH0Quotient_πL (hevL D)

/-- The substitution functor `f` on `D(L)`. -/
abbrev substF : derivedCategory' D.L.toDGA ⥤ derivedCategory' D.L.toDGA :=
  derivedTensorFunctor D.S_L.P_T

/-- `f (Q M) ≅ Q (matrixSubstMod M)`. -/
def substDerivedIso (M : DifferentialGradedModule.{u, u, u} D.L.toDGA) :
    (substF D).obj ((toDerivedCategory' D.L.toDGA).obj M) ≅
      (toDerivedCategory' D.L.toDGA).obj (D.S_L.matrixSubstMod M) :=
  ((derivedTensorIsoOfPreservesQuasiIso D.S_L.P_T D.S_L.tensorPreservesQuasiIso_P_T).app
      ((toHomotopyCategory D.L.toDGA).obj M)) ≪≫
    ((quasiIsomorphisms' D.L.toDGA).Q.mapIso
      ((tensorCompFunctor_quotient D.S_L.P_T).symm.app M)) ≪≫
    (toDerivedCategory' D.L.toDGA).mapIso (D.S_L.tensorP_TIso.app M)

/-- The substituted module passes all window tests. -/
theorem testSL_substMod (M : DifferentialGradedModule.{u, u, u} D.L.toDGA) :
    testSL D ((toDerivedCategory' D.L.toDGA).obj (D.S_L.matrixSubstMod M)) := by
  refine (testS_obj_iff _).2 fun q t ↦ ?_
  have e := A'RepIso.toKRepIso (M := (F_obj k (cohL D M q)).toA'Rep)
    (N := (cohARep (isConnective_freeQuiver D.L) D.isH0Quotient_πL (D.S_L.matrixSubstMod M) q).toA'Rep)
    (substCohIso D M q).symm
  have h := allKTests_shortExact_matrixDiag (k := k) m₀_pos (cohL D M q).X t
  rw [← F'_obj_toKRep] at h
  exact (allKTests k m₀ m₀_pos t).isExactAtMid_of_iso e h.2.2

/-- **The image of `f` passes all window tests.** -/
theorem testSL_substF (W : derivedCategory' D.L.toDGA) : testSL D ((substF D).obj W) :=
  (testSL D).prop_of_iso ((substDerivedIso D (rep W)).symm ≪≫ (substF D).mapIso (repIso W))
    (testSL_substMod D (rep W))

lemma substMod_grading {M : DifferentialGradedModule.{u, u, u} D.L.toDGA}
    (hM : ∀ q : ℤ, q ≠ 0 → M.grading q = ⊥) (q : ℤ) (hq : q ≠ 0) :
    (D.S_L.matrixSubstMod M).grading q = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  funext v α
  apply Subtype.ext
  have h := hf v α
  rw [hM q hq] at h
  exact h

/-- **Modules in degree zero passing the tests are in the image of `f`.** -/
theorem heart_substF (H : DifferentialGradedModule.{u, u, u} D.L.toDGA)
    (hH : ∀ q : ℤ, q ≠ 0 → H.grading q = ⊥) (hS : testSL D ((toDerivedCategory' D.L.toDGA).obj H)) :
    (substF D).essImage ((toDerivedCategory' D.L.toDGA).obj H) := by
  let hL := isConnective_freeQuiver D.L
  let hπ := D.isH0Quotient_πL
  have h0 := (testS_obj_iff _).1 hS 0
  obtain ⟨X, ⟨eX⟩⟩ := (F_recognition_iff k _).2 (recognitionCond_of_allKTests_exact m₀_pos _ h0)
  let V := ∀ v, X.X v
  let N := @pullModule k _ D.L.toDGA (RelationH0 k) _ _ D.πL V _ _ (arepModule X) (arepTower X)
  let eN : ARepIso (cohL D N 0) X :=
    (@pullARepIso k _ D.L.toDGA hL D.πL hπ V _ _ (arepModule X) (arepTower X) (arepComm X)).trans
      (arepModuleIso X)
  let E : ARepIso (cohARep hL hπ (D.S_L.matrixSubstMod N) 0) (cohARep hL hπ H 0) :=
    (substCohIso D N 0).trans ((F_mapIso eN).trans eX)
  let φ := @arepIsoEquiv k _ (Hq (D.S_L.matrixSubstMod N) 0) _ _
    (hqModule hL hπ (D.S_L.matrixSubstMod N) 0) (hqComm hL hπ (D.S_L.matrixSubstMod N) 0)
    (hqTower hL hπ (D.S_L.matrixSubstMod N) 0) (Hq H 0) _ _ (hqModule hL hπ H 0)
    (hqComm hL hπ H 0) (hqTower hL hπ H 0) E
  have hφ : ∀ a c, φ (h0Act hL hπ (D.S_L.matrixSubstMod N) 0 a c) = h0Act hL hπ H 0 a (φ c) :=
    fun a c ↦ @arepIsoFwd_smul k _ (Hq (D.S_L.matrixSubstMod N) 0) _ _
      (hqModule hL hπ (D.S_L.matrixSubstMod N) 0) (hqComm hL hπ (D.S_L.matrixSubstMod N) 0)
      (hqTower hL hπ (D.S_L.matrixSubstMod N) 0) (Hq H 0) _ _ (hqModule hL hπ H 0)
      (hqComm hL hπ H 0) (hqTower hL hπ H 0) E a c
  have hN : ∀ q : ℤ, q ≠ 0 → N.grading q = ⊥ :=
    @pullModule_grading k _ D.L.toDGA (RelationH0 k) _ _ D.πL V _ _ (arepModule X) (arepTower X)
  exact ⟨(toDerivedCategory' D.L.toDGA).obj N, ⟨substDerivedIso D N ≪≫
    (toDerivedCategory' D.L.toDGA).mapIso (heartIso hL hπ (substMod_grading D hN) hH φ hφ)⟩⟩

instance : (substF D).Full := D.fullyFaithful_L.full

instance : (substF D).Faithful := D.fullyFaithful_L.faithful

instance : PreservesColimitsOfShape (Discrete ℕ) (substF D) :=
  have := (derivedTensorFunctor_adj_derivedHomFunctor D.S_L.P_T).leftAdjoint_preservesColimits
  inferInstance

/-- The truncation hypotheses for the tests and `f`. -/
theorem truncationData_substF :
    TruncationData (isConnective_freeQuiver D.L) (substF D) (testSL D) where
  trunc M n h := testS_smartTrunc M n h
  heart H hH hS := heart_substF D H hH hS

/-- **The objects passing all window tests are exactly the image of `f`.** -/
theorem essImage_substF_of_testSL (X : derivedCategory' D.L.toDGA) (hX : testSL D X) :
    (substF D).essImage X :=
  mem_essImage_of_adjunction (truncationData_substF D) (derivedTensorFunctor D.S_L.P_T_dual)
    D.S_L.derivedAdj (testSL_substF D) X hX

/-! ### The test family of the composite localization -/

/-- The left adjoint `g` of `f`. -/
abbrev substG : derivedCategory' D.L.toDGA ⥤ derivedCategory' D.L.toDGA :=
  derivedTensorFunctor D.S_L.P_T_dual

/-- The compact test family: the kernel object and the window tests. -/
def testFamily : ULift.{u} (Option KTestIdx) → derivedCategory' (dga D.L.toDGA)
  | ⟨none⟩ => kernP D.L.toDGA
  | ⟨some t⟩ => testObj (isConnective_freeQuiver D.L) D.isH0Quotient_πL (hevL D) t

theorem isCompactObject_testFamily (i : ULift.{u} (Option KTestIdx)) :
    IsCompactObject.{u} (testFamily D i) := by
  rcases i with ⟨_ | t⟩
  · exact isCompactObject_kernP
  · exact isCompactObject_testObj _ _ _ t

theorem isZero_testFamily (i : ULift.{u} (Option KTestIdx)) :
    IsZero ((substG D).obj ((derivedTensorFunctor (colsB D.L.toDGA)).obj (testFamily D i))) := by
  rcases i with ⟨_ | t⟩
  · exact (substG D).map_isZero isZero_π_kernP
  · rw [IsZero.iff_id_eq_zero]
    let T := testObj (isConnective_freeQuiver D.L) D.isH0Quotient_πL (hevL D) t
    let X := (substG D).obj ((derivedTensorFunctor (colsB D.L.toDGA)).obj T)
    have h1 : Subsingleton (T⟦(0 : ℤ)⟧ ⟶ (jFun D.L.toDGA).obj ((substF D).obj X)) :=
      (testOrth_iff _).1 (testSL_substF D X) t 0
    have h2 : Subsingleton (T ⟶ (jFun D.L.toDGA).obj ((substF D).obj X)) :=
      ((Iso.homCongr ((shiftFunctorZero _ ℤ).app T) (Iso.refl _)).subsingleton_congr).1 h1
    have h3 : Subsingleton (X ⟶ X) :=
      (((D.S_L.derivedAdj.homEquiv _ _).trans ((adjπ D.L.toDGA).homEquiv _ _)).subsingleton_congr).2 h2
    exact h3.elim _ _

theorem exists_testFamily_iso (Z : derivedCategory' (dga D.L.toDGA))
    (hZ : ∀ i (n : ℤ), Subsingleton ((testFamily D i)⟦n⟧ ⟶ Z)) :
    ∃ W, Nonempty ((jFun D.L.toDGA).obj ((substF D).obj W) ≅ Z) := by
  obtain ⟨W₀, ⟨e⟩⟩ := exists_jFun_iso D.L_deg_ge Z (fun n ↦ hZ ⟨none⟩ n)
  have hT : testOrth (isConnective_freeQuiver D.L) D.isH0Quotient_πL (hevL D) Z :=
    (testOrth_iff Z).2 fun t n ↦ hZ ⟨some t⟩ n
  have hS : testSL D W₀ := (testOrth _ _ _).prop_of_iso e.symm hT
  obtain ⟨W, ⟨e'⟩⟩ := essImage_substF_of_testSL D W₀ hS
  exact ⟨W, ⟨(jFun D.L.toDGA).mapIso e' ≪≫ e⟩⟩

end GorensteinSymmetry.Part4
