module

public import GorensteinSymmetry.DG.TensorRestriction
public import GorensteinSymmetry.Part5.TriangularDerived
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomCoproducts

/-! # Testing a tensor comparison at a corner

The projections r₁ and r₂ preserve direct sums. Thus a morphism of tensor
functors becomes invertible after projection whenever the underlying
bimodule map is an isomorphism at that corner. In particular, inclusion
of the off-diagonal summand computes r₂ of the induction functor i. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5.Triangular

universe u

variable {k : Type u} [Field k]
variable (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)

section

variable {C : DifferentialGradedAlgebra.{u, u} k}
  {P P' : DifferentialGraded.Bimodule C (triDGA A B M)}

lemma isIso_tensor_r1 (f : P ⟶ P')
    (hf : Function.Bijective ((res1Mod A B M).map f.rightHom).toFun) :
    IsIso (Functor.whiskerRight (derivedTensorNatTrans f) (r1Functor A B M)) := by
  have := (r1AdjS A B M).leftAdjoint_preservesColimits
  apply isIso_tensor_whiskerRight
  have := DifferentialGradedModule.isIso_of_bijective _ hf
  have : IsIso ((r1HomotopyFunctor A B M).map
      ((toHomotopyCategory (triDGA A B M)).map f.rightHom)) :=
    (NatIso.isIso_map_iff (r1HomotopyFunctorIso A B M) f.rightHom).2
      (show IsIso ((toHomotopyCategory A).map ((res1Mod A B M).map f.rightHom)) by infer_instance)
  exact (NatIso.isIso_map_iff (r1Factorization A B M)
    ((toHomotopyCategory (triDGA A B M)).map f.rightHom)).2
      (show IsIso ((quasiIsomorphisms' A).Q.map ((r1HomotopyFunctor A B M).map
        ((toHomotopyCategory (triDGA A B M)).map f.rightHom))) by infer_instance)

lemma isIso_tensor_r2 (f : P ⟶ P')
    (hf : Function.Bijective ((res2Mod A B M).map f.rightHom).toFun) :
    IsIso (Functor.whiskerRight (derivedTensorNatTrans f) (r2Functor A B M)) := by
  have : ∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) (r2Functor A B M) :=
    preservesCoproducts_of_isCompactObject_map (tAdjR2 A B M) _
      (isWeakTriangulatedGenerator_q_regularModule B) (isCompactObject_q_regularModule B)
      (isCompactObject_t_regularB A B M)
  apply isIso_tensor_whiskerRight
  have := DifferentialGradedModule.isIso_of_bijective _ hf
  have : IsIso ((r2HomotopyFunctor A B M).map
      ((toHomotopyCategory (triDGA A B M)).map f.rightHom)) :=
    (NatIso.isIso_map_iff (r2HomotopyFunctorIso A B M) f.rightHom).2
      (show IsIso ((toHomotopyCategory B).map ((res2Mod A B M).map f.rightHom)) by infer_instance)
  exact (NatIso.isIso_map_iff (r2Factorization A B M)
    ((toHomotopyCategory (triDGA A B M)).map f.rightHom)).2
      (show IsIso ((quasiIsomorphisms' B).Q.map ((r2HomotopyFunctor A B M).map
        ((toHomotopyCategory (triDGA A B M)).map f.rightHom))) by infer_instance)

end

/-- Left `A`-action on a homogeneous element of `e1Bimodule A B M`. -/
lemma e1LeftAction_apply {n n₂ : ℤ} (a : A.grading n)
    (x : (e1Bimodule A B M).rightModule.grading n₂) :
    ((e1Bimodule A B M).leftAction.val.action n a).v n₂ (n₂ + n) (by omega) x =
      ⟨⟨a.1 * x.1.a, leftAct a.1 x.1.m⟩,
       ⟨by rw [add_comm]; exact SetLike.mul_mem_graded a.2 x.2.1,
        by rw [add_comm]; exact leftAct_mem a.2 x.2.2⟩⟩ := by
  apply Subtype.ext
  exact E1Carrier.ext
    (congrArg (fun z : E1Carrier A B M ↦ z.a)
      (congrArg Subtype.val (DifferentialGraded.LeftModule.leftAction_apply A
        (e1LeftMod A B M) (e1RightMod A B M).toCochainComplex (Iso.refl _) n n₂ a x)))
    (congrArg (fun z : E1Carrier A B M ↦ z.m)
      (congrArg Subtype.val (DifferentialGraded.LeftModule.leftAction_apply A
        (e1LeftMod A B M) (e1RightMod A B M).toCochainComplex (Iso.refl _) n n₂ a x)))

lemma leftAct_apply_graded (M : DifferentialGraded.Bimodule A B) {n j : ℤ} (a : A.grading n) (m : M.rightModule.grading j) :
    leftAct (M := M) a.1 m.1 =
      (M.rightModule.grading (j + n)).subtype (((M.leftAction.val.action n a).v j (j + n) rfl).hom m) := by
  have h1 := LinearMap.congr_fun
    (DifferentialGraded.leftActionTotal_apply A B M.rightModule M.leftAction.val n a) m.1
  have h2 := DifferentialGradedModule.totalizeCochain_apply B M.rightModule n j
    ((M.leftAction.val.action n) a) m
  exact h1.trans h2

/-- Include the off-diagonal summand into the first row of the triangular algebra. -/
def offDiagInclusion : restrictRightBimodule (projB A B M) M ⟶ e1Bimodule A B M where
  rightHom :=
    { toFun :=
        { toFun := fun m ↦ (⟨0, m⟩ : E1Carrier A B M)
          map_add' := fun _ _ ↦ E1Carrier.ext (zero_add _).symm rfl
          map_smul' := fun c _ ↦ E1Carrier.ext (smul_zero c).symm rfl }
      map_smul := fun (m : M.rightModule.M) t ↦ E1Carrier.ext (zero_mul t.a).symm (by
        change MulOpposite.op t.b • m = leftAct (M := M) 0 t.m + MulOpposite.op t.b • m
        simp)
      map_grading := fun _ _ hm ↦ ⟨Submodule.zero_mem _, hm⟩
      map_d := LinearMap.ext fun _ ↦ E1Carrier.ext (map_zero A.d).symm rfl }
  map_left := fun n p a x ↦ by
    have h := congrArg Subtype.val (e1LeftAction_apply A B M a
      ⟨⟨0, x.1⟩, Submodule.zero_mem _, x.2⟩)
    refine Eq.trans ?_ h.symm
    exact E1Carrier.ext (mul_zero a.1).symm (leftAct_apply_graded A B M a x).symm

section Rows

variable {A B : DifferentialGradedAlgebra.{u, u} k} {M N : DifferentialGraded.Bimodule A B}

/-- A morphism of off-diagonal bimodules acts on the corresponding triangular algebras. -/
def triMap (f : M ⟶ N) : (triDGA A B M).Hom (triDGA A B N) where
  toAlgebraHom :=
    { toFun := fun t ↦ ⟨t.a, f.rightHom.toFun t.m, t.b⟩
      map_one' := tri_ext A B N rfl (map_zero f.rightHom.toFun) rfl
      map_mul' := fun x y ↦ tri_ext A B N rfl (by
        change f.rightHom.toFun (leftAct (M := M) x.a y.m + MulOpposite.op y.b • x.m) =
          leftAct (M := N) x.a (f.rightHom.toFun y.m) + MulOpposite.op y.b • f.rightHom.toFun x.m
        rw [map_add, f.rightHom.map_smul]
        congr 1
        exact Hom.map_leftActionTotal' f _ _) rfl
      map_zero' := tri_ext A B N rfl (map_zero f.rightHom.toFun) rfl
      map_add' := fun x y ↦ tri_ext A B N rfl (map_add f.rightHom.toFun x.m y.m) rfl
      commutes' := fun _ ↦ tri_ext A B N rfl (map_zero f.rightHom.toFun) rfl }
  map_grading := fun n t ht ↦ ⟨ht.1, f.rightHom.map_grading n _ ht.2.1, ht.2.2⟩
  map_d := fun t ↦ tri_ext A B N rfl (LinearMap.congr_fun f.rightHom.map_d t.m) rfl

/-- First row over `N`, with right action through the map determined by `f`. -/
abbrev rowBimodule (f : M ⟶ N) :=
  restrictRightBimodule (triMap f) (e1Bimodule A B N)

/-- The induced map on the first row is the identity at the first corner and
`f` at the second corner. -/
def rowMap (f : M ⟶ N) : e1Bimodule A B M ⟶ rowBimodule f where
  rightHom :=
    { toFun :=
        { toFun := fun x ↦ (⟨x.a, f.rightHom.toFun x.m⟩ : E1Carrier A B N)
          map_add' := fun x y ↦ E1Carrier.ext rfl (map_add _ x.m y.m)
          map_smul' := fun c x ↦ E1Carrier.ext rfl (map_smul _ c x.m) }
      map_smul := fun x t ↦ E1Carrier.ext rfl (by
        change f.rightHom.toFun (leftAct (M := M) x.a t.m + MulOpposite.op t.b • x.m) =
          leftAct (M := N) x.a (f.rightHom.toFun t.m) + MulOpposite.op t.b • f.rightHom.toFun x.m
        rw [map_add, f.rightHom.map_smul]
        congr 1
        exact Hom.map_leftActionTotal' f _ _)
      map_grading := fun n x hx ↦ ⟨hx.1, f.rightHom.map_grading n _ hx.2⟩
      map_d := LinearMap.ext fun x ↦ E1Carrier.ext rfl (LinearMap.congr_fun f.rightHom.map_d x.m) }
  map_left := fun n p a x ↦ by
    have hx := congrArg Subtype.val (e1LeftAction_apply A B M a x)
    have hy := congrArg Subtype.val (e1LeftAction_apply A B N a
      ⟨⟨x.1.a, f.rightHom.toFun x.1.m⟩, x.2.1, f.rightHom.map_grading p _ x.2.2⟩)
    refine Eq.trans ?_ hy.symm
    refine (congrArg (fun z : E1Carrier A B M ↦ (⟨z.a, f.rightHom.toFun z.m⟩ : E1Carrier A B N))
      hx).trans ?_
    exact E1Carrier.ext rfl (Hom.map_leftActionTotal' f a.1 x.1.m)

lemma row_r1_isIso (f : M ⟶ N) :
    IsIso (Functor.whiskerRight (derivedTensorNatTrans (rowMap f)) (r1Functor A B M)) := by
  apply isIso_tensor_r1
  have hzero {P : DifferentialGraded.Bimodule A B} (z : E1Carrier A B P)
      (h : leftAct (M := P) z.a 0 + MulOpposite.op (0 : B.A) • z.m = z.m) : z.m = 0 := by
    simpa using h.symm
  refine ⟨fun x y h ↦ Subtype.ext (E1Carrier.ext (congrArg (fun z ↦ z.1.a) h) ?_), fun y ↦ ?_⟩
  · exact (hzero x.1 (congrArg (fun z ↦ z.m) x.2)).trans
      (hzero y.1 (congrArg (fun z ↦ z.m) y.2)).symm
  · have hy := hzero (P := N) y.1 (by
      have h := congrArg (fun z : E1Carrier A B N ↦ z.m) y.2
      change leftAct (M := N) y.1.a (f.rightHom.toFun 0) + MulOpposite.op (0 : B.A) • y.1.m = y.1.m at h
      rwa [map_zero] at h)
    exact ⟨⟨⟨y.1.a, 0⟩, E1Carrier.ext (mul_one y.1.a) (by
      change leftAct (M := M) y.1.a 0 + MulOpposite.op (0 : B.A) • 0 = 0
      simp)⟩, Subtype.ext (E1Carrier.ext rfl ((map_zero f.rightHom.toFun).trans hy.symm))⟩

/-- Inclusion of `N` computes the second corner of the first row, also after
restriction along a map `f : M ⟶ N`. -/
def rowR2Iso (f : M ⟶ N) :
    derivedTensorFunctor (rowBimodule f) ⋙ r2Functor A B M ≅ derivedTensorFunctor N := by
  let g : restrictRightBimodule (projB A B M) N ⟶ rowBimodule f :=
    { rightHom := restrictScalarsHom (triMap f) (offDiagInclusion A B N).rightHom
      map_left := (offDiagInclusion A B N).map_left }
  have h : IsIso (Functor.whiskerRight (derivedTensorNatTrans g) (r2Functor A B M)) := by
    apply isIso_tensor_r2
    refine ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.m) h), fun y ↦ ?_⟩
    have hy : y.1.a = 0 := by
      have ha := congrArg (fun z : E1Carrier A B N ↦ z.a) y.2
      exact ha.symm.trans (mul_zero _)
    exact ⟨⟨y.1.m, one_smul B.Aᵐᵒᵖ y.1.m⟩, Subtype.ext (E1Carrier.ext hy.symm rfl)⟩
  exact (asIso (Functor.whiskerRight (derivedTensorNatTrans g) (r2Functor A B M))).symm ≪≫
    Functor.isoWhiskerRight (derivedTensorFunctor_restrictRightIso (projB A B M) N)
      (r2Functor A B M) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedTensorFunctor N) (tr2DerivedUnitIso A B M).symm ≪≫
    Functor.rightUnitor _

end Rows

/-- The second corner of induction is derived tensor with the off-diagonal bimodule. -/
def r2CompIIso :
    iFunctor A B M ⋙ r2Functor A B M ≅ derivedTensorFunctor M :=
  rowR2Iso (𝟙 M)

end GorensteinSymmetry.Part5.Triangular
