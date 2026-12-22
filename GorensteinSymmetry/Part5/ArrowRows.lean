module

public import GorensteinSymmetry.DG.TriangleHom
public import GorensteinSymmetry.Part5.AmplitudeReduction

/-! # The two rows of the arrow gluing

The gluing bimodule is `B ⊕ N₂`. Projecting it onto either summand
gives a triangle. The first corners of both projections are invertible.
The second corner of the paired projections is invertible. These two
facts also imply the orthogonality of the two rows. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5.Triangular
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

section GeneralHelpers

variable {k : Type u} [Field k]

attribute [local instance] hasFiniteBiproducts_derivedCategory'

/-- Derived tensoring with `regularRight B.idHom` is naturally isomorphic to the identity functor. -/
def derivedTensorRegularRightIdIso (B : DifferentialGradedAlgebra.{u, u} k) :
    derivedTensorFunctor (regularRight B.idHom) ≅ 𝟭 (derivedCategory' B) :=
  derivedTensorRegularRightIso B.idHom ≪≫ derivedRestrictionIdIso B

/-- In `D(triDGA A B M)`, a morphism `f` is an isomorphism if both `r₁(f)` and `r₂(f)` are
isomorphisms. -/
lemma isIso_of_r1_r2_isIso {A B : DifferentialGradedAlgebra.{u, u} k}
    {M : DifferentialGraded.Bimodule A B}
    {X Y : derivedCategory' (triDGA A B M)} (f : X ⟶ Y)
    (h1 : IsIso ((r1Functor A B M).map f))
    (h2 : IsIso ((r2Functor A B M).map f)) :
    IsIso f := by
  obtain ⟨C, g, h, hdist⟩ := distinguished_cocone_triangle f
  have hdist1 := (r1Functor A B M).map_distinguished _ hdist
  have hdist2 := (r2Functor A B M).map_distinguished _ hdist
  have hC1 : IsZero ((r1Functor A B M).obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ hdist1).mpr h1
  have hC2 : IsZero ((r2Functor A B M).obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ hdist2).mpr h2
  obtain ⟨δ, hcan⟩ := exists_canonical_triangle A B M C
  have htC2 : IsZero ((tFunctor A B M).obj ((r2Functor A B M).obj C)) :=
    (tFunctor A B M).map_isZero hC2
  have hsC1 : IsZero ((sFunctor A B M).obj ((r1Functor A B M).obj C)) :=
    (sFunctor A B M).map_isZero hC1
  have hCiso : IsIso ((r1AdjS A B M).unit.app C) :=
    (Triangle.distinguished_iff_of_isZero₁ _ htC2).mp hcan
  have hC : IsZero C := hsC1.of_iso (asIso ((r1AdjS A B M).unit.app C))
  exact (Triangle.isZero₃_iff_isIso₁ _ hdist).mp hC

end GeneralHelpers

section BiprodTriangular

variable {k : Type u} [Field k]
variable (B : DifferentialGradedAlgebra.{u, u} k) (N₂ : DifferentialGraded.Bimodule B B)

attribute [local instance] hasFiniteBiproducts_derivedCategory'

/-- First summand bimodule `B` viewed as `regularRight B.idHom`. -/
abbrev regRightB : DifferentialGraded.Bimodule B B := regularRight B.idHom

/-- The biproduct bimodule `B ⊕ N₂` used in the arrow gluing. -/
abbrev arrowBimod : DifferentialGraded.Bimodule B B := biprodBimodule (regRightB B) N₂

/-- The glued triangular DGA `T = [[B, B ⊕ N₂], [0, B]]`. -/
abbrev arrowDGA : DifferentialGradedAlgebra.{u, u} k := triDGA B B (arrowBimod B N₂)

/-- The rows obtained by projecting the off-diagonal bimodule onto its summands. -/
abbrev L_bimod : DifferentialGraded.Bimodule B (arrowDGA B N₂) :=
  rowBimodule (biprodBimoduleFst (regRightB B) N₂)

abbrev Z_bimod : DifferentialGraded.Bimodule B (arrowDGA B N₂) :=
  rowBimodule (biprodBimoduleSnd (regRightB B) N₂)

/-- The functor `L' : D(B) ⥤ D(T)` presenting `(U, U, (1, 0))`. -/
abbrev LFunctor : derivedCategory' B ⥤ derivedCategory' (arrowDGA B N₂) :=
  derivedTensorFunctor (L_bimod B N₂)

/-- The functor `Z' : D(B) ⥤ D(T)` presenting `(U, U ⊗^L N₂, (0, 1))`. -/
abbrev ZFunctor : derivedCategory' B ⥤ derivedCategory' (arrowDGA B N₂) :=
  derivedTensorFunctor (Z_bimod B N₂)

abbrev e1ToLBimod := rowMap (biprodBimoduleFst (regRightB B) N₂)

abbrev e1ToZBimod := rowMap (biprodBimoduleSnd (regRightB B) N₂)

/-- Canonical natural transformation `φ₁ : i ⟶ L'`. -/
abbrev phi1 : iFunctor B B (arrowBimod B N₂) ⟶ LFunctor B N₂ :=
  derivedTensorNatTrans (e1ToLBimod B N₂)

/-- Canonical natural transformation `φ₂ : i ⟶ Z'`. -/
abbrev phi2 : iFunctor B B (arrowBimod B N₂) ⟶ ZFunctor B N₂ :=
  derivedTensorNatTrans (e1ToZBimod B N₂)

/-- Both projections act by the identity at the first corner. -/
theorem isIso_r1_phi1 :
    IsIso (Functor.whiskerRight (phi1 B N₂) (r1Functor B B (arrowBimod B N₂))) :=
  row_r1_isIso (biprodBimoduleFst (regRightB B) N₂)

theorem isIso_r1_phi2 :
    IsIso (Functor.whiskerRight (phi2 B N₂) (r1Functor B B (arrowBimod B N₂))) :=
  row_r1_isIso (biprodBimoduleSnd (regRightB B) N₂)

def r1CompLIso : LFunctor B N₂ ⋙ r1Functor B B (arrowBimod B N₂) ≅ 𝟭 _ :=
  have := isIso_r1_phi1 B N₂
  (asIso (Functor.whiskerRight (phi1 B N₂) (r1Functor B B (arrowBimod B N₂)))).symm ≪≫
    r1CompIIso B B (arrowBimod B N₂)

def r1CompZIso : ZFunctor B N₂ ⋙ r1Functor B B (arrowBimod B N₂) ≅ 𝟭 _ :=
  have := isIso_r1_phi2 B N₂
  (asIso (Functor.whiskerRight (phi2 B N₂) (r1Functor B B (arrowBimod B N₂)))).symm ≪≫
    r1CompIIso B B (arrowBimod B N₂)

def r2CompLIso : LFunctor B N₂ ⋙ r2Functor B B (arrowBimod B N₂) ≅ 𝟭 _ :=
  rowR2Iso (biprodBimoduleFst (regRightB B) N₂) ≪≫ derivedTensorRegularRightIdIso B

def r2CompZIso : ZFunctor B N₂ ⋙ r2Functor B B (arrowBimod B N₂) ≅ derivedTensorFunctor N₂ :=
  rowR2Iso (biprodBimoduleSnd (regRightB B) N₂)

/-- Pair two bimodule maps into the explicit binary sum. -/
def biprodBimoduleLift {A C : DifferentialGradedAlgebra.{u, u} k}
    {X Y Z : DifferentialGraded.Bimodule A C} (f : X ⟶ Y) (g : X ⟶ Z) :
    X ⟶ biprodBimodule Y Z where
  rightHom :=
    { toFun := f.rightHom.toFun.prod g.rightHom.toFun
      map_smul := fun x b ↦ Prod.ext (f.rightHom.map_smul x b) (g.rightHom.map_smul x b)
      map_grading := fun n x hx ↦ ⟨f.rightHom.map_grading n x hx, g.rightHom.map_grading n x hx⟩
      map_d := LinearMap.ext fun x ↦ Prod.ext (LinearMap.congr_fun f.rightHom.map_d x)
        (LinearMap.congr_fun g.rightHom.map_d x) }
  map_left := fun n p a x ↦ Prod.ext (f.map_left n p a x) (g.map_left n p a x)

/-- After applying `R`, a paired bimodule map gives the pair of the two derived maps. -/
private lemma isIso_map_biprodLift {A C D : DifferentialGradedAlgebra.{u, u} k}
    {X Y Z : DifferentialGraded.Bimodule A C} (f : X ⟶ Y) (g : X ⟶ Z)
    (R : derivedCategory' C ⥤ derivedCategory' D) [R.Additive]
    (hf : IsIso (Functor.whiskerRight (derivedTensorNatTrans (biprodBimoduleLift f g)) R))
    (U : derivedCategory' A) :
    IsIso (biprod.lift (R.map ((derivedTensorNatTrans f).app U))
      (R.map ((derivedTensorNatTrans g).app U))) := by
  let p := biprodBimoduleLift f g
  have := preservesBinaryBiproducts_of_preservesBiproducts R
  let e := derivedTensorFunctor_biprodBimoduleIso Y Z U
  have h1 : p ≫ biprodBimoduleFst Y Z = f := Hom.ext (DifferentialGradedModule.Hom.ext rfl)
  have h2 : p ≫ biprodBimoduleSnd Y Z = g := Hom.ext (DifferentialGradedModule.Hom.ext rfl)
  have : IsIso (R.map ((derivedTensorNatTrans p).app U)) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight (derivedTensorNatTrans p) R) U
  suffices biprod.lift (R.map ((derivedTensorNatTrans f).app U))
      (R.map ((derivedTensorNatTrans g).app U)) =
      R.map ((derivedTensorNatTrans p).app U) ≫ R.map e.hom ≫
        (R.mapBiprod ((derivedTensorFunctor Y).obj U) ((derivedTensorFunctor Z).obj U)).hom by
    rw [this]
    infer_instance
  rw [Functor.mapBiprod_hom]
  apply biprod.hom_ext
  · rw [biprod.lift_fst, Category.assoc, Category.assoc, biprod.lift_fst, ← R.map_comp]
    have h : e.hom ≫ biprod.fst = (derivedTensorNatTrans (biprodBimoduleFst Y Z)).app U :=
      biprod.lift_fst _ _
    rw [h, ← R.map_comp, ← NatTrans.comp_app, ← derivedTensorNatTrans_comp, h1]
  · rw [biprod.lift_snd, Category.assoc, Category.assoc, biprod.lift_snd, ← R.map_comp]
    have h : e.hom ≫ biprod.snd = (derivedTensorNatTrans (biprodBimoduleSnd Y Z)).app U :=
      biprod.lift_snd _ _
    rw [h, ← R.map_comp, ← NatTrans.comp_app, ← derivedTensorNatTrans_comp, h2]

/-- At the second corner the paired row map is the identity on `B ⊕ N₂`. -/
theorem isIso_r2_biprodLift (U : derivedCategory' B) :
    IsIso (biprod.lift
      ((r2Functor B B (arrowBimod B N₂)).map ((phi1 B N₂).app U))
      ((r2Functor B B (arrowBimod B N₂)).map ((phi2 B N₂).app U))) := by
  refine isIso_map_biprodLift (e1ToLBimod B N₂) (e1ToZBimod B N₂) _ ?_ U
  apply isIso_tensor_r2
  refine ⟨fun x y h ↦ Subtype.ext (E1Carrier.ext (congrArg (fun z ↦ z.1.1.a) h)
    (Prod.ext (congrArg (fun z ↦ z.1.1.m) h) (congrArg (fun z ↦ z.1.2.m) h))), fun y ↦ ?_⟩
  have hy : y.1.1.a = y.1.2.a := by
    have h1 := congrArg (fun z : (biprodBimodule (L_bimod B N₂) (Z_bimod B N₂)).rightModule.M ↦
      z.1.a) y.2
    have h2 := congrArg (fun z : (biprodBimodule (L_bimod B N₂) (Z_bimod B N₂)).rightModule.M ↦
      z.2.a) y.2
    exact h1.symm.trans ((mul_zero _).trans ((mul_zero _).symm.trans h2))
  refine ⟨⟨⟨y.1.1.a, (y.1.1.m, y.1.2.m)⟩, E1Carrier.ext ?_ ?_⟩,
    Subtype.ext (Prod.ext rfl (E1Carrier.ext hy rfl))⟩
  · exact congrArg (fun z ↦ z.1.a) y.2
  · let m : (arrowBimod B N₂).rightModule.M := (y.1.1.m, y.1.2.m)
    change leftAct (M := arrowBimod B N₂) y.1.1.a 0 + MulOpposite.op (1 : B.A) • m = m
    rw [leftAct_zero_right, zero_add]
    exact one_smul B.Aᵐᵒᵖ m

/-- Canonical natural isomorphism `r₂(i U) ≅ r₂(L' U) ⊞ r₂(Z' U)` whose projections are
`r₂(φ₁ U)` and `r₂(φ₂ U)`. -/
def r2I_iso_r2L_biprod_r2Z (U : derivedCategory' B) :
    (r2Functor B B (arrowBimod B N₂)).obj ((iFunctor B B (arrowBimod B N₂)).obj U) ≅
      (r2Functor B B (arrowBimod B N₂)).obj ((LFunctor B N₂).obj U) ⊞
      (r2Functor B B (arrowBimod B N₂)).obj ((ZFunctor B N₂).obj U) :=
  haveI := isIso_r2_biprodLift B N₂ U
  asIso (biprod.lift
    ((r2Functor B B (arrowBimod B N₂)).map ((phi1 B N₂).app U))
    ((r2Functor B B (arrowBimod B N₂)).map ((phi2 B N₂).app U)))

@[simp] lemma r2I_iso_hom_fst (U : derivedCategory' B) :
    (r2I_iso_r2L_biprod_r2Z B N₂ U).hom ≫ biprod.fst =
      (r2Functor B B (arrowBimod B N₂)).map ((phi1 B N₂).app U) :=
  biprod.lift_fst _ _

@[simp] lemma r2I_iso_hom_snd (U : derivedCategory' B) :
    (r2I_iso_r2L_biprod_r2Z B N₂ U).hom ≫ biprod.snd =
      (r2Functor B B (arrowBimod B N₂)).map ((phi2 B N₂).app U) :=
  biprod.lift_snd _ _

/-! #### The two inclusions under the adjunction t ⊣ r₂

The decomposition of r₂(i U) supplies both maps. On the first summand we
identify r₂(L U) with U. This choice also computes the map on Hom into L. -/

/-- First inclusion, adjoint to the inclusion of the summand `r₂(L U) ≅ U`. -/
def iota1 (U : derivedCategory' B) :
    (tFunctor B B (arrowBimod B N₂)).obj U ⟶ (iFunctor B B (arrowBimod B N₂)).obj U :=
  ((tAdjR2 B B (arrowBimod B N₂)).homEquiv U _).symm
    ((r2CompLIso B N₂).inv.app U ≫ biprod.inl ≫ (r2I_iso_r2L_biprod_r2Z B N₂ U).inv)

/-- Canonical map `ι₂ U : t(r₂(Z' U)) ⟶ i(U)` adjoint to `biprod.inr ≫ (r2I_iso)⁻¹`. -/
def iota2 (U : derivedCategory' B) :
    (tFunctor B B (arrowBimod B N₂)).obj
        ((r2Functor B B (arrowBimod B N₂)).obj ((ZFunctor B N₂).obj U)) ⟶
      (iFunctor B B (arrowBimod B N₂)).obj U :=
  ((tAdjR2 B B (arrowBimod B N₂)).homEquiv _ ((iFunctor B B (arrowBimod B N₂)).obj U)).symm
    (biprod.inr ≫ (r2I_iso_r2L_biprod_r2Z B N₂ U).inv)

lemma iota1_comp_phi2 (U : derivedCategory' B) :
    iota1 B N₂ U ≫ (phi2 B N₂).app U = 0 := by
  apply ((tAdjR2 B B (arrowBimod B N₂)).homEquiv U ((ZFunctor B N₂).obj U)).injective
  rw [Adjunction.homEquiv_naturality_right]
  dsimp only [iota1]
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, ← r2I_iso_hom_snd B N₂ U,
    Iso.inv_hom_id_assoc]
  erw [biprod.inl_snd, comp_zero]
  change (0 : _ ⟶ _) = (tAdjR2 B B (arrowBimod B N₂)).unit.app U ≫
    (r2Functor B B (arrowBimod B N₂)).map 0
  simp

lemma isIso_tAdjR2_homEquiv_iota1_comp_phi1 (U : derivedCategory' B) :
    IsIso ((tAdjR2 B B (arrowBimod B N₂)).homEquiv U ((LFunctor B N₂).obj U)
      (iota1 B N₂ U ≫ (phi1 B N₂).app U)) := by
  rw [Adjunction.homEquiv_naturality_right]
  dsimp only [iota1]
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, ← r2I_iso_hom_fst B N₂ U,
    Iso.inv_hom_id_assoc]
  erw [biprod.inl_fst, Category.comp_id]
  infer_instance

lemma isIso_r2_iota1_comp_phi1 (U : derivedCategory' B) :
    IsIso ((r2Functor B B (arrowBimod B N₂)).map (iota1 B N₂ U ≫ (phi1 B N₂).app U)) := by
  have h := isIso_tAdjR2_homEquiv_iota1_comp_phi1 B N₂ U
  change IsIso ((tAdjR2 B B (arrowBimod B N₂)).unit.app U ≫
    (r2Functor B B (arrowBimod B N₂)).map (iota1 B N₂ U ≫ (phi1 B N₂).app U)) at h
  exact IsIso.of_isIso_comp_left ((tAdjR2 B B (arrowBimod B N₂)).unit.app U) _

lemma iota2_comp_phi1 (U : derivedCategory' B) :
    iota2 B N₂ U ≫ (phi1 B N₂).app U = 0 := by
  apply ((tAdjR2 B B (arrowBimod B N₂)).homEquiv _ ((LFunctor B N₂).obj U)).injective
  rw [Adjunction.homEquiv_naturality_right]
  dsimp only [iota2]
  rw [Equiv.apply_symm_apply, Category.assoc]
  rw [← r2I_iso_hom_fst B N₂ U, ← Category.assoc (r2I_iso_r2L_biprod_r2Z B N₂ U).inv,
    Iso.inv_hom_id, Category.id_comp, biprod.inr_fst]
  change (0 : _ ⟶ _) = (tAdjR2 B B (arrowBimod B N₂)).unit.app _ ≫
    (r2Functor B B (arrowBimod B N₂)).map 0
  simp

/-- A triangle whose first corner is trivial and whose second corner splits.
For the cone comparison, the second corner is a morphism to the biproduct
triangle. Its third square commutes because the first map is monic. -/
private lemma exists_triangle_of_corners {U : derivedCategory' B}
    {X Y Z : derivedCategory' (arrowDGA B N₂)}
    (f : (tFunctor B B (arrowBimod B N₂)).obj U ⟶ X) (g : X ⟶ Y) (p : X ⟶ Z)
    (hfg : f ≫ g = 0)
    (hg : IsIso ((r1Functor B B (arrowBimod B N₂)).map g))
    (hp : IsIso ((r2Functor B B (arrowBimod B N₂)).map (f ≫ p)))
    (hpair : IsIso (biprod.lift ((r2Functor B B (arrowBimod B N₂)).map p)
      ((r2Functor B B (arrowBimod B N₂)).map g))) :
    ∃ δ, Triangle.mk f g δ ∈ distTriang (derivedCategory' (arrowDGA B N₂)) := by
  let r1 := r1Functor B B (arrowBimod B N₂)
  let r2 := r2Functor B B (arrowBimod B N₂)
  obtain ⟨C, q, δ₀, hd⟩ := distinguished_cocone_triangle f
  obtain ⟨θ, hθ⟩ := Triangle.yoneda_exact₂ _ hd g hfg
  change g = q ≫ θ at hθ
  have h1 : IsIso (r1.map θ) := by
    have : IsIso (r1.map q) := (Triangle.distinguished_iff_of_isZero₁ _
      (r1Functor_tFunctor_isZero B B (arrowBimod B N₂) U)).mp (r1.map_distinguished _ hd)
    have : IsIso (r1.map q ≫ r1.map θ) := by rw [← r1.map_comp, ← hθ]; exact hg
    exact IsIso.of_isIso_comp_left (r1.map q) _
  have h2 : IsIso (r2.map θ) := by
    let T := r2.mapTriangle.obj (Triangle.mk f q δ₀)
    have hT : T ∈ distTriang _ := r2.map_distinguished _ hd
    let j := biprod.lift (r2.map p) (r2.map g)
    let a := r2.map f ≫ r2.map p
    have ha : IsIso a := by dsimp only [a]; rw [← r2.map_comp]; exact hp
    have h0 : T.mor₃ = 0 := T.mor₃_eq_zero_of_mono₁ hT (mono_of_mono (r2.map f) (r2.map p))
    let φ : T ⟶ binaryBiproductTriangle (r2.obj Z) (r2.obj Y) :=
      Triangle.homMk _ _ a j (r2.map θ)
        (by
          change r2.map f ≫ j = a ≫ biprod.inl
          apply biprod.hom_ext
          · simp only [j, a, Category.assoc, biprod.lift_fst, biprod.inl_fst, Category.comp_id]
          · simp only [j, Category.assoc, biprod.lift_snd, biprod.inl_snd, comp_zero,
              ← r2.map_comp, hfg, r2.map_zero])
        (by
          change r2.map q ≫ r2.map θ = j ≫ biprod.snd
          rw [← r2.map_comp, ← hθ, biprod.lift_snd])
        (by rw [h0, zero_comp]; exact comp_zero.symm)
    exact isIso₃_of_isIso₁₂ φ hT (binaryBiproductTriangle_distinguished _ _) ha hpair
  have : IsIso θ := isIso_of_r1_r2_isIso θ h1 h2
  refine ⟨inv θ ≫ δ₀, isomorphic_distinguished _ hd _ ?_⟩
  exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso θ).symm
    (by simp) (by simp [hθ]) (by simp)

/-- **Triangle (1):** `t(r₂(Z' U)) —ι₂ U→ i(U) —φ₁ U→ L'(U) ⟶ t(r₂(Z' U))⟦1⟧` is distinguished. -/
theorem exists_triangle1 (U : derivedCategory' B) :
    ∃ δ : (LFunctor B N₂).obj U ⟶
        ((tFunctor B B (arrowBimod B N₂)).obj
          ((r2Functor B B (arrowBimod B N₂)).obj ((ZFunctor B N₂).obj U)))⟦(1 : ℤ)⟧,
      Triangle.mk (iota2 B N₂ U) ((phi1 B N₂).app U) δ ∈
        distTriang (derivedCategory' (arrowDGA B N₂)) := by
  let r2 := r2Functor B B (arrowBimod B N₂)
  refine exists_triangle_of_corners B N₂ _ _ ((phi2 B N₂).app U) (iota2_comp_phi1 B N₂ U) ?_ ?_ ?_
  · have := isIso_r1_phi1 B N₂
    exact NatIso.isIso_app_of_isIso (Functor.whiskerRight (phi1 B N₂) _) U
  · let adj := tAdjR2 B B (arrowBimod B N₂)
    have h : IsIso (adj.homEquiv _ _ (iota2 B N₂ U ≫ (phi2 B N₂).app U)) := by
      rw [adj.homEquiv_naturality_right]
      dsimp only [iota2, adj]
      rw [Equiv.apply_symm_apply, Category.assoc, ← r2I_iso_hom_snd B N₂ U,
        Iso.inv_hom_id_assoc, biprod.inr_snd]
      infer_instance
    change IsIso (adj.unit.app _ ≫ r2.map (iota2 B N₂ U ≫ (phi2 B N₂).app U)) at h
    exact IsIso.of_isIso_comp_left (adj.unit.app _) (r2.map (iota2 B N₂ U ≫ (phi2 B N₂).app U))
  · have h : biprod.lift (r2.map ((phi2 B N₂).app U)) (r2.map ((phi1 B N₂).app U)) =
        (r2I_iso_r2L_biprod_r2Z B N₂ U).hom ≫ (biprod.braiding _ _).hom := by
      apply biprod.hom_ext <;> simp [r2]
    rw [h]
    infer_instance

/-- **Triangle (3):** `t(U) —ι₁' U→ i(U) —φ₂ U→ Z'(U) ⟶ t(U)⟦1⟧` is distinguished. -/
theorem exists_triangle3 (U : derivedCategory' B) :
    ∃ δ : (ZFunctor B N₂).obj U ⟶ ((tFunctor B B (arrowBimod B N₂)).obj U)⟦(1 : ℤ)⟧,
      Triangle.mk (iota1 B N₂ U) ((phi2 B N₂).app U) δ ∈
        distTriang (derivedCategory' (arrowDGA B N₂)) := by
  refine exists_triangle_of_corners B N₂ _ _ ((phi1 B N₂).app U) (iota1_comp_phi2 B N₂ U)
    ?_ (isIso_r2_iota1_comp_phi1 B N₂ U) (isIso_r2_biprodLift B N₂ U)
  have := isIso_r1_phi2 B N₂
  exact NatIso.isIso_app_of_isIso (Functor.whiskerRight (phi2 B N₂) _) U

/-- If `L` is a section of the right adjoint and the adjunct of `a : I U ⟶ L U`
is invertible, composition with `a` identifies maps into `L W` with maps into `W`. -/
private lemma bijective_comp_section {C D : Type*} [Category* C] [Category* D]
    {I L : C ⥤ D} {R : D ⥤ C} (adj : I ⊣ R) (e : L ⋙ R ≅ 𝟭 C)
    {U W : C} (a : I.obj U ⟶ L.obj U) (ha : IsIso (adj.homEquiv _ _ a))
    {Y : D} (i : L.obj W ≅ Y) :
    Function.Bijective (fun g : U ⟶ W ↦ a ≫ L.map g ≫ i.hom) := by
  apply (Function.Bijective.of_comp_iff' (adj.homEquiv U Y).bijective _).mp
  have hb := ((Functor.FullyFaithful.id C).ofIso e.symm).map_bijective U W
  let j := (asIso (adj.homEquiv U _ a)).symm.homCongr (R.mapIso i)
  convert j.bijective.comp hb using 1
  funext g
  exact (adj.homEquiv_naturality_right a (L.map g ≫ i.hom)).trans
    (congrArg (adj.homEquiv _ _ a ≫ ·) (R.map_comp _ _))

/-- On maps to any object of the image of `L`, precomposition with the first
inclusion is bijective. Both Hom sets identify with the same Hom set in D(B). -/
lemma bijective_iota1 (U W : derivedCategory' B)
    {Y : derivedCategory' (arrowDGA B N₂)} (e : (LFunctor B N₂).obj W ≅ Y) :
    Function.Bijective (fun f : (iFunctor B B (arrowBimod B N₂)).obj U ⟶ Y ↦
      iota1 B N₂ U ≫ f) := by
  have hφ : IsIso ((iAdjR1 B B (arrowBimod B N₂)).homEquiv U _ ((phi1 B N₂).app U)) := by
    have := isIso_r1_phi1 B N₂
    have : IsIso ((r1Functor B B (arrowBimod B N₂)).map ((phi1 B N₂).app U)) :=
      NatIso.isIso_app_of_isIso (Functor.whiskerRight (phi1 B N₂) _) U
    change IsIso ((iAdjR1 B B (arrowBimod B N₂)).unit.app U ≫
      (r1Functor B B (arrowBimod B N₂)).map ((phi1 B N₂).app U))
    infer_instance
  apply (Function.Bijective.of_comp_iff _ (bijective_comp_section (iAdjR1 B B _)
    (r1CompLIso B N₂) _ hφ e)).mp
  simpa only [Function.comp_def, Category.assoc] using
    bijective_comp_section (tAdjR2 B B _) (r2CompLIso B N₂) _
      (isIso_tAdjR2_homEquiv_iota1_comp_phi1 B N₂ U) e

/-- **Key orthogonality:** `Hom_{D(T)}(Z'(U), L'(W)) = 0` for all `U, W : D(B)`. -/
theorem subsingleton_ZFunctor_LFunctor (U W : derivedCategory' B) :
    Subsingleton ((ZFunctor B N₂).obj U ⟶ (LFunctor B N₂).obj W) := by
  obtain ⟨δ, hdist⟩ := exists_triangle3 B N₂ U
  have h := (orthogonal_iff_bijective _ hdist ((LFunctor B N₂).obj W)).2
    (fun n ↦ bijective_iota1 B N₂ U (W⟦n⟧) (((LFunctor B N₂).commShiftIso n).app W))
  exact (((shiftFunctorZero _ ℤ).app _).homCongr (Iso.refl _)).subsingleton_congr.mp (h 0)

/-- If `Hom_B((U ⊗^L N₂)⟦1⟧, W) = 0`, then `Hom_T(s(U), L'(W)) = 0`. -/
lemma subsingleton_sFunctor_LFunctor_of_subsingleton (U W : derivedCategory' B)
    (hvan : Subsingleton (((derivedTensorFunctor N₂).obj U)⟦(1 : ℤ)⟧ ⟶ W)) :
    Subsingleton ((sFunctor B B (arrowBimod B N₂)).obj U ⟶ (LFunctor B N₂).obj W) := by
  obtain ⟨δ, hcan⟩ := exists_canonical_triangle B B (arrowBimod B N₂) ((ZFunctor B N₂).obj U)
  let eS : (sFunctor B B (arrowBimod B N₂)).obj
        ((r1Functor B B (arrowBimod B N₂)).obj ((ZFunctor B N₂).obj U)) ≅
      (sFunctor B B (arrowBimod B N₂)).obj U :=
    (sFunctor B B (arrowBimod B N₂)).mapIso ((r1CompZIso B N₂).app U)
  have hsubS : Subsingleton ((sFunctor B B (arrowBimod B N₂)).obj
      ((r1Functor B B (arrowBimod B N₂)).obj ((ZFunctor B N₂).obj U)) ⟶
      (LFunctor B N₂).obj W) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    have h1 : (r1AdjS B B (arrowBimod B N₂)).unit.app ((ZFunctor B N₂).obj U) ≫ f = 0 :=
      (subsingleton_ZFunctor_LFunctor B N₂ U W).elim _ _
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hcan f h1
    have hg0 : g = 0 := by
      let eSh : ((tFunctor B B (arrowBimod B N₂)).obj
            ((r2Functor B B (arrowBimod B N₂)).obj ((ZFunctor B N₂).obj U)))⟦(1 : ℤ)⟧ ≅
          (tFunctor B B (arrowBimod B N₂)).obj (((derivedTensorFunctor N₂).obj U)⟦(1 : ℤ)⟧) :=
        (((tFunctor B B (arrowBimod B N₂)).commShiftIso (1 : ℤ)).app _).symm ≪≫
          (tFunctor B B (arrowBimod B N₂)).mapIso
            ((CategoryTheory.shiftFunctor (derivedCategory' B) (1 : ℤ)).mapIso
              ((r2CompZIso B N₂).app U))
      have hsubT : Subsingleton ((tFunctor B B (arrowBimod B N₂)).obj
            (((derivedTensorFunctor N₂).obj U)⟦(1 : ℤ)⟧) ⟶ (LFunctor B N₂).obj W) := by
        let e : ((tFunctor B B (arrowBimod B N₂)).obj
              (((derivedTensorFunctor N₂).obj U)⟦(1 : ℤ)⟧) ⟶ (LFunctor B N₂).obj W) ≃
            (((derivedTensorFunctor N₂).obj U)⟦(1 : ℤ)⟧ ⟶ W) :=
          ((tAdjR2 B B (arrowBimod B N₂)).homEquiv _ ((LFunctor B N₂).obj W)).trans
            (homIsoRightEquiv (k := k) ((r2CompLIso B N₂).app W)).toEquiv
        exact e.injective.subsingleton
      exact ((homIsoLeftEquiv (k := k) eSh).injective.subsingleton).elim g 0
    rw [hg, hg0, comp_zero]
  exact (homIsoLeftEquiv (k := k) eS.symm).injective.subsingleton

end BiprodTriangular

end GorensteinSymmetry.Part5
