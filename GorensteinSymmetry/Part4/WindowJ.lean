module

public import GorensteinSymmetry.Part4.WindowResolution
public import GorensteinSymmetry.Part5.ArrowGluing
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # The right adjoint of the window localization is fully faithful

For `B = Window.dga L` and `U = colsB L`, the right adjoint `j = RHom_L(U, -)` of
`π = - ⊗^L_B U` is derived tensor with the rows bimodule `L³`. When `L` is a free graded quiver
dga with generators in degrees `≥ -2`, the window resolution of the rows gives `π ∘ j ≅ 𝟭`, so the
counit of `π ⊣ j` is an isomorphism. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded.Bimodule
open scoped DirectSum

namespace GorensteinSymmetry.Part4

open Part23 Part5

universe u

variable {k : Type u} [Field k] (L : DifferentialGradedAlgebra.{u, u} k)

/-! ### Rows as the dual of columns -/

section RowsDual

/-- Pairing a row with a column. -/
def rowPair (r : Fin 3 → L.A) : (Fin 3 → L.A) →ₗ[k] L.A where
  toFun u := ∑ h, r h * u h
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

lemma rowPair_apply (r : Fin 3 → L.A) (u : Fin 3 → L.A) : rowPair L r u = ∑ h, r h * u h := rfl

/-- The unit column. -/
def unitCol (h : Fin 3) : Fin 3 → L.A := Pi.single h 1

lemma unitCol_mem (h : Fin 3) : unitCol L h ∈ (colsBase L).grading 0 := fun j ↦ by
  change Pi.single (M := fun _ : Fin 3 ↦ L.A) h 1 j ∈ L.grading 0
  by_cases hj : j = h
  · subst hj; rw [Pi.single_eq_same]; exact SetLike.GradedOne.one_mem
  · rw [Pi.single_eq_of_ne hj]; exact zero_mem _

lemma rowPair_unitCol (r : Fin 3 → L.A) (h : Fin 3) : rowPair L r (unitCol L h) = r h := by
  rw [rowPair_apply, Finset.sum_eq_single h]
  · change r h * Pi.single (M := fun _ : Fin 3 ↦ L.A) h 1 h = r h
    rw [Pi.single_eq_same, mul_one]
  · intro j _ hj
    change r j * Pi.single (M := fun _ : Fin 3 ↦ L.A) h 1 j = 0
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro hh; exact absurd (Finset.mem_univ h) hh

lemma col_eq_sum (u : Fin 3 → L.A) :
    (u : (colsBase L).M) = ∑ h, MulOpposite.op (u h) • (unitCol L h : (colsBase L).M) := by
  funext j
  change u j = ∑ h, (MulOpposite.op (u h) • (unitCol L h : (colsBase L).M)) j
  rw [Finset.sum_eq_single j]
  · change u j = Pi.single (M := fun _ : Fin 3 ↦ L.A) j 1 j * u j
    rw [Pi.single_eq_same, one_mul]
  · intro h _ hh
    change Pi.single (M := fun _ : Fin 3 ↦ L.A) h 1 j * u h = 0
    rw [Pi.single_eq_of_ne (Ne.symm hh), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ j) hh

/-- A homogeneous row as a homogeneous map out of the columns. -/
def rowHom {n : ℤ} (r : (rowsMod (regularModule L)).grading n) :
    HomogeneousMap L (colsB L).rightModule (regularModule L) n :=
  ⟨rowPair L r.1, fun p x hx ↦ by
      change ∑ h, r.1 h * x h ∈ L.grading (p + n)
      rw [add_comm]
      exact Submodule.sum_mem _ fun h _ ↦ SetLike.mul_mem_graded (r.2 h) (hx h),
    fun b x ↦ by
      change ∑ h, r.1 h * (x h * b) = (∑ h, r.1 h * x h) * b
      simp only [Finset.sum_mul, mul_assoc]⟩

lemma rowHom_val {n : ℤ} (r : (rowsMod (regularModule L)).grading n) :
    (rowHom L r).val = rowPair L r.1 := rfl

/-- A homogeneous map out of the columns as a row. -/
def homRow {n : ℤ} (f : HomogeneousMap L (colsB L).rightModule (regularModule L) n) :
    (rowsMod (regularModule L)).grading n :=
  ⟨fun h ↦ f.val (unitCol L h), fun h ↦ by
    have := f.property.1 0 (unitCol L h) (unitCol_mem L h)
    rwa [zero_add] at this⟩

lemma homRow_rowHom {n : ℤ} (r : (rowsMod (regularModule L)).grading n) :
    homRow L (rowHom L r) = r :=
  Subtype.ext (funext fun h ↦ rowPair_unitCol L r.1 h)

lemma rowHom_homRow {n : ℤ} (f : HomogeneousMap L (colsB L).rightModule (regularModule L) n) :
    rowHom L (homRow L f) = f := by
  refine Subtype.ext (LinearMap.ext fun u ↦ ?_)
  change ∑ h, f.val (unitCol L h) * u h = f.val u
  refine Eq.symm ((congrArg f.val (col_eq_sum L u)).trans ((map_sum f.val _ _).trans ?_))
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  exact f.property.2 _ _

/-- The rows as a presentation of the dual of the columns. -/
def rowsHomData : HomModuleData (Window.dga L) L (colsB L).rightModule (regularModule L)
    (colsB L).leftAction where
  module := rowsMod (regularModule L)
  homogeneousEquiv n :=
    { toFun := rowHom L
      invFun := homRow L
      left_inv := homRow_rowHom L
      right_inv := rowHom_homRow L
      map_add' r s := Subtype.ext (LinearMap.ext fun u ↦ by
        change ∑ h, (r.1 h + s.1 h) * u h = ∑ h, r.1 h * u h + ∑ h, s.1 h * u h
        simp only [add_mul, Finset.sum_add_distrib])
      map_smul' c r := Subtype.ext (LinearMap.ext fun u ↦ by
        change ∑ h, (c • r.1 h) * u h = c • ∑ h, r.1 h * u h
        simp only [smul_mul_assoc, Finset.smul_sum]) }
  map_d n r := by
    refine homogeneousMap_ext fun p x ↦ ?_
    change ∑ h, L.d (r.1 h) * x.1 h =
      L.d (∑ h, r.1 h * x.1 h) - DifferentialGraded.gradedSign k n • ∑ h, r.1 h * L.d (x.1 h)
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [L.leibniz n p _ _ (r.2 h) (x.2 h), ← Int.cast_smul_eq_zsmul k,
      DifferentialGraded.intCast_negOnePow, add_sub_cancel_right]
  map_smul n m p r a x := by
    change ∑ h, (∑ i, MulOpposite.op (Window.mat a.1 i h) • r.1 i) * x.1 h =
      ∑ i, r.1 i * ∑ h, Window.mat a.1 i h * x.1 h
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    change (r.1 i * Window.mat a.1 i h) * x.1 h = _
    rw [mul_assoc]

lemma leftActionTotal_rowsB (a : L.A) (y : (rowsB L).rightModule.M) :
    DifferentialGraded.leftActionTotal L (Window.dga L) (rowsB L).rightModule
      (rowsB L).leftAction.val a y =
      DistribSMul.toAddMonoidHom (Fin 3 → L.A) a y := by
  induction a using DirectSum.Decomposition.inductionOn L.grading with
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact funext fun h ↦ (zero_mul _).symm
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, h₁, h₂]
    exact funext fun h ↦ (add_mul _ _ _).symm
  | @homogeneous n a =>
    exact leftActionTotal_eq_of (rowsB L) a (DistribSMul.toAddMonoidHom (Fin 3 → L.A) a.1)
      (fun q y ↦ rfl) y

/-- **Rows are the dual of columns**, as `(L, B)`-bimodules. -/
def rowsDualIso : rowsB L ≅ homDualBimodule (colsB L) :=
  isoOfRightIso L (Window.dga L) (HomModuleData.compare (rowsHomData L)
      (homDualPresentation (colsB L))) fun a y ↦ by
    induction a using DirectSum.Decomposition.inductionOn L.grading with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply]
    | @homogeneous n a =>
      induction y using DirectSum.Decomposition.inductionOn (rowsB L).rightModule.grading with
      | zero => rw [map_zero, map_zero, map_zero]
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
      | @homogeneous q y =>
        set e := HomModuleData.compare (rowsHomData L) (homDualPresentation (colsB L))
        rw [← leftAction_val L (Window.dga L) (rowsB L) n q a y]
        change e.hom.toFun _ = DifferentialGraded.leftActionTotal L (Window.dga L)
          (homDualBimodule (colsB L)).rightModule (homDualBimodule (colsB L)).leftAction.val a.1
          (e.hom.gradedMap q y).1
        rw [← leftAction_val L (Window.dga L) (homDualBimodule (colsB L)) n q a (e.hom.gradedMap q y)]
        refine congrArg Subtype.val (?_ : e.hom.gradedMap (q + n) _ = homDualSmul (colsB L) a _)
        apply ((homDualPresentation (colsB L)).homogeneousEquiv (q + n)).injective
        refine (HomModuleData.compare_homogeneousEquiv (rowsHomData L) (homDualPresentation (colsB L))
          (q + n) _).trans ?_
        refine homogeneousMap_ext fun p x ↦ ?_
        refine Eq.trans ?_ (homDualBimodule_action_apply (colsB L) n q p a _ x).symm
        refine Eq.trans ?_ (congrArg (fun g : HomogeneousMap L (colsB L).rightModule (regularModule L) q ↦
          a.1 * g.val x.1) (HomModuleData.compare_homogeneousEquiv (rowsHomData L)
            (homDualPresentation (colsB L)) q y)).symm
        change ∑ h, (a.1 * y.1 h) * x.1 h = a.1 * ∑ h, y.1 h * x.1 h
        rw [Finset.mul_sum]
        simp only [mul_assoc]

end RowsDual

/-- `π B ≅ U` is compact. -/
lemma isCompactObject_π_regular :
    IsCompactObject.{u} ((derivedTensorFunctor (colsB L)).obj
      ((toDerivedCategory' (Window.dga L)).obj (regularModule (Window.dga L)))) :=
  isCompactObject_of_iso (derivedTensorRegularIso (colsB L)) (isCompactObject_colsBase L)

/-! ### `π ∘ j ≅ 𝟭` -/

section Counit

/-- `j` is derived tensor with the rows. -/
def jIsoRows : jFun L ≅ derivedTensorFunctor (rowsB L) :=
  (jIsoHomDual L).symm ≪≫
    haveI : IsIso (derivedTensorNatTrans (rowsDualIso L).inv) :=
      isIso_derivedTensorNatTrans_of_quasiIso _ (by
        change QuasiIso ((forgetToCochainComplex (Window.dga L)).map
          (HomModuleData.compare (rowsHomData L) (homDualPresentation (colsB L))).inv)
        infer_instance)
    asIso (derivedTensorNatTrans (rowsDualIso L).inv)

variable {T : FreeGradedQuiverDGA k} (hT : ∀ g, -2 ≤ T.deg g)

/-- **`π ∘ j ≅ 𝟭`** for the window of a free graded quiver dga with generators in degrees
`≥ -2`. -/
def jCompπIso : jFun T.toDGA ⋙ derivedTensorFunctor (colsB T.toDGA) ≅ 𝟭 _ :=
  haveI : IsIso (derivedTensorNatTrans (resAug hT)) :=
    isIso_derivedTensorNatTrans_of_quasiIso _ (quasiIso_resAugRight hT)
  haveI : IsIso (derivedTensorNatTrans (resColsAug hT)) :=
    isIso_derivedTensorNatTrans_of_quasiIso _ (quasiIso_resColsAug hT)
  Functor.isoWhiskerRight (jIsoRows T.toDGA ≪≫ (asIso (derivedTensorNatTrans (resAug hT))).symm)
      (derivedTensorFunctor (colsB T.toDGA)) ≪≫
    derivedTensorFunctorCompTensorIso_local (resBimod hT) (colsB T.toDGA)
      (isIso_derivedTensorFunctorCounit_resRight hT (colsB T.toDGA)) ≪≫
    asIso (derivedTensorNatTrans (resColsAug hT)) ≪≫ derivedTensorRegularRightIdIso T.toDGA

/-- **The counit of `π ⊣ j` is an isomorphism**: `j` is fully faithful. -/
theorem isIso_adjπ_counit (hT : ∀ g, -2 ≤ T.deg g) : IsIso (adjπ T.toDGA).counit :=
  (adjπ T.toDGA).isIso_counit_of_iso (jCompπIso hT)

end Counit

end GorensteinSymmetry.Part4
