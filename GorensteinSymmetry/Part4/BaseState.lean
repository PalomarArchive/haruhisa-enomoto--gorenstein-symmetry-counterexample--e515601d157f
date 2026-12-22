module

public import GorensteinSymmetry.Part4.WindowCompare
public import GorensteinSymmetry.Part4.States
public import GorensteinSymmetry.Part4.LeftCells
public import GorensteinSymmetry.Part4.DirectedOpTensor
public import GorensteinSymmetry.Part4.FiniteHom
public import GorensteinSymmetry.Part4.WindowSimples
public import GorensteinSymmetry.Part4.PresPrecomp
public import GorensteinSymmetry.Part4.KProjLeft
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecomposition

/-! # The base state

Let `X₁ = win(P^∨)`, the window of the dual of the substitution bimodule. It is finite-dimensional
and K-projective on the right, and `X₁ ⊗_B U ≅ U ⊗_L P^∨` (`thetaWin`). Take a finite cell model
`X̃ → X₁` over `Bᵉ` and put `T₀ = Λ X̃`, the left dual. The cells have the duality property, so
`T₀` is K-projective on the right and `ε : X̃ → Hom_B(T₀, B)` is bijective. Hence the state `T₀`
has `X_{T₀} ≃ X̃ → X₁`, and its intertwining isomorphism comes from `thetaWin`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

/-! ### Precomposition on `Hom_B(-, B)` -/

section HomDual

variable {A B : DifferentialGradedAlgebra.{u, u} k} {T T' : Bimodule A B}

/-- Precomposition `Hom_B(T', B) → Hom_B(T, B)` with `f : T ⟶ T'`. -/
abbrev hdPre (f : T ⟶ T') :
    (homDualPresentation T').module ⟶ (homDualPresentation T).module :=
  precompHom f (homDualPresentation T') (homDualPresentation T)

lemma hdPre_val (f : T ⟶ T') {n : ℤ} (g : (homDualPresentation T').module.M)
    (hg : g ∈ (homDualPresentation T').module.grading n) (z : T.rightModule.M) :
    ((homDualPresentation T).homogeneousEquiv n
        ⟨(hdPre f).toFun g, (hdPre f).map_grading n g hg⟩).val z =
      ((homDualPresentation T').homogeneousEquiv n ⟨g, hg⟩).val (f.rightHom.toFun z) := by
  rw [precompHom_homogeneousEquiv f (homDualPresentation T') (homDualPresentation T) n ⟨g, hg⟩]
  rfl

lemma hdPre_hdPre (e : T ≅ T') (g : (homDualPresentation T).module.M) :
    (hdPre e.hom).toFun ((hdPre e.inv).toFun g) = g := by
  induction g using DirectSum.Decomposition.inductionOn (homDualPresentation T).module.grading with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous n g =>
    refine pres_eq_of_val (H := homDualPresentation T)
      ((hdPre e.hom).map_grading n _ ((hdPre e.inv).map_grading n _ g.2)) g.2 fun z ↦ ?_
    rw [hdPre_val e.hom _ ((hdPre e.inv).map_grading n _ g.2), hdPre_val]
    exact congrArg _ (congrArg (fun φ : T ⟶ T ↦ φ.rightHom.toFun z) e.hom_inv_id)

lemma bijective_hdPre (e : T ≅ T') : Function.Bijective (hdPre e.hom).toFun :=
  ⟨Function.LeftInverse.injective (g := (hdPre e.inv).toFun) (hdPre_hdPre e.symm),
    Function.RightInverse.surjective (g := (hdPre e.inv).toFun) (hdPre_hdPre e)⟩

/-- **`Hom_B(-, B)` carries an isomorphism of bimodules to one.** -/
def hdIso (e : T ≅ T') : homDualBimodule T' ≅ homDualBimodule T :=
  isoOfRightIso B A (Hom.isoOfBijective (hdPre e.hom) (bijective_hdPre e)) fun b y ↦ by
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply]
    | @homogeneous n a =>
      induction y using DirectSum.Decomposition.inductionOn
        (homDualBimodule T').rightModule.grading with
      | zero => rw [map_zero, map_zero, map_zero]
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
      | @homogeneous q y =>
        have hy' : (hdPre e.hom).toFun y.1 ∈ (homDualBimodule T).rightModule.grading q :=
          (hdPre e.hom).map_grading q _ y.2
        rw [← leftAction_val B A (homDualBimodule T') n q a y]
        change (hdPre e.hom).toFun _ = DifferentialGraded.leftActionTotal B A
          (homDualBimodule T).rightModule (homDualBimodule T).leftAction.val a.1
          ((⟨_, hy'⟩ : (homDualBimodule T).rightModule.grading q) : (homDualBimodule T).rightModule.M)
        rw [← leftAction_val B A (homDualBimodule T) n q a ⟨_, hy'⟩]
        refine pres_eq_of_val (H := homDualPresentation T) (n := q + n)
          ((hdPre e.hom).map_grading _ _ (homDualSmul T' a y).2) (homDualSmul T a ⟨_, hy'⟩).2
          fun z ↦ ?_
        refine (hdPre_val e.hom (homDualSmul T' a y).1 (homDualSmul T' a y).2 z).trans ?_
        change ((homDualPresentation T').homogeneousEquiv (q + n) (homDualSmul T' a y)).val _ =
          ((homDualPresentation T).homogeneousEquiv (q + n) (homDualSmul T a ⟨_, hy'⟩)).val z
        induction z using DirectSum.Decomposition.inductionOn T.rightModule.grading with
        | zero => simp only [map_zero]
        | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | @homogeneous p z =>
          rw [homDualBimodule_action_apply T n q p a ⟨_, hy'⟩ z,
            homDualBimodule_action_apply T' n q p a y
              ⟨e.hom.rightHom.toFun z, e.hom.rightHom.map_grading p z z.2⟩]
          exact congrArg _ (hdPre_val e.hom y.1 y.2 z.1).symm

end HomDual

variable (D : RelationBlockData k)

/-! ### The dual basis of `P^∨` -/

/-- The dual basis of `P^∨`: the idempotents `e_α` of its summands `e_α L`. -/
def dualBasisP : DualBasis D.S_L.P_T_dual where
  ι := Σ v : D.L.V, CopyIdx D.L D.S_L.mult v
  b x := D.S_L.basisElemDual x.1 x.2
  b_mem x := D.S_L.basisElemDual_mem_zero x.1 x.2
  b_d x := D.S_L.basisElemDual_d x.1 x.2
  c x :=
    { toFun := fun y ↦ ((show DGMatrixSubst.DualCarrier D.S_L from y) x.1 x.2).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  c_mem x _ _ hy := hy x.1 x.2
  c_d _ _ := rfl
  c_smul _ _ _ := rfl
  sum_eq y := by
    refine (Fintype.sum_sigma _).trans ((Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl
      fun α _ ↦ ?_).trans (D.S_L.dualCarrier_eq_sum_basisElemDual y).symm)
    rfl

/-! ### Generalities -/

section General

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- An isomorphism of bimodules, on right modules. -/
def rIso {M N : Bimodule A B} (e : M ≅ N) : M.rightModule ≅ N.rightModule where
  hom := e.hom.rightHom
  inv := e.inv.rightHom
  hom_inv_id := congrArg (fun f : M ⟶ M ↦ f.rightHom) e.hom_inv_id
  inv_hom_id := congrArg (fun f : N ⟶ N ↦ f.rightHom) e.inv_hom_id

/-- The derived tensor functors of a quasi-isomorphism of bimodules are isomorphic. -/
def dtIsoOfQI {M N : Bimodule A B} (f : M ⟶ N)
    (hf : QuasiIso ((forgetToCochainComplex B).map f.rightHom)) :
    derivedTensorFunctor M ≅ derivedTensorFunctor N :=
  haveI := Part5.isIso_derivedTensorNatTrans_of_quasiIso f hf
  asIso (derivedTensorNatTrans f)

lemma quasiIso_of_iso {M N : Bimodule A B} (e : M ≅ N) :
    QuasiIso ((forgetToCochainComplex B).map e.hom.rightHom) := by
  change QuasiIso ((forgetToCochainComplex B).map (rIso e).hom)
  infer_instance

lemma quasiIso_of_bijective {M N : Bimodule A B} (f : M ⟶ N)
    (hf : Function.Bijective f.rightHom.toFun) :
    QuasiIso ((forgetToCochainComplex B).map f.rightHom) := by
  change QuasiIso ((forgetToCochainComplex B).map (Hom.isoOfBijective f.rightHom hf).hom)
  infer_instance

/-- **Cell modules over a finite-dimensional algebra are finite-dimensional.** -/
lemma IsCell.finiteDimensional {C : DifferentialGradedAlgebra.{u, u} k} [FiniteDimensional k C.A]
    {E : Idems C} {M : DifferentialGradedModule.{u, u, u} C} (h : IsCell E M) :
    FiniteDimensional k M.M := by
  induction h with
  | zero M hM =>
    exact Module.Finite.of_injective (0 : M.M →ₗ[k] k) fun a b _ ↦ Subsingleton.elim a b
  | proj x =>
    exact Module.Finite.of_injective ((𝟙 (regularModule C) - E.leftMul x).kernelι).toFun
      fun a b h ↦ Subtype.ext h
  | ofShift n _ hM => exact hM
  | cone f _ _ hM hN => exact Module.Finite.equiv (DifferentialGradedModule.cone f).coordinates.symm
  | iso e _ hM =>
    exact Module.Finite.of_surjective e.hom.toFun fun y ↦
      ⟨e.inv.toFun y, LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e.inv_hom_id) y⟩

/-- `Good` at the shift `0`. -/
theorem good_of_good' {Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B)} (h : Good' Z) :
    Good (ofTensorModule A B Z) :=
  Good.of_retract
    (tmL (Z := Z) (Z' := shift Z 0) LinearMap.id
      (fun q x hx ↦ by change x ∈ Z.grading (q + 0); rwa [add_zero])
      (fun _ _ _ _ ↦ rfl)
      (fun x ↦ by
        change Z.d x = (0 : ℤ).negOnePow • Z.d x
        rw [Int.negOnePow_zero, one_smul]))
    (tmL (Z := shift Z 0) (Z' := Z) LinearMap.id
      (fun q x hx ↦ by change x ∈ Z.grading (q + 0) at hx; rwa [add_zero] at hx)
      (fun _ _ _ _ ↦ rfl)
      (fun x ↦ by
        change (0 : ℤ).negOnePow • Z.d x = Z.d x
        rw [Int.negOnePow_zero, one_smul]))
    (fun _ ↦ rfl) (h 0)

end General

/-! ### The cell model of `win(P^∨)` -/

/-- The directed structure of the window. -/
abbrev DSw : DirectedStructure (dga D.L.toDGA) :=
  (FreeGradedQuiverPathData.vertexData D.L).windowDirected

instance : FiniteDimensional k (dga D.L.toDGA).A := (DSw D).findim

/-- `win(P^∨)`. -/
abbrev winP : Bimodule (dga D.L.toDGA) (dga D.L.toDGA) := winBim D.S_L.P_T_dual

instance : FiniteDimensional k (winP D).rightModule.M := WinCmp.finiteDimensional_win (dualBasisP D)

lemma exists_cellModel : ∃ (M : DifferentialGradedModule.{u, u, u}
    (tensorAlgebra (dga D.L.toDGA) (dga D.L.toDGA)))
    (f : M ⟶ toTensorModule _ _ (winP D)), IsCell (DSw D).envelope.toIdems M ∧
      QuasiIso ((forgetToCochainComplex _).map f) := by
  have : FiniteDimensional k (toTensorModule _ _ (winP D)).M :=
    inferInstanceAs (FiniteDimensional k (winP D).rightModule.M)
  obtain ⟨M, hM, ⟨e⟩⟩ := (DSw D).envelope.cellObj_of_finiteDimensional
    (toTensorModule _ _ (winP D))
  obtain ⟨f, hf⟩ := hM.exists_map_eq e.hom
  refine ⟨M, f, hM, (isIso_q_map_toHomotopyCategory_map_iff _ f).1 ?_⟩
  change IsIso ((toDerivedCategory' _).map f)
  rw [hf]
  infer_instance

/-- The cell model `X̃` of `win(P^∨)` over `Bᵉ`. -/
def cellM : DifferentialGradedModule.{u, u, u} (tensorAlgebra (dga D.L.toDGA) (dga D.L.toDGA)) :=
  (exists_cellModel D).choose

/-- The quasi-isomorphism `X̃ → win(P^∨)`. -/
def cellF : cellM D ⟶ toTensorModule _ _ (winP D) := (exists_cellModel D).choose_spec.choose

lemma isCell_cellM : IsCell (DSw D).envelope.toIdems (cellM D) :=
  (exists_cellModel D).choose_spec.choose_spec.1

lemma quasiIso_cellF : QuasiIso ((forgetToCochainComplex _).map (cellF D)) :=
  (exists_cellModel D).choose_spec.choose_spec.2

/-- `X̃` as a bimodule. -/
abbrev cellB : Bimodule (dga D.L.toDGA) (dga D.L.toDGA) := ofTensorModule _ _ (cellM D)

instance : FiniteDimensional k (tensorAlgebra (dga D.L.toDGA) (dga D.L.toDGA)).A :=
  (DSw D).envelope.findim

instance : FiniteDimensional k (cellM D).M := (isCell_cellM D).finiteDimensional

lemma good_cellB : Good (cellB D) := good_of_good' (good'_of_isCell (isCell_cellM D))

/-- The bimodule quasi-isomorphism `X̃ → win(P^∨)`. -/
def cellFB : cellB D ⟶ winP D :=
  ofTensorHom _ _ (cellF D) ≫ (ofTensorModuleToTensorModuleIso _ _ (winP D)).hom

lemma quasiIso_cellFB :
    QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map (cellFB D).rightHom) := by
  have h1 : QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
      (ofTensorHom _ _ (cellF D)).rightHom) := quasiIso_cellF D
  have h2 := quasiIso_of_iso (ofTensorModuleToTensorModuleIso _ _ (winP D))
  change QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
    ((ofTensorHom _ _ (cellF D)).rightHom ≫
      (ofTensorModuleToTensorModuleIso _ _ (winP D)).hom.rightHom))
  rw [Functor.map_comp]
  infer_instance

/-! ### The base state -/

/-- `T₀ = Λ X̃`. -/
abbrev Tb : Bimodule (dga D.L.toDGA) (dga D.L.toDGA) := lDual (cellB D)

instance : FiniteDimensional k (Tb D).rightModule.M := by
  have : FiniteDimensional k (opBim (cellB D)).rightModule.M :=
    inferInstanceAs (FiniteDimensional k (cellM D).M)
  have : FiniteDimensional k (regularBimodule (oppAlgebra (dga D.L.toDGA))).rightModule.M :=
    LinearEquiv.finiteDimensional (DifferentialGradedAlgebra.opposite k (dga D.L.toDGA)).equiv.symm
  exact HomModuleData.finiteDimensional (lPres (cellB D))

/-- The base state, `T₀ = Λ X̃` read over `Bᵉ`. -/
def state₀ : State D where
  Z := toTensorModule _ _ (Tb D)
  kproj := kProj_of_iso (rIso (ofTensorModuleToTensorModuleIso _ _ (Tb D))) (good_cellB D).1
  compact := by
    have : FiniteDimensional k
        (ofTensorModule _ _ (toTensorModule _ _ (Tb D))).rightModule.M :=
      inferInstanceAs (FiniteDimensional k (Tb D).rightModule.M)
    exact (DSw D).isCompactObject_of_finiteDimensional _

/-- `X_{T₀} ≅ Hom_B(Λ X̃, B)`. -/
def xIso₀ : derivedTensorFunctor (state₀ D).X ≅ derivedTensorFunctor (homDualBimodule (Tb D)) :=
  (dtIsoOfQI _ (quasiIso_of_iso (hdIso (ofTensorModuleToTensorModuleIso _ _ (Tb D))))).symm

/-- **`G_{T₀} ⋙ π ≅ π ⋙ G`.** -/
def theta₀ : derivedTensorFunctor (state₀ D).X ⋙ derivedTensorFunctor (colsB D.L.toDGA) ≅
    derivedTensorFunctor (colsB D.L.toDGA) ⋙ substG D :=
  Functor.isoWhiskerRight (xIso₀ D ≪≫
      (dtIsoOfQI (eps (cellB D)) (quasiIso_of_bijective _ (good_cellB D).2)).symm ≪≫
      dtIsoOfQI (cellFB D) (quasiIso_cellFB D)) (derivedTensorFunctor (colsB D.L.toDGA)) ≪≫
    WinCmp.thetaWin (dualBasisP D)

end GorensteinSymmetry.Part4

end
