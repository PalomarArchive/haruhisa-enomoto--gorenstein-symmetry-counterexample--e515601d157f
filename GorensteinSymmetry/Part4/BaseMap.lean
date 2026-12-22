module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import GorensteinSymmetry.Part4.BaseState
public import GorensteinSymmetry.Part4.EvBimod
public import GorensteinSymmetry.Part4.RowsCounit
public import GorensteinSymmetry.Part4.EvalBimod
public import GorensteinSymmetry.Part4.LeftFreeCompact
public import GorensteinSymmetry.Part4.WindowSecondAssembly

/-! # The base map `α₀ : E₀ → Ω`

`Ω = Q(rows(L))` over `Lᵒᵖ ⊗ B`. Let `s : Ṽ → V` be a K-projective resolution of `V = rows(P_T)`
and `K = Ṽ ⊗_B win(P^∨)`. Then
* `κ : Ṽ ⊗_B X̃ → Hom_B(T₀, V)` (evaluation, then `Hom(T₀, s)`) is a quasi-isomorphism;
* `c : K ⊗_B U ≅ Ṽ ⊗ (U ⊗ P^∨) ≅ (Ṽ ⊗ U) ⊗ P^∨ → P_T ⊗ P^∨ → L` is a quasi-isomorphism;
* `α₀ = Q(κ)⁻¹ ≫ Q((Ṽ ⊗ X̃ → K) ≫ adjK c)`, and `π(res α₀)` is invertible. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23 Window WinCmp

universe u

variable {k : Type u} [Field k] (D : RelationBlockData k)

/-! ### The resolution `Ṽ → V` -/

lemma exists_resV : ∃ (P : DifferentialGradedModule.{u, u, u}
    (tensorAlgebra D.L.toDGA (dga D.L.toDGA))) (f : P ⟶ toTensorModule _ _ (Vb D)),
      QuasiIso ((forgetToCochainComplex _).map f) ∧
        (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj P) :=
  exists_quasiIso_leftOrthogonal_acyclic _ _

/-- `Ṽ` over `Lᵒᵖ ⊗ B`. -/
def PV : DifferentialGradedModule.{u, u, u} (tensorAlgebra D.L.toDGA (dga D.L.toDGA)) :=
  (exists_resV D).choose

/-- The resolution `Ṽ → V`. -/
def sV : PV D ⟶ toTensorModule _ _ (Vb D) := (exists_resV D).choose_spec.choose

lemma quasiIso_sV : QuasiIso ((forgetToCochainComplex _).map (sV D)) :=
  (exists_resV D).choose_spec.choose_spec.1

lemma kProj_PV : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj (PV D)) :=
  (exists_resV D).choose_spec.choose_spec.2

/-- `Ṽ` as an `(L, B)`-bimodule. -/
abbrev Vt : Bimodule D.L.toDGA (dga D.L.toDGA) := ofTensorModule _ _ (PV D)

lemma kProj_Vt : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj (Vt D).rightModule) :=
  kProj_restrict (kProj_PV D)

/-- The bimodule resolution `Ṽ → V`. -/
def sB : Vt D ⟶ Vb D := ofTensorHom _ _ (sV D) ≫ (ofTensorModuleToTensorModuleIso _ _ (Vb D)).hom

lemma quasiIso_sB : QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map (sB D).rightHom) := by
  have h1 : QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
      (ofTensorHom _ _ (sV D)).rightHom) := quasiIso_sV D
  have h2 := quasiIso_of_iso (ofTensorModuleToTensorModuleIso _ _ (Vb D))
  change QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
    ((ofTensorHom _ _ (sV D)).rightHom ≫
      (ofTensorModuleToTensorModuleIso _ _ (Vb D)).hom.rightHom))
  rw [Functor.map_comp]
  infer_instance

/-! ### The evaluation chain `κ` -/

/-- `X̃ → X_{T₀}`, bijective. -/
def xiB : cellB D ⟶ (state₀ D).X :=
  eps (cellB D) ≫ (hdIso (ofTensorModuleToTensorModuleIso _ _ (Tb D))).hom

lemma quasiIso_xiB : QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map (xiB D).rightHom) := by
  have h1 := quasiIso_of_bijective (eps (cellB D)) (good_cellB D).2
  have h2 := quasiIso_of_iso (hdIso (ofTensorModuleToTensorModuleIso _ _ (Tb D)))
  change QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
    ((eps (cellB D)).rightHom ≫
      (hdIso (ofTensorModuleToTensorModuleIso _ _ (Tb D))).hom.rightHom))
  rw [Functor.map_comp]
  infer_instance

/-- **`κ : Ṽ ⊗_B X̃ → Hom_B(T₀, V)`.** -/
def kappa : compTensor (Vt D) (cellB D) ⟶ homBimod (state₀ D).T (Vb D) :=
  compTensorRight (Vt D) (xiB D) ≫ evalBim (state₀ D).T (Vt D) ≫ homPost (sB D)

lemma quasiIso_kappa :
    QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map (kappa D).rightHom) := by
  have h1 : QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
      (compTensorRight (Vt D) (xiB D)).rightHom) :=
    quasiIso_tensorHomOfBimoduleHom_of_leftOrthogonal (xiB D) (quasiIso_xiB D) (kProj_Vt D)
  have h2 : QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
      (evalBim (state₀ D).T (Vt D)).rightHom) :=
    quasiIso_evalHom (state₀ D).T (state₀ D).kproj (state₀ D).compact _ (kProj_Vt D)
  have h3 := quasiIso_homPost (T := (state₀ D).T) (sB D) (state₀ D).kproj (quasiIso_sB D)
  change QuasiIso ((forgetToCochainComplex (dga D.L.toDGA)).map
    ((compTensorRight (Vt D) (xiB D)).rightHom ≫ (evalBim (state₀ D).T (Vt D)).rightHom ≫
      (homPost (sB D)).rightHom))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-! ### The pairing `c : K ⊗_B U → L` -/

/-- `K = Ṽ ⊗_B win(P^∨)`. -/
abbrev KB : Bimodule D.L.toDGA (dga D.L.toDGA) := compTensor (Vt D) (winP D)

lemma kProj_KB : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj (KB D).rightModule) :=
  kProj_compTensor (winP D) (leftOrthogonal_win (dualBasisP D)) (kProj_Vt D)

/-- `q : Ṽ ⊗_B U → P_T`. -/
def qB : compTensor (Vt D) (colsB D.L.toDGA) ⟶ D.S_L.P_T :=
  compTensorLeft (sB D) (colsB D.L.toDGA) ≫ rho D.S_L.P_T

/-- **`c : K ⊗_B U → L`.** -/
def cB : compTensor (KB D) (colsB D.L.toDGA) ⟶ regularRight D.L.toDGA.idHom :=
  (assocBim (Vt D) (winP D) (colsB D.L.toDGA)).inv ≫
    compTensorRight (Vt D) (phiIso (dualBasisP D)).hom ≫
    (assocBim (Vt D) (colsB D.L.toDGA) D.S_L.P_T_dual).hom ≫
    compTensorLeft (qB D) D.S_L.P_T_dual ≫ ev D.S_L

lemma isIso_derivedAdj_counit : IsIso D.S_L.derivedAdj.counit :=
  D.S_L.derivedAdj.counit_isIso_of_R_fully_faithful

lemma quasiIso_cB : QuasiIso ((forgetToCochainComplex D.L.toDGA).map (cB D).rightHom) := by
  have hε := isIso_adjπ_counit D.L_deg_ge
  have hq := quasiIso_comp_rho hε (kProj_Vt D) (sB D) (quasiIso_sB D)
  have hN : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj
      (compTensor (Vt D) (colsB D.L.toDGA)).rightModule) :=
    kProj_compTensor (colsB D.L.toDGA) (leftOrthogonal_colsBase D.L.toDGA) (kProj_Vt D)
  have h5 := quasiIso_comp_ev D.S_L (isIso_derivedAdj_counit D) hN (qB D) hq
  have h1 := quasiIso_of_iso (assocBim (Vt D) (winP D) (colsB D.L.toDGA)).symm
  have h2 := quasiIso_of_iso (compTensorRightIso (Vt D) (phiIso (dualBasisP D)))
  have h3 := quasiIso_of_iso (assocBim (Vt D) (colsB D.L.toDGA) D.S_L.P_T_dual)
  change QuasiIso ((forgetToCochainComplex D.L.toDGA).map
    ((assocBim (Vt D) (winP D) (colsB D.L.toDGA)).symm.hom.rightHom ≫
      (compTensorRightIso (Vt D) (phiIso (dualBasisP D))).hom.rightHom ≫
      (assocBim (Vt D) (colsB D.L.toDGA) D.S_L.P_T_dual).hom.rightHom ≫
      (compTensorLeft (qB D) D.S_L.P_T_dual ≫ ev D.S_L).rightHom))
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

/-! ### `Ω` and `α₀` -/

/-- `L` is finite free on the left over itself. -/
def leftFreeReg : LeftFreeData (regularRight D.L.toDGA.idHom) Unit where
  i := LinearMap.pi fun _ ↦ LinearMap.id
  r := LinearMap.proj ()
  r_i _ := rfl
  i_mem _ _ hx _ := hx
  r_mem _ _ hf := hf ()
  i_d _ _ := rfl
  r_d _ := rfl
  i_l a x _ := leftActionTotal_regularRight a x
  r_l a f := (leftActionTotal_regularRight a (f ())).symm

/-- `rows(L)`, an `(L, B)`-bimodule. -/
abbrev RL : Bimodule D.L.toDGA (dga D.L.toDGA) := rowsBim (regularRight D.L.toDGA.idHom)

/-- **`Ω = Q(rows(L))`.** -/
abbrev Ω₀ : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA)) :=
  (toDerivedCategory' _).obj ((tensorFunctor _ _).obj (RL D))

lemma hΩ₀ : kernOrth D.L.toDGA ((resB_LB D.L.toDGA (dga D.L.toDGA)).obj (Ω₀ D)) :=
  (kernOrth D.L.toDGA).prop_of_iso (resTensorIso (RL D)).symm
    (kernOrth_rowsMod (regularRight D.L.toDGA.idHom).rightModule)

lemma hΩc₀ : IsCompactObject.{u} (Ω₀ D) :=
  isCompactObject_of_leftFree (DSw D) (leftFreeReg D).rows

/-- The map `Ṽ ⊗ X̃ → rows(L)`. -/
def betaB : compTensor (Vt D) (cellB D) ⟶ RL D :=
  compTensorRight (Vt D) (cellFB D) ≫ adjK (cB D)

instance : IsIso ((toDerivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))).map
    ((tensorFunctor _ _).map (kappa D))) :=
  (isIso_q_map_toHomotopyCategory_map_iff _ _).2 (quasiIso_kappa D)

/-- **`α₀ : E₀ → Ω`.** -/
def alpha₀ : (state₀ D).E ⟶ Ω₀ D :=
  inv ((toDerivedCategory' _).map ((tensorFunctor _ _).map (kappa D))) ≫
    (toDerivedCategory' _).map ((tensorFunctor _ _).map (betaB D))

/-- **`E₀` is compact**: `E₀ ≅ Q(Ṽ ⊗_B X̃) ≅ Φ_Ṽ(Q X̃)`. -/
lemma hE₀ : IsCompactObject.{u} (state₀ D).E := by
  have hsA : QuasiIso ((forgetToCochainComplex _).map
      ((restrictScalarsFunctor (DifferentialGradedAlgebra.tensorIncludeLeftHom
        (oppAlgebra D.L.toDGA) (dga D.L.toDGA))).map (sV D))) := quasiIso_sV D
  have eA : (quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj (EnvTensor.ZA (PV D))) ≅
      (quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj
        (EnvTensor.ZA (toTensorModule _ _ (Vb D)))) :=
    @asIso _ _ _ _ _ ((isIso_q_map_toHomotopyCategory_map_iff _ _).2 hsA)
  have hc := isCompactObject_of_iso eA (leftFreeV D).isCompactObject_ZA
  have h1 := isCompactObject_Φ (PV D) (kProj_ZA (kProj_PV D)) hc _
    (isCell_cellM D).isCompactObject
  have h2 : IsCompactObject.{u} ((toDerivedCategory' _).obj
      ((tensorFunctor _ _).obj (compTensor (Vt D) (cellB D)))) :=
    isCompactObject_of_iso ((toDerivedCategory' _).mapIso (EnvCompare.iso (PV D) (cellM D)).symm ≪≫
      (derivedTensorObjIsoPlain (EnvTensor.W (PV D)) (cellM D) (isCell_cellM D).kProj).symm) h1
  exact isCompactObject_of_iso
    (asIso ((toDerivedCategory' _).map ((tensorFunctor _ _).map (kappa D)))).symm h2

/-- `π (res (Q φ))` is invertible exactly when `π (Q φ)` is. -/
lemma isIso_π_res_iff {M M' : Bimodule D.L.toDGA (dga D.L.toDGA)} (φ : M ⟶ M') :
    IsIso ((derivedTensorFunctor (colsB D.L.toDGA)).map
        ((resB_LB D.L.toDGA (dga D.L.toDGA)).map
          ((toDerivedCategory' _).map ((tensorFunctor _ _).map φ)))) ↔
      IsIso ((derivedTensorFunctor (colsB D.L.toDGA)).map
        ((toDerivedCategory' _).map φ.rightHom)) := by
  have h := resTensorIso_naturality φ
  rw [← Iso.eq_comp_inv] at h
  rw [h, Functor.map_comp, Functor.map_comp, isIso_comp_right_iff, isIso_comp_left_iff]

lemma hα₀ : IsIso ((derivedTensorFunctor (colsB D.L.toDGA)).map
    ((resB_LB D.L.toDGA (dga D.L.toDGA)).map (alpha₀ D))) := by
  have hε := isIso_adjπ_counit D.L_deg_ge
  have h1 : IsIso ((derivedTensorFunctor (colsB D.L.toDGA)).map
      ((toDerivedCategory' _).map (adjK (cB D)).rightHom)) :=
    (isIso_π_adjK_iff hε (kProj_KB D) (cB D)).2 (quasiIso_cB D)
  have h2 : IsIso ((toDerivedCategory' (dga D.L.toDGA)).map
      (compTensorRight (Vt D) (cellFB D)).rightHom) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2
      (quasiIso_tensorHomOfBimoduleHom_of_leftOrthogonal (cellFB D) (quasiIso_cellFB D)
        (kProj_Vt D))
  have h3 : IsIso ((derivedTensorFunctor (colsB D.L.toDGA)).map
      ((resB_LB D.L.toDGA (dga D.L.toDGA)).map
        ((toDerivedCategory' _).map ((tensorFunctor _ _).map (betaB D))))) := by
    rw [isIso_π_res_iff]
    change IsIso ((derivedTensorFunctor (colsB D.L.toDGA)).map ((toDerivedCategory' _).map
      ((compTensorRight (Vt D) (cellFB D)).rightHom ≫ (adjK (cB D)).rightHom)))
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  rw [alpha₀, Functor.map_comp, Functor.map_comp, Functor.map_inv, Functor.map_inv]
  infer_instance

end GorensteinSymmetry.Part4

end
