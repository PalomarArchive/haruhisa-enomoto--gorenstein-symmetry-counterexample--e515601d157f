module

public import GorensteinSymmetry.Part4.RowsAdjoint
public import GorensteinSymmetry.Part4.VertexImage
public import GorensteinSymmetry.Part4.HomExact

/-! # `j f` on dg modules, naturally

For the final algebra `L`, its window `B` and the substitution bimodule `P`, put
`Φ X = rows(X ⊗_L P)`. Then `j f (Q X) ≅ Q (Φ X)` naturally in the dg module `X` (`nu`). Hence,
for a K-projective `X₀` and a strict `b : K → Φ X₀` from a K-projective `K` with `g π (Q b)`
invertible, `g ↦ b ≫ Φ g` is a bijection on homotopy classes `X₀ → Y` and `K → Φ Y`
(`homotopic_bijective`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded
  DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k]

/-! ### Rows of a map -/

section Rows

variable {L : DifferentialGradedAlgebra.{u, u} k}

/-- Rows of a map of dg modules. -/
def rowsMap {M M' : DifferentialGradedModule.{u, u, u} L} (f : M ⟶ M') : rowsMod M ⟶ rowsMod M' where
  toFun := LinearMap.pi fun h ↦ f.toFun ∘ₗ LinearMap.proj h
  map_smul x b := funext fun h ↦ by
    change f.toFun (∑ i, MulOpposite.op (Window.mat b i h) • x i) =
      ∑ i, MulOpposite.op (Window.mat b i h) • f.toFun (x i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ f.map_smul _ _
  map_grading n x hx h := f.map_grading n _ (hx h)
  map_d := LinearMap.ext fun x ↦ funext fun h ↦ LinearMap.congr_fun f.map_d (x h)

lemma rowsMap_apply {M M' : DifferentialGradedModule.{u, u, u} L} (f : M ⟶ M')
    (x : (rowsMod M).M) (h : Fin 3) : (rowsMap f).toFun x h = f.toFun (x h) := rfl

lemma rowsMap_comp {M M' M'' : DifferentialGradedModule.{u, u, u} L} (f : M ⟶ M')
    (g : M' ⟶ M'') : rowsMap (f ≫ g) = rowsMap f ≫ rowsMap g := rfl

lemma rowsMap_id (M : DifferentialGradedModule.{u, u, u} L) : rowsMap (𝟙 M) = 𝟙 _ := rfl

/-- `rows(M) ≅ Hom_L(U, M)` is natural in `M`. -/
lemma rowsCmp_naturality {M M' : DifferentialGradedModule.{u, u, u} L} (f : M ⟶ M') :
    rowsCmp M ≫ (homModuleFunctor (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).map f = rowsMap f ≫ rowsCmp M' := by
  refine Hom.ext (LinearMap.ext fun r ↦ ?_)
  induction r using DirectSum.Decomposition.inductionOn (rowsMod M).grading with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous q r =>
    let H := homModulePresentation (Window.dga L) L (colsB L).rightModule (colsB L).leftAction M
    let H' := homModulePresentation (Window.dga L) L (colsB L).rightModule (colsB L).leftAction M'
    let v : H.module.grading q := (rowsCmp M).gradedMap q r
    have h1 := fun {p : ℤ} (x : (colsB L).rightModule.grading p) ↦
      homModuleFunctor_map_homogeneousEquiv_apply (Window.dga L) L
        (colsB L).rightModule (colsB L).leftAction f q v x
    have hv := HomModuleData.compare_homogeneousEquiv (rowsHomDataM M) H q r
    let w : (rowsMod M').grading q := (rowsMap f).gradedMap q r
    have hw := HomModuleData.compare_homogeneousEquiv (rowsHomDataM M') H' q w
    refine eq_of_homogeneousEquiv (M := colsB L) (H := H')
      (((homModuleFunctor (Window.dga L) L (colsB L).rightModule
        (colsB L).leftAction).map f).gradedMap q v) ((rowsCmp M').gradedMap q w) fun z ↦ ?_
    induction z using DirectSum.Decomposition.inductionOn (colsB L).rightModule.grading with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | @homogeneous p x =>
      refine (h1 x).trans ?_
      change f.toFun ((H.homogeneousEquiv q ((HomModuleData.compare (rowsHomDataM M) H).hom.gradedMap
        q r)).val x) = (H'.homogeneousEquiv q ((HomModuleData.compare (rowsHomDataM M') H').hom.gradedMap
          q w)).val x
      rw [hv, hw]
      change f.toFun (∑ h, MulOpposite.op (x.1 h) • r.1 h) =
        ∑ h, MulOpposite.op (x.1 h) • f.toFun (r.1 h)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ f.map_smul _ _

/-- `Hom_L(U, M) ≅ rows(M)`. -/
def rowsCmpInv (M : DifferentialGradedModule.{u, u, u} L) :
    (homModuleFunctor (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).obj M ⟶
      rowsMod M :=
  (HomModuleData.compare (rowsHomDataM M)
    (homModulePresentation _ _ (colsB L).rightModule (colsB L).leftAction M)).inv

lemma rowsCmp_rowsCmpInv (M : DifferentialGradedModule.{u, u, u} L) :
    rowsCmp M ≫ rowsCmpInv M = 𝟙 _ :=
  (HomModuleData.compare (rowsHomDataM M)
    (homModulePresentation _ _ (colsB L).rightModule (colsB L).leftAction M)).hom_inv_id

lemma rowsCmpInv_rowsCmp (M : DifferentialGradedModule.{u, u, u} L) :
    rowsCmpInv M ≫ rowsCmp M = 𝟙 _ :=
  (HomModuleData.compare (rowsHomDataM M)
    (homModulePresentation _ _ (colsB L).rightModule (colsB L).leftAction M)).inv_hom_id

lemma rowsCmpInv_naturality {M M' : DifferentialGradedModule.{u, u, u} L} (f : M ⟶ M') :
    rowsCmpInv M ≫ rowsMap f = (homModuleFunctor (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).map f ≫ rowsCmpInv M' := by
  calc rowsCmpInv M ≫ rowsMap f = rowsCmpInv M ≫ (rowsMap f ≫ rowsCmp M') ≫ rowsCmpInv M' := by
        rw [Category.assoc, rowsCmp_rowsCmpInv, Category.comp_id]
    _ = rowsCmpInv M ≫ (rowsCmp M ≫ (homModuleFunctor (Window.dga L) L (colsB L).rightModule
          (colsB L).leftAction).map f) ≫ rowsCmpInv M' := by rw [rowsCmp_naturality]
    _ = _ := by rw [← Category.assoc, ← Category.assoc, rowsCmpInv_rowsCmp, Category.id_comp]

lemma jObjIso_hom (M : DifferentialGradedModule.{u, u, u} L) :
    (jObjIso M).hom = (DerivedHomData.comparisonNatIso _ _ _ _ (jData L)
      fun P ↦ bijective_q_map_of_leftOrthogonal (leftOrthogonal_colsBase L) P).inv.app
        ((toHomotopyCategory L).obj M) ≫ (quasiIsomorphisms' _).Q.map
          ((homHomotopyDescent (A := Window.dga L) (colsB L).rightModule
            (colsB L).leftAction).hom.app M) ≫ (toDerivedCategory' _).map (rowsCmpInv M) := rfl

omit [Field k] in
lemma aux_square3 {C : Type*} [Category C] {a a' b b' c c' d d' : C} (j : a ⟶ a') (x : a ⟶ b)
    (x' : a' ⟶ b') (y : b ⟶ c) (y' : b' ⟶ c') (z : c ⟶ d) (z' : c' ⟶ d') (hb : b ⟶ b')
    (hc : c ⟶ c') (hd : d ⟶ d') (_ : Unit) (h1 : j ≫ x' = x ≫ hb) (h2 : hb ≫ y' = y ≫ hc)
    (h3 : hc ≫ z' = z ≫ hd) : j ≫ x' ≫ y' ≫ z' = (x ≫ y ≫ z) ≫ hd := by
  rw [reassoc_of% h1, reassoc_of% h2, h3]
  simp only [Category.assoc]

/-- `j(Q M) ≅ Q(rows M)` is natural in `M`. -/
theorem jObjIso_naturality {M M' : DifferentialGradedModule.{u, u, u} L} (f : M ⟶ M') :
    (jFun L).map ((toDerivedCategory' L).map f) ≫ (jObjIso M').hom =
      (jObjIso M).hom ≫ (toDerivedCategory' (Window.dga L)).map (rowsMap f) := by
  have h3 := (toDerivedCategory' (Window.dga L)).congr_map (rowsCmpInv_naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h3
  have h2 := (quasiIsomorphisms' (Window.dga L)).Q.congr_map
    ((homHomotopyDescent (A := Window.dga L) (colsB L).rightModule (colsB L).leftAction).hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h2
  have h1 := (DerivedHomData.comparisonNatIso _ _ _ _ (jData L)
    fun P ↦ bijective_q_map_of_leftOrthogonal (leftOrthogonal_colsBase L) P).inv.naturality
      ((toHomotopyCategory L).map f)
  rw [jObjIso_hom, jObjIso_hom]
  exact aux_square3 _ _ _ _ _ _ _ _ _ _ () h1 h2 h3.symm

end Rows

/-! ### An abstract bijection -/

section Abstract

variable {C D : Type*} [Category C] [Category D] {l : C ⥤ D} {r : D ⥤ C}

omit [Field k] in
/-- For `l ⊣ r` with `r` fully faithful and `b : K ⟶ r X` with `l b` invertible,
`g ↦ b ≫ r g` is a bijection `(X ⟶ Y) → (K ⟶ r Y)`. -/
lemma bijective_comp_map (adj : l ⊣ r) (hff : r.FullyFaithful) {K : C} {X : D}
    (b : K ⟶ r.obj X) (hb : IsIso (l.map b)) (Y : D) :
    Function.Bijective (fun g : X ⟶ Y ↦ b ≫ r.map g) := by
  have := hff.full
  have := hff.faithful
  have hε : IsIso ((adj.homEquiv K X).symm b) := by
    rw [Adjunction.homEquiv_counit]
    infer_instance
  have heq : (fun g : X ⟶ Y ↦ b ≫ r.map g) =
      (adj.homEquiv K Y) ∘ (fun g ↦ (adj.homEquiv K X).symm b ≫ g) := by
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  rw [heq]
  refine (adj.homEquiv K Y).bijective.comp ⟨fun g g' h ↦ (cancel_epi _).1 h, fun g ↦ ?_⟩
  exact ⟨inv ((adj.homEquiv K X).symm b) ≫ g, by simp⟩

end Abstract

/-! ### `j f` on dg modules -/

section Nu

variable (D : RelationBlockData k)

/-- `Φ X = rows(X ⊗_L P)`. -/
abbrev Phi (X : DifferentialGradedModule.{u, u, u} D.L.toDGA) :
    DifferentialGradedModule.{u, u, u} (Window.dga D.L.toDGA) :=
  rowsMod ((tensorCompFunctor D.S_L.P_T).obj X)

/-- `Φ` on maps. -/
abbrev PhiMap {X X' : DifferentialGradedModule.{u, u, u} D.L.toDGA} (g : X ⟶ X') : Phi D X ⟶ Phi D X' :=
  rowsMap ((tensorCompFunctor D.S_L.P_T).map g)

/-- **`j f (Q X) ≅ Q(Φ X)`.** -/
def nu (X : DifferentialGradedModule.{u, u, u} D.L.toDGA) :
    (jf D).obj ((toDerivedCategory' D.L.toDGA).obj X) ≅
      (toDerivedCategory' (Window.dga D.L.toDGA)).obj (Phi D X) :=
  (jFun D.L.toDGA).mapIso
      ((derivedTensorIsoOfPreservesQuasiIso D.S_L.P_T D.S_L.tensorPreservesQuasiIso_P_T).app
          ((toHomotopyCategory _).obj X) ≪≫
        (quasiIsomorphisms' _).Q.mapIso ((tensorCompFunctor_quotient D.S_L.P_T).app X).symm) ≪≫
    jObjIso _

omit [Field k] in
lemma aux_square2 {C : Type*} [Category C] {a a' b b' c c' : C} (j : a ⟶ a') (x : a ⟶ b)
    (x' : a' ⟶ b') (y : b ⟶ c) (y' : b' ⟶ c') (hb : b ⟶ b') (hc : c ⟶ c')
    (h1 : j ≫ x' = x ≫ hb) (h2 : hb ≫ y' = y ≫ hc) : j ≫ x' ≫ y' = (x ≫ y) ≫ hc := by
  rw [reassoc_of% h1, h2, Category.assoc]

/-- **`ν` is natural.** -/
theorem nu_naturality {X X' : DifferentialGradedModule.{u, u, u} D.L.toDGA} (g : X ⟶ X') :
    (jf D).map ((toDerivedCategory' D.L.toDGA).map g) ≫ (nu D X').hom =
      (nu D X).hom ≫ (toDerivedCategory' (Window.dga D.L.toDGA)).map (PhiMap D g) := by
  let eF := derivedTensorIsoOfPreservesQuasiIso D.S_L.P_T D.S_L.tensorPreservesQuasiIso_P_T
  let eq := tensorCompFunctor_quotient D.S_L.P_T
  have h1 := eF.hom.naturality ((toHomotopyCategory _).map g)
  have h2 := (quasiIsomorphisms' _).Q.congr_map (eq.inv.naturality g)
  rw [Functor.map_comp, Functor.map_comp] at h2
  have h12 : (substF D).map ((toDerivedCategory' D.L.toDGA).map g) ≫
      (eF.app ((toHomotopyCategory _).obj X') ≪≫
        (quasiIsomorphisms' _).Q.mapIso (eq.app X').symm).hom =
      (eF.app ((toHomotopyCategory _).obj X) ≪≫
        (quasiIsomorphisms' _).Q.mapIso (eq.app X).symm).hom ≫
        (toDerivedCategory' D.L.toDGA).map ((tensorCompFunctor D.S_L.P_T).map g) := by
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]
    exact aux_square2 _ _ _ _ _ _ _ h1 h2
  have h3 := jObjIso_naturality ((tensorCompFunctor D.S_L.P_T).map g)
  have h4 := (jFun D.L.toDGA).congr_map h12
  rw [Functor.map_comp, Functor.map_comp] at h4
  exact aux_square2 _ _ _ _ _ _ _ h4 h3

/-- **The strict bijection.** Let `X₀` and `K` be K-projective and `b : K → Φ X₀` with `g π (Q b)`
invertible. Then `g ↦ b ≫ Φ g` is a bijection on homotopy classes `X₀ → Y` and `K → Φ Y`. -/
theorem homotopic_bijective {X₀ : DifferentialGradedModule.{u, u, u} D.L.toDGA}
    (hX₀ : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj X₀))
    {K : DifferentialGradedModule.{u, u, u} (Window.dga D.L.toDGA)}
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K))
    (b : K ⟶ Phi D X₀) (hb : IsIso ((gpi D).map ((toDerivedCategory' _).map b)))
    (Y : DifferentialGradedModule.{u, u, u} D.L.toDGA) :
    (∀ G : K ⟶ Phi D Y, ∃ g : X₀ ⟶ Y,
      (toHomotopyCategory _).map (b ≫ PhiMap D g) = (toHomotopyCategory _).map G) ∧
    (∀ g g' : X₀ ⟶ Y, (toHomotopyCategory _).map (b ≫ PhiMap D g) =
      (toHomotopyCategory _).map (b ≫ PhiMap D g') →
        (toHomotopyCategory _).map g = (toHomotopyCategory _).map g') := by
  let b' := (toDerivedCategory' _).map b ≫ (nu D X₀).inv
  have hb' : IsIso ((gpi D).map b') := by
    simp only [b', Functor.map_comp]
    infer_instance
  have hbij := bijective_comp_map (adjGpi D) (ffJf D) b' hb' ((toDerivedCategory' _).obj Y)
  have hQK := bijective_q_map_of_leftOrthogonal hK ((toHomotopyCategory _).obj (Phi D Y))
  have hQX := bijective_q_map_of_leftOrthogonal hX₀ ((toHomotopyCategory _).obj Y)
  -- the key identity
  have key : ∀ g : X₀ ⟶ Y, b' ≫ (jf D).map ((toDerivedCategory' _).map g) =
      (toDerivedCategory' _).map (b ≫ PhiMap D g) ≫ (nu D Y).inv := by
    intro g
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, nu_naturality, Iso.inv_hom_id_assoc,
      Functor.map_comp]
  refine ⟨fun G ↦ ?_, fun g g' h ↦ ?_⟩
  · obtain ⟨g₀, hg₀⟩ := hbij.2 ((toDerivedCategory' _).map G ≫ (nu D Y).inv)
    obtain ⟨g₁, rfl⟩ := hQX.2 g₀
    obtain ⟨g, rfl⟩ : ∃ g : X₀ ⟶ Y, (toHomotopyCategory _).map g = g₁ :=
      Quot.inductionOn g₁ (fun g ↦ ⟨g, rfl⟩)
    refine ⟨g, hQK.1 ?_⟩
    have := (key g).symm.trans hg₀
    exact (cancel_mono (nu D Y).inv).1 this
  · refine hQX.1 (hbij.1 ?_)
    change b' ≫ (jf D).map ((toDerivedCategory' _).map g) =
      b' ≫ (jf D).map ((toDerivedCategory' _).map g')
    rw [key, key]
    exact congrArg (· ≫ (nu D Y).inv) (congrArg (quasiIsomorphisms' _).Q.map h)

end Nu

end GorensteinSymmetry.Part4
