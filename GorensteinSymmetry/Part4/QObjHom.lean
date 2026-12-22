module

public import GorensteinSymmetry.Part4.FieldExtQI
public import GorensteinSymmetry.Part4.CorrectionAssembly
public import GorensteinSymmetry.Part4.FieldResExt
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift

/-! # Morphisms between shifts of `Q = Lᵒᵖ ⊠ P`

Let `F = extLeft : D(B) ⥤ D(Lᵒᵖ ⊗ B)`. The layer `e_h` of the kernel module `K_a` sits in the
single degree `a - h`. Maps `F(P_h) ⟶ F(K_a)[m]` are, by adjunction, degree-`0` cycles of
`(L ⊗_k K_a[m]) e_h = L ⊗_k K_a[m] e_h`, whose `L`-factor has degree `m - (a - h)`. As `L` is
connective with finite-dimensional degree-`0` part, these maps vanish for `m > a - h` and form a
finite-dimensional space for `m = a - h`. The triangles `P_{b+1} ⟶ P_b ⟶ K_b` carry this to
`F(K_b) ⟶ F(K_a)[m]`, and so `Q = F(K_0 ⊕ K_1[1])` has no positive self-extensions and a
finite-dimensional endomorphism algebra (`qobj_pos`, `qobj_fin`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

/-! ### Degrees in `V ⊗_k N` -/

section Elem

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition

variable {A B : DifferentialGradedAlgebra.{u, u} k} (V : DifferentialGradedModule.{u, u, u} A)
  (N : DifferentialGradedModule.{u, u, u} B)

/-- If the `ε`-fixed part of `N` lies in degree `q₀` (and, there, in `S`), an `ε`-fixed
element of degree `m` of `V ⊗_k N` lies in `V^{m - q₀} ⊗ S`. -/
lemma absMod_mem_range_of_fix (ε : DGIdem B) (q₀ : ℤ)
    (hN : ∀ q, q ≠ q₀ → ∀ n ∈ N.grading q, MulOpposite.op ε.val • n = n → n = 0)
    (S : Submodule k N.M) (hS : ∀ n ∈ N.grading q₀, MulOpposite.op ε.val • n = n → n ∈ S)
    {m : ℤ} {z : V.M ⊗[k] N.M} (hz : z ∈ absModGrading V N m)
    (hfix : MulOpposite.op ε.val • z = z) :
    z ∈ LinearMap.range (TensorProduct.map (V.grading (m - q₀)).subtype S.subtype) := by
  rw [← hfix]
  clear hfix
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, b, a, hb, ha, hpq, rfl⟩ := hx
    rw [absMod_smul_tmul]
    have ha' : MulOpposite.op ε.val • a ∈ N.grading q := by
      have := N.smul_mem q 0 a ε.val ha ε.mem_zero
      rwa [add_zero] at this
    have hidem : MulOpposite.op ε.val • MulOpposite.op ε.val • a = MulOpposite.op ε.val • a := by
      rw [← mul_smul, ← MulOpposite.op_mul, ε.idem]
    by_cases hq : q = q₀
    · subst hq
      have hb' : b ∈ V.grading (m - q) := by rw [show m - q = p by omega]; exact hb
      exact ⟨⟨b, hb'⟩ ⊗ₜ ⟨_, hS _ ha' hidem⟩, rfl⟩
    · rw [hN q hq _ ha' hidem, TensorProduct.tmul_zero]
      exact zero_mem _
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

lemma absMod_eq_zero_of_fix (ε : DGIdem B) (q₀ : ℤ)
    (hN : ∀ q, q ≠ q₀ → ∀ n ∈ N.grading q, MulOpposite.op ε.val • n = n → n = 0)
    {m : ℤ} (hV : V.grading (m - q₀) = ⊥) {z : V.M ⊗[k] N.M} (hz : z ∈ absModGrading V N m)
    (hfix : MulOpposite.op ε.val • z = z) : z = 0 := by
  obtain ⟨w, rfl⟩ := absMod_mem_range_of_fix V N ε q₀ hN ⊤ (fun _ _ _ ↦ trivial) hz hfix
  clear hz hfix
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | tmul x y =>
    have hx : (x : V.M) ∈ (⊥ : Submodule k V.M) := hV ▸ x.2
    rw [Submodule.mem_bot] at hx
    rw [TensorProduct.map_tmul, Submodule.subtype_apply, hx, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- The fixed elements of `V ⊗_k N` of each degree lie in a finite-dimensional subspace. -/
lemma absMod_fixFin (ε : DGIdem B) (q₀ : ℤ)
    (hN : ∀ q, q ≠ q₀ → ∀ n ∈ N.grading q, MulOpposite.op ε.val • n = n → n = 0)
    (S : Submodule k N.M) [FiniteDimensional k S]
    (hS : ∀ n ∈ N.grading q₀, MulOpposite.op ε.val • n = n → n ∈ S)
    (hV : ∀ n, FiniteDimensional k (V.grading n)) (j : ℤ) :
    ∃ W : Submodule k (absoluteTensorModule V N).M, FiniteDimensional k W ∧
      ∀ x ∈ (absoluteTensorModule V N).grading j, MulOpposite.op ε.val • x = x → x ∈ W :=
  ⟨_, inferInstance, fun _ hx he ↦ absMod_mem_range_of_fix V N ε q₀ hN S hS hx he⟩

end Elem

/-! ### The graded opposite -/

section Opp

variable {L : DifferentialGradedAlgebra.{u, u} k}

instance finiteDimensional_oppAlgebra_grading [hL : ∀ n, FiniteDimensional k (L.grading n)]
    (n : ℤ) : FiniteDimensional k ((oppAlgebra L).grading n) := by
  let e := (DifferentialGradedAlgebra.opposite k L).equiv
  let f : (oppAlgebra L).grading n →ₗ[k] L.grading n :=
    e.toLinearMap.restrict fun x hx ↦
      ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff n x).1 hx
  exact FiniteDimensional.of_injective f fun x y hxy ↦
    Subtype.ext (e.injective (congrArg Subtype.val hxy))

lemma oppAlgebra_grading_eq_bot (hL : IsConnective L) {n : ℤ} (hn : 0 < n) :
    (oppAlgebra L).grading n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff n x).1 hx
  rw [hL n hn, Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  exact (DifferentialGradedAlgebra.opposite k L).equiv.map_eq_zero_iff.1 h

end Opp

/-! ### Bounds on morphisms into shifts -/

section Bounds

variable {D : Type*} [Category D] [Preadditive D] [Linear k D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]

variable (k) in
/-- All `Hom(U, V⟦i⟧)` are finite-dimensional. -/
def HomFin (U V : D) : Prop := ∀ i : ℤ, FiniteDimensional k (U ⟶ V⟦i⟧)

/-- `Hom(U, V⟦i⟧) = 0` for `i > c`. -/
def HomVan (U V : D) (c : ℤ) : Prop := ∀ i : ℤ, c < i → Subsingleton (U ⟶ V⟦i⟧)

omit [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomFin.of_iso {U V U' V' : D} (h : HomFin k U V) (e : U ≅ U') (e' : V ≅ V') :
    HomFin k U' V' := fun i ↦
  haveI := h i
  (Linear.homCongr k e ((shiftFunctor D i).mapIso e')).finiteDimensional

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomVan.mono {U V : D} {c c' : ℤ} (h : HomVan U V c) (hc : c ≤ c') : HomVan U V c' :=
  fun i hi ↦ h i (by omega)

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomVan.of_iso {U V U' V' : D} {c : ℤ} (h : HomVan U V c) (e : U ≅ U') (e' : V ≅ V') :
    HomVan U' V' c := fun i hi ↦
  haveI := h i hi
  (Iso.homCongr e.symm ((shiftFunctor D i).mapIso e').symm).subsingleton

omit [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomFin.shift_right {U V : D} (h : HomFin k U V) (t : ℤ) : HomFin k U (V⟦t⟧) := fun i ↦
  haveI := h (t + i)
  (Linear.homCongr k (Iso.refl U) ((shiftFunctorAdd D t i).app V)).finiteDimensional

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomVan.shift_right {U V : D} {c : ℤ} (h : HomVan U V c) (t : ℤ) :
    HomVan U (V⟦t⟧) (c - t) := fun i hi ↦
  haveI := h (t + i) (by omega)
  (Iso.homCongr (Iso.refl U) ((shiftFunctorAdd D t i).app V)).symm.subsingleton

variable (k) in
/-- `Hom(U, W⟦-s⟧) ⟶ Hom(U⟦s⟧, W)`, `f ↦ f⟦s⟧ ≫ (W⟦-s⟧⟦s⟧ ≅ W)`. -/
def shiftSrc (U W : D) (s : ℤ) : (U ⟶ W⟦-s⟧) →ₗ[k] (U⟦s⟧ ⟶ W) where
  toFun f := f⟦s⟧' ≫ (shiftFunctorCompIsoId D (-s) s (neg_add_cancel s)).hom.app W
  map_add' f g := by rw [Functor.map_add, Preadditive.add_comp]
  map_smul' r f := by rw [Functor.map_smul, Linear.smul_comp]; rfl

lemma shiftSrc_surjective (U W : D) (s : ℤ) : Function.Surjective (shiftSrc k U W s) := by
  intro g
  refine ⟨(shiftFunctor D s).preimage
    (g ≫ (shiftFunctorCompIsoId D (-s) s (neg_add_cancel s)).inv.app W), ?_⟩
  change (shiftFunctor D s).map _ ≫ _ = g
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id g

lemma HomFin.shift_left {U V : D} (h : HomFin k U V) (s : ℤ) : HomFin k (U⟦s⟧) V := fun i ↦
  haveI := h (i + -s)
  haveI : FiniteDimensional k (U ⟶ V⟦i⟧⟦-s⟧) :=
    (Linear.homCongr k (Iso.refl U) ((shiftFunctorAdd D i (-s)).app V)).finiteDimensional
  Module.Finite.of_surjective (shiftSrc k U (V⟦i⟧) s) (shiftSrc_surjective U (V⟦i⟧) s)

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomVan.shift_left {U V : D} {c : ℤ} (h : HomVan U V c) (s : ℤ) :
    HomVan (U⟦s⟧) V (c + s) := fun i hi ↦
  haveI := h (i + -s) (by omega)
  haveI : Subsingleton (U ⟶ (shiftEquiv D s).inverse.obj (V⟦i⟧)) :=
    (Iso.homCongr (Iso.refl U) ((shiftFunctorAdd D i (-s)).app V)).symm.subsingleton
  ((shiftEquiv D s).toAdjunction.homEquiv U (V⟦i⟧)).subsingleton

variable [HasBinaryBiproducts D]

omit [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomFin.biprod_left {U U' V : D} (h : HomFin k U V) (h' : HomFin k U' V) :
    HomFin k (U ⊞ U') V := fun i ↦ by
  have := h i
  have := h' i
  let Φ : (U ⊞ U' ⟶ V⟦i⟧) →ₗ[k] (U ⟶ V⟦i⟧) × (U' ⟶ V⟦i⟧) :=
    { toFun := fun f ↦ (biprod.inl ≫ f, biprod.inr ≫ f)
      map_add' := fun f g ↦ by simp
      map_smul' := fun r f ↦ by simp }
  refine FiniteDimensional.of_injective Φ fun f g hfg ↦ ?_
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hfg
  exact biprod.hom_ext' _ _ hfg.1 hfg.2

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma shift_biprod_total (V V' : D) (i : ℤ) :
    (biprod.fst : V ⊞ V' ⟶ V)⟦i⟧' ≫ (biprod.inl)⟦i⟧' + (biprod.snd : V ⊞ V' ⟶ V')⟦i⟧' ≫
      (biprod.inr)⟦i⟧' = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
    CategoryTheory.Functor.map_id]

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma shift_biprod_ext {U V V' : D} {i : ℤ} {f g : U ⟶ (V ⊞ V')⟦i⟧}
    (h₁ : f ≫ (biprod.fst : V ⊞ V' ⟶ V)⟦i⟧' = g ≫ (biprod.fst : V ⊞ V' ⟶ V)⟦i⟧')
    (h₂ : f ≫ (biprod.snd : V ⊞ V' ⟶ V')⟦i⟧' = g ≫ (biprod.snd : V ⊞ V' ⟶ V')⟦i⟧') : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← shift_biprod_total, Preadditive.comp_add,
    Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h₁, h₂, Category.assoc,
    Category.assoc]

lemma HomFin.biprod_right {U V V' : D} (h : HomFin k U V) (h' : HomFin k U V') :
    HomFin k U (V ⊞ V') := fun i ↦ by
  have := h i
  have := h' i
  let Φ : (U ⟶ (V ⊞ V')⟦i⟧) →ₗ[k] (U ⟶ V⟦i⟧) × (U ⟶ V'⟦i⟧) :=
    { toFun := fun f ↦ (f ≫ (biprod.fst : V ⊞ V' ⟶ V)⟦i⟧', f ≫ (biprod.snd : V ⊞ V' ⟶ V')⟦i⟧')
      map_add' := fun f g ↦ by simp
      map_smul' := fun r f ↦ by simp }
  refine FiniteDimensional.of_injective Φ fun f g hfg ↦ ?_
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hfg
  exact shift_biprod_ext hfg.1 hfg.2

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomVan.biprod_left {U U' V : D} {c : ℤ} (h : HomVan U V c) (h' : HomVan U' V c) :
    HomVan (U ⊞ U') V c := fun i hi ↦ by
  have := h i hi
  have := h' i hi
  exact ⟨fun f g ↦ biprod.hom_ext' _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

omit [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Linear k] in
lemma HomVan.biprod_right {U V V' : D} {c : ℤ} (h : HomVan U V c) (h' : HomVan U V' c) :
    HomVan U (V ⊞ V') c := fun i hi ↦ by
  have := h i hi
  have := h' i hi
  exact ⟨fun f g ↦ shift_biprod_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

end Bounds


/-! ### Triangles and adjunctions -/

section Transfer

variable {D : Type*} [Category D] [Preadditive D] [Linear k D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

lemma HomFin.of_triangle {T : Triangle D} (hT : T ∈ distTriang D) {Y : D}
    (h₂ : HomFin k T.obj₂ Y) (h₁ : HomFin k (T.obj₁⟦(1 : ℤ)⟧) Y) : HomFin k T.obj₃ Y := fun i ↦ by
  have := h₁ i
  have := h₂ i
  let f := Linear.leftComp k (Y⟦i⟧) T.mor₃
  let g := Linear.leftComp k (Y⟦i⟧) T.mor₂
  have hex : Function.Exact f g.rangeRestrict := fun y ↦ by
    constructor
    · intro hy
      have h0 : T.mor₂ ≫ y = 0 := congrArg Subtype.val hy
      obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₃ T hT y h0
      exact ⟨γ, hγ.symm⟩
    · rintro ⟨γ, rfl⟩
      apply Subtype.ext
      change T.mor₂ ≫ T.mor₃ ≫ γ = 0
      rw [comp_distTriang_mor_zero₂₃_assoc _ hT, zero_comp]
  exact Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict g)

omit [Linear k D] in
lemma HomVan.of_triangle {T : Triangle D} (hT : T ∈ distTriang D) {Y : D} {c : ℤ}
    (h₂ : HomVan T.obj₂ Y c) (h₁ : HomVan (T.obj₁⟦(1 : ℤ)⟧) Y c) : HomVan T.obj₃ Y c :=
  fun i hi ↦ by
    have := h₁ i hi
    have := h₂ i hi
    suffices h : ∀ β : T.obj₃ ⟶ Y⟦i⟧, β = 0 from ⟨fun f g ↦ (h f).trans (h g).symm⟩
    intro β
    obtain ⟨γ, rfl⟩ := Triangle.yoneda_exact₃ T hT β (Subsingleton.elim _ _)
    rw [Subsingleton.elim γ 0, comp_zero]

end Transfer

section Adjoint

variable {D D' : Type*} [Category D] [Preadditive D] [Linear k D] [HasShift D ℤ]
  [Category D'] [Preadditive D'] [Linear k D'] [HasShift D' ℤ]

lemma HomFin.of_adj {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G) [F.Additive] [F.Linear k]
    {X : D} {Y : D'} (h : HomFin k X (G.obj Y)) (e : ∀ i : ℤ, G.obj (Y⟦i⟧) ≅ (G.obj Y)⟦i⟧) :
    HomFin k (F.obj X) Y := fun i ↦ by
  have := h i
  have : FiniteDimensional k (X ⟶ G.obj (Y⟦i⟧)) :=
    (Linear.homCongr k (Iso.refl X) (e i)).symm.finiteDimensional
  let Φ : (X ⟶ G.obj (Y⟦i⟧)) →ₗ[k] (F.obj X ⟶ Y⟦i⟧) :=
    { toFun := fun g ↦ F.map g ≫ adj.counit.app _
      map_add' := fun f g ↦ by rw [F.map_add, Preadditive.add_comp]
      map_smul' := fun r f ↦ by rw [F.map_smul, Linear.smul_comp]; rfl }
  refine Module.Finite.of_surjective Φ fun f ↦ ⟨adj.homEquiv _ _ f, ?_⟩
  change F.map _ ≫ _ = f
  rw [← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]

omit [Linear k D] [Linear k D'] in
lemma HomVan.of_adj {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G) {X : D} {Y : D'} {c : ℤ}
    (h : HomVan X (G.obj Y) c) (e : ∀ i : ℤ, G.obj (Y⟦i⟧) ≅ (G.obj Y)⟦i⟧) :
    HomVan (F.obj X) Y c := fun i hi ↦ by
  have := h i hi
  have : Subsingleton (X ⟶ G.obj (Y⟦i⟧)) := (Iso.homCongr (Iso.refl X) (e i)).subsingleton
  exact (adj.homEquiv _ _).subsingleton

end Adjoint

/-! ### Maps out of `ε B` -/

section IdemBounds

variable {C : DifferentialGradedAlgebra.{u, u} k} (ε : DGIdem C)
  {X : DifferentialGradedModule.{u, u, u} C}

lemma subsingleton_idem (h : ∀ x ∈ X.grading 0, MulOpposite.op ε.val • x = x → x = 0) :
    Subsingleton ((toDerivedCategory' C).obj (idemObj ε) ⟶ (toDerivedCategory' C).obj X) := by
  suffices hz : ∀ α : (toDerivedCategory' C).obj (idemObj ε) ⟶ (toDerivedCategory' C).obj X,
      α = 0 from ⟨fun α β ↦ (hz α).trans (hz β).symm⟩
  intro α
  obtain ⟨x, hx, hd, he, rfl⟩ := exists_idemHom ε α
  obtain rfl := h x hx he
  have : idemHom ε (0 : X.M) hx hd = 0 := Hom.ext (LinearMap.ext fun p ↦ smul_zero _)
  rw [this, Functor.map_zero]

lemma finiteDimensional_idem (W : Submodule k X.M) [FiniteDimensional k W]
    (h : ∀ x ∈ X.grading 0, MulOpposite.op ε.val • x = x → x ∈ W) :
    FiniteDimensional k
      ((toDerivedCategory' C).obj (idemObj ε) ⟶ (toDerivedCategory' C).obj X) := by
  let S : Submodule k X.M :=
    { carrier := {x | x ∈ X.grading 0 ∧ X.d x = 0 ∧ MulOpposite.op ε.val • x = x}
      add_mem' := fun {x y} hx hy ↦ ⟨add_mem hx.1 hy.1,
        by rw [map_add, hx.2.1, hy.2.1, add_zero], by rw [smul_add, hx.2.2, hy.2.2]⟩
      zero_mem' := ⟨zero_mem _, map_zero _, smul_zero _⟩
      smul_mem' := fun r x hx ↦ ⟨Submodule.smul_mem _ r hx.1,
        by rw [map_smul, hx.2.1, smul_zero], by rw [← smul_comm r, hx.2.2]⟩ }
  have : FiniteDimensional k S :=
    Submodule.finiteDimensional_of_le (fun x hx ↦ h x hx.1 hx.2.2 : S ≤ W)
  let Φ : S →ₗ[k] ((toDerivedCategory' C).obj (idemObj ε) ⟶ (toDerivedCategory' C).obj X) :=
    { toFun := fun x ↦ (toDerivedCategory' C).map (idemHom ε x.1 x.2.1 x.2.2.1)
      map_add' := fun x y ↦ by
        rw [← Functor.map_add]
        congr 1
        exact Hom.ext (LinearMap.ext fun p ↦ smul_add _ _ _)
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        change _ = r • (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map _)
        rw [← derivedCategoryQ_map_smul]
        congr 2
        exact Hom.ext (LinearMap.ext fun p ↦ (smul_comm r _ _).symm) }
  refine Module.Finite.of_surjective Φ fun α ↦ ?_
  obtain ⟨x, hx, hd, he, rfl⟩ := exists_idemHom ε α
  exact ⟨⟨x, hx, hd, he⟩, rfl⟩

lemma homFin_idem (h : ∀ j : ℤ, ∃ W : Submodule k X.M, FiniteDimensional k W ∧
      ∀ x ∈ X.grading j, MulOpposite.op ε.val • x = x → x ∈ W) :
    HomFin k ((toDerivedCategory' C).obj (idemObj ε)) ((toDerivedCategory' C).obj X) := by
  intro j
  obtain ⟨W, hW, hWx⟩ := h j
  have := @finiteDimensional_idem _ _ _ ε (X.shift j) W hW
    (fun x hx he ↦ hWx x (by simpa using hx) he)
  exact (Linear.homCongr k (Iso.refl _) (DirectedStructure.toDerivedShiftIso X j)).finiteDimensional

lemma homVan_idem {c : ℤ}
    (h : ∀ j : ℤ, c < j → ∀ x ∈ X.grading j, MulOpposite.op ε.val • x = x → x = 0) :
    HomVan ((toDerivedCategory' C).obj (idemObj ε)) ((toDerivedCategory' C).obj X) c := by
  intro j hj
  have := subsingleton_idem (X := X.shift j) ε (fun x hx he ↦ h j hj x (by simpa using hx) he)
  exact (Iso.homCongr (Iso.refl _) (DirectedStructure.toDerivedShiftIso X j)).symm.subsingleton

end IdemBounds

/-! ### The window kernel -/

section WindowHom

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition

variable {L : DifferentialGradedAlgebra.{u, u} k}

/-- `t ↦ [E_{ab}(t)]`, from `L^{a-b}` to `K_a`. -/
def kernFix (a : Fin 2) (b : Fin 3) :
    L.grading (((a.castSucc : Fin 3) : ℤ) - b) →ₗ[k] (kern L a).M :=
  (link L a).cokernelπ.toFun ∘ₗ
    { toFun := fun t ↦ ⟨singleW a.castSucc b (mem_windowSub_of_mem (by omega) t.2),
        (mem_layer_iff a.castSucc _).2 (by
          apply Subtype.ext
          change Matrix.single a.castSucc a.castSucc (1 : L.A) * Matrix.single a.castSucc b _ =
            Matrix.single a.castSucc b _
          rw [Matrix.single_mul_single_same, one_mul])⟩
      map_add' := fun t t' ↦ Subtype.ext (Subtype.ext (Matrix.single_add _ _ _ _))
      map_smul' := fun r t ↦ Subtype.ext (Subtype.ext (Matrix.smul_single _ _ _ _).symm) }

lemma mem_range_kernFix (a : Fin 2) (b : Fin 3) (x : (kern L a).M)
    (hx : x ∈ (kern L a).grading (((a.castSucc : Fin 3) : ℤ) - b))
    (he : MulOpposite.op (ent (L := L) b b le_rfl) • x = x) :
    x ∈ LinearMap.range (kernFix a b) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← he]
  have hyb : ∀ i j, mat (MulOpposite.op (ent (L := L) b b le_rfl) • y).1 i j =
      Matrix.single a.castSucc b (mat y.1 a.castSucc b) i j := by
    intro i j
    change mat (y.1 * ent b b le_rfl) i j = _
    rw [mat_mul_ent_apply, Matrix.single_apply]
    by_cases hj : j = b
    · by_cases hi : i = a.castSucc
      · subst hi hj; simp
      · simp only [hj, ↓reduceIte]
        rw [mat_layer_eq_zero y hi]
        simp [Ne.symm hi]
    · simp [hj, Ne.symm hj]
  refine ⟨⟨mat y.1 a.castSucc b, mat_mem_grading hy _ _⟩, ?_⟩
  have h : (⟨singleW a.castSucc b (mem_windowSub_of_mem (by omega)
      (mat_mem_grading hy a.castSucc b)), (mem_layer_iff a.castSucc _).2 (by
          apply Subtype.ext
          change Matrix.single a.castSucc a.castSucc (1 : L.A) * Matrix.single a.castSucc b _ =
            Matrix.single a.castSucc b _
          rw [Matrix.single_mul_single_same, one_mul])⟩ : (layer L a.castSucc).M) =
      MulOpposite.op (ent (L := L) b b le_rfl) • y := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    exact (hyb i j).symm
  exact congrArg (Submodule.Quotient.mk (p := (link L a).range)) h

variable (L) in
/-- `Lᵒᵖ ⊗_k K_a`, the restriction of `extLeft K_a`. -/
abbrev extKern (a : Fin 2) : DifferentialGradedModule.{u, u, u} (dga L) :=
  absoluteTensorModule (regularModule (oppAlgebra L)) (kern L a)

lemma homFin_layer_extKern [∀ n, FiniteDimensional k (L.grading n)] (h : Fin 3) (a : Fin 2) :
    HomFin k ((toDerivedCategory' (dga L)).obj (layer L h))
      ((toDerivedCategory' (dga L)).obj (extKern L a)) :=
  homFin_idem (layerIdem L h) (absMod_fixFin _ _ (layerIdem L h) _
    (fun _ hq n hn he ↦ kern_elem_eq_zero a h hq n hn he) (LinearMap.range (kernFix a h))
    (fun n hn he ↦ mem_range_kernFix a h n hn he) (fun _ ↦ inferInstance))

lemma homVan_layer_extKern (hL : IsConnective L) (h : Fin 3) (a : Fin 2) :
    HomVan ((toDerivedCategory' (dga L)).obj (layer L h))
      ((toDerivedCategory' (dga L)).obj (extKern L a)) (((a.castSucc : Fin 3) : ℤ) - h) :=
  homVan_idem (layerIdem L h) fun _ hj _ hx he ↦ absMod_eq_zero_of_fix _ _ (layerIdem L h) _
    (fun _ hq n hn he ↦ kern_elem_eq_zero a h hq n hn he)
    (oppAlgebra_grading_eq_bot hL (by omega)) hx he

lemma homFin_kern_extKern [∀ n, FiniteDimensional k (L.grading n)] (b a : Fin 2) :
    HomFin k (kernObj L b) ((toDerivedCategory' (dga L)).obj (extKern L a)) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_link L b
  exact HomFin.of_triangle hT (homFin_layer_extKern b.castSucc a)
    ((homFin_layer_extKern b.succ a).shift_left 1)

lemma homVan_kern_extKern (hL : IsConnective L) (b a : Fin 2) :
    HomVan (kernObj L b) ((toDerivedCategory' (dga L)).obj (extKern L a))
      (((a.castSucc : Fin 3) : ℤ) - (b.castSucc : Fin 3)) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_link L b
  refine HomVan.of_triangle hT (homVan_layer_extKern hL b.castSucc a) ?_
  refine ((homVan_layer_extKern hL b.succ a).shift_left 1).mono ?_
  rw [coe_succ_eq]
  omega

end WindowHom

/-! ### Restriction of the extension -/

section ResExt

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

open DifferentialGradedAlgebra

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- **`res (extLeft M) ≅ Aᵒᵖ ⊗_k M`** for every module `M`. -/
def resExtIso (M : DifferentialGradedModule.{u, u, u} B) :
    (resB_LB A B).obj ((extLeft A B).obj ((toDerivedCategory' B).obj M)) ≅
      (toDerivedCategory' B).obj (absoluteTensorModule (regularModule (oppAlgebra A)) M) :=
  (resB_LB A B).mapIso (extObjIso M) ≪≫
    (derivedRestrictionFactorization (tensorInclRight (oppAlgebra A) B)).app _ ≪≫
    (quasiIsomorphisms' B).Q.mapIso
      ((restrictScalarsHomotopyFunctorIso (tensorInclRight (oppAlgebra A) B)).app _) ≪≫
    (toDerivedCategory' B).mapIso
      ((restrictScalarsFunctor (tensorInclRight (oppAlgebra A) B)).mapIso (ExtCompare.iso M) ≪≫
        resTIso _ M)

lemma HomFin.extLeft {X : derivedCategory' B} {M : DifferentialGradedModule.{u, u, u} B}
    (h : HomFin k X ((toDerivedCategory' B).obj
      (absoluteTensorModule (regularModule (oppAlgebra A)) M))) :
    HomFin k ((extLeft A B).obj X) ((extLeft A B).obj ((toDerivedCategory' B).obj M)) :=
  HomFin.of_adj (adj_extLeft A B) (h.of_iso (Iso.refl _) (resExtIso M).symm)
    fun i ↦ (derivedRestrictionShiftIso _ i).app _

lemma HomVan.extLeft {X : derivedCategory' B} {M : DifferentialGradedModule.{u, u, u} B} {c : ℤ}
    (h : HomVan X ((toDerivedCategory' B).obj
      (absoluteTensorModule (regularModule (oppAlgebra A)) M)) c) :
    HomVan ((extLeft A B).obj X) ((extLeft A B).obj ((toDerivedCategory' B).obj M)) c :=
  HomVan.of_adj (adj_extLeft A B) (h.of_iso (Iso.refl _) (resExtIso M).symm)
    fun i ↦ (derivedRestrictionShiftIso _ i).app _

end ResExt

/-! ### `Q = extLeft P` -/

section QObj

variable {L : DifferentialGradedAlgebra.{u, u} k}

/-- `extLeft P ≅ extLeft K_0 ⊞ (extLeft K_1)⟦1⟧`. -/
def extKernPIso :
    (extLeft L (dga L)).obj (kernP L) ≅
      (extLeft L (dga L)).obj (kernObj L 0) ⊞ ((extLeft L (dga L)).obj (kernObj L 1))⟦(1 : ℤ)⟧ :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (extLeft L (dga L))
  (extLeft L (dga L)).mapBiprod _ _ ≪≫
    biprod.mapIso (Iso.refl _) (((extLeft L (dga L)).commShiftIso (1 : ℤ)).app _)

lemma homFin_extKernP [∀ n, FiniteDimensional k (L.grading n)] :
    HomFin k ((extLeft L (dga L)).obj (kernP L)) ((extLeft L (dga L)).obj (kernP L)) := by
  have h : ∀ b a : Fin 2, HomFin k ((extLeft L (dga L)).obj (kernObj L b))
      ((extLeft L (dga L)).obj (kernObj L a)) := fun b a ↦ (homFin_kern_extKern b a).extLeft
  refine HomFin.of_iso ?_ extKernPIso.symm extKernPIso.symm
  exact ((h 0 0).biprod_right ((h 0 1).shift_right 1)).biprod_left
    (((h 1 0).biprod_right ((h 1 1).shift_right 1)).shift_left 1)

lemma homVan_extKernP (hL : IsConnective L) :
    HomVan ((extLeft L (dga L)).obj (kernP L)) ((extLeft L (dga L)).obj (kernP L)) 0 := by
  have h : ∀ b a : Fin 2, HomVan ((extLeft L (dga L)).obj (kernObj L b))
      ((extLeft L (dga L)).obj (kernObj L a)) (((a.castSucc : Fin 3) : ℤ) - (b.castSucc : Fin 3)) :=
    fun b a ↦ (homVan_kern_extKern hL b a).extLeft
  refine HomVan.of_iso ?_ extKernPIso.symm extKernPIso.symm
  refine HomVan.biprod_left (HomVan.biprod_right ((h 0 0).mono (by simp))
    (((h 0 1).shift_right 1).mono (by simp))) ?_
  refine (HomVan.biprod_right ((h 1 0).mono (c' := -1) (by simp))
    (((h 1 1).shift_right 1).mono (c' := -1) (by simp))).shift_left 1 |>.mono (by simp)

/-- **`Q` has no positive self-extensions.** -/
lemma qobj_pos (D : RelationBlockData k) (i : ℤ) (hi : 0 < i) :
    Subsingleton (Qobj D ⟶ (Qobj D)⟦i⟧) :=
  homVan_extKernP (isConnective_freeQuiver D.L) i hi

/-- **`End(Q)` is finite-dimensional.** -/
lemma qobj_fin (D : RelationBlockData k) : FiniteDimensional k (Qobj D ⟶ Qobj D) :=
  haveI := homFin_extKernP (L := D.L.toDGA) 0
  (Linear.homCongr k (Iso.refl _) ((shiftFunctorZero _ ℤ).app (Qobj D))).finiteDimensional

end QObj

end GorensteinSymmetry.Part4
