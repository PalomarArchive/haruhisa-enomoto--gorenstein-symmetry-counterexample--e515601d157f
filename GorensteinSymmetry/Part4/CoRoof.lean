module

public import GorensteinSymmetry.Part4.RoofsAndRetracts
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallRoof

/-! # Co-roofs into a local object

Let `l ⊣ r` with `r` fully faithful, and let `E` be a family of compact test objects for `l`
(the hypotheses of `exists_roof_of_test_family`). Let `J` lie in the essential image of `r`, and
let `b₀ : K₀ ⟶ J` with `K₀` compact and `l b₀` invertible. Then every map `w : W ⟶ J` from a
compact `W` factors as `W ⟶ K ⟶ J` through a compact `K` under `K₀`, with `K₀ ⟶ K` inverted
by `l` and `K ⟶ J` restricting to `b₀`.

The proof takes a roof of `l w ≫ (l b₀)⁻¹` and glues it to `K₀` along the cone of the back
arrow. Maps into `J` are determined by `l`, and maps into `J` from objects killed by `l` vanish;
these two facts make the glued maps compatible. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance 10000] DifferentialGradedModule.instIsTriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u u' v'

variable {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {l : derivedCategory' C ⥤ D} {r : D ⥤ derivedCategory' C}

/-- Maps into an object of the essential image of `r` from an object killed by `l` vanish. -/
lemma eq_zero_of_isZero_of_essImage (adj : l ⊣ r) {Z J : derivedCategory' C} {J' : D}
    (eJ : r.obj J' ≅ J) (hZ : IsZero (l.obj Z)) (f : Z ⟶ J) : f = 0 := by
  have h : f ≫ eJ.inv = 0 := by
    apply (adj.homEquiv Z J').symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hZ.eq_of_src (l.map _) 0,
      hZ.eq_of_src (l.map _) 0]
  rw [← cancel_mono eJ.inv, h, zero_comp]

omit [Preadditive D] in
/-- Maps into an object of the essential image of `r` are determined by their image under `l`. -/
lemma eq_of_map_eq_of_essImage (adj : l ⊣ r) {Z J : derivedCategory' C} {J' : D}
    (eJ : r.obj J' ≅ J) {f₁ f₂ : Z ⟶ J} (h : l.map f₁ = l.map f₂) : f₁ = f₂ := by
  have h' : f₁ ≫ eJ.inv = f₂ ≫ eJ.inv := by
    apply (adj.homEquiv Z J').symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, l.map_comp, l.map_comp, h]
  simpa using congrArg (· ≫ eJ.hom) h'

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [l.CommShift ℤ] [l.IsTriangulated]

/-- Neeman's roof lemma, with locality expressed by membership in the essential image. -/
theorem exists_roof_of_test_family [IsTriangulated D] [LocallySmall.{u} D] [HasCoproducts.{u} D]
    (adj : l ⊣ r) (hff : r.FullyFaithful)
    {ι : Type u} (E : ι → derivedCategory' C)
    (hE : ∀ i, IsCompactObject.{u} (E i))
    (hlE : ∀ i, IsZero (l.obj (E i)))
    (hloc : ∀ Z : derivedCategory' C,
      (∀ i (n : ℤ), Subsingleton ((E i)⟦n⟧ ⟶ Z)) → ∃ W : D, Nonempty (r.obj W ≅ Z))
    {X Y : derivedCategory' C} (hX : IsCompactObject.{u} X)
    (φ : l.obj X ⟶ l.obj Y) :
    ∃ (X' : derivedCategory' C) (s : X' ⟶ X) (g : X' ⟶ Y),
      IsCompactObject.{u} X' ∧ IsIso (l.map s) ∧ l.map s ≫ φ = l.map g := by
  have : r.Full := hff.full
  have : r.Faithful := hff.faithful
  have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  have hunit : ∀ Z, (∀ i (n : ℤ) (f : (E i)⟦n⟧ ⟶ Z), f = 0) → IsIso (adj.unit.app Z) :=
    fun Z h ↦ (adj.isIso_unit_app_iff_mem_essImage).mpr
      (hloc Z fun i n ↦ subsingleton_of_forall_eq 0 (h i n))
  obtain ⟨X', s, g, hX', hs, hg⟩ := exists_roof_of_locallySmall adj E hE hlE hunit hX φ
  exact ⟨X', s, g, hX', hs, hg.symm⟩

/-- **Co-roofs into a local object.** -/
theorem exists_coroof
    [IsTriangulated D] [LocallySmall.{u} D] [HasCoproducts.{u} D]
    (adj : l ⊣ r) (hff : r.FullyFaithful)
    {ι : Type u} (E : ι → derivedCategory' C)
    (hE : ∀ i, IsCompactObject.{u} (E i))
    (hlE : ∀ i, IsZero (l.obj (E i)))
    (hloc : ∀ Z : derivedCategory' C,
      (∀ i (n : ℤ), Subsingleton ((E i)⟦n⟧ ⟶ Z)) → ∃ W : D, Nonempty (r.obj W ≅ Z))
    {J K₀ W : derivedCategory' C} {J' : D} (eJ : r.obj J' ≅ J)
    (hK₀ : IsCompactObject.{u} K₀) (hW : IsCompactObject.{u} W)
    (b₀ : K₀ ⟶ J) [IsIso (l.map b₀)] (w : W ⟶ J) :
    ∃ (K : derivedCategory' C) (a : K₀ ⟶ K) (b : K ⟶ J) (w' : W ⟶ K),
      IsCompactObject.{u} K ∧ IsIso (l.map a) ∧ a ≫ b = b₀ ∧ w' ≫ b = w := by
  obtain ⟨W', s, g, hW', hs, hsg⟩ :=
    exists_roof_of_test_family adj hff E hE hlE hloc hW (l.map w ≫ inv (l.map b₀))
  obtain ⟨Cs, v, wt, hTs⟩ := distinguished_cocone_triangle s
  have hCs0 : IsZero (l.obj Cs) :=
    (Triangle.isZero₃_iff_isIso₁ _ (l.map_distinguished _ hTs)).mpr hs
  have hCs_comp := isCompactObject_obj₃ _ hTs hW' hW
  -- The roof commutes on the nose after composing into `J`.
  have hsw : s ≫ w = g ≫ b₀ := by
    apply eq_of_map_eq_of_essImage adj eJ
    rw [l.map_comp, l.map_comp, ← hsg, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  -- Glue `K₀` to the cone of `s`.
  obtain ⟨K, a, c, hTK⟩ := distinguished_cocone_triangle₂ (wt ≫ g⟦(1 : ℤ)⟧')
  have hK : IsCompactObject.{u} K :=
    isCompactObject_obj₃ _ (inv_rot_of_distTriang _ hTK)
      (isCompactObject_shift hCs_comp (-1)) hK₀
  have ha : IsIso (l.map a) :=
    (Triangle.isZero₃_iff_isIso₁ _ (l.map_distinguished _ hTK)).mp hCs0
  obtain ⟨w₀, hw'₁, -⟩ := complete_distinguished_triangle_morphism₂ _ _ hTs hTK g (𝟙 Cs)
    (by simp)
  let w' : W ⟶ K := w₀
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hTK) b₀
    (eq_zero_of_isZero_of_essImage adj eJ
      (((shiftFunctor D (-1 : ℤ)).map_isZero hCs0).of_iso ((l.commShiftIso (-1 : ℤ)).app Cs))
      _)
  have hab : a ≫ b = b₀ := hb.symm
  refine ⟨K, a, b, w', hK, ha, hab, ?_⟩
  -- `w' ≫ b - w` vanishes on `s`, so it factors through `Cs`, which maps trivially into `J`.
  have h0 : s ≫ (w' ≫ b - w) = 0 := by
    dsimp at hw'₁
    rw [Preadditive.comp_sub, ← Category.assoc, hw'₁, Category.assoc, hab, hsw, sub_self]
  obtain ⟨z, hz⟩ := Triangle.yoneda_exact₂ _ hTs _ h0
  have hz0 : z = 0 := eq_zero_of_isZero_of_essImage adj eJ hCs0 z
  rw [hz0, comp_zero] at hz
  exact sub_eq_zero.mp hz

/-- A biproduct splits along a predicate on the index type. -/
def biproductSplitIso {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasFiniteBiproducts 𝒜]
    [HasBinaryBiproducts 𝒜]
    {J : Type} [Finite J] (F : J → 𝒜) (P : J → Prop) [DecidablePred P] :
    (⨁ F) ≅ (⨁ Subtype.restrict P F) ⊞ (⨁ Subtype.restrict (fun j ↦ ¬ P j) F) where
  hom := biprod.lift (biproduct.toSubtype F P) (biproduct.toSubtype F _)
  inv := biprod.desc (biproduct.fromSubtype F P) (biproduct.fromSubtype F _)
  hom_inv_id := by
    rw [biprod.lift_desc]
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    rw [Preadditive.comp_add, biproduct.ι_toSubtype_assoc, biproduct.ι_toSubtype_assoc,
      Category.comp_id]
    by_cases h : P j
    · simp [h, biproduct.ι_fromSubtype]
    · simp [h, biproduct.ι_fromSubtype]
  inv_hom_id := by
    have h₁ : biproduct.fromSubtype F P ≫ biproduct.toSubtype F (fun j ↦ ¬ P j) = 0 :=
      biproduct.hom_ext' _ _ fun j ↦ by
        rw [biproduct.ι_fromSubtype_assoc, biproduct.ι_toSubtype]
        simp [j.2]
    have h₂ : biproduct.fromSubtype F (fun j ↦ ¬ P j) ≫ biproduct.toSubtype F P = 0 :=
      biproduct.hom_ext' _ _ fun j ↦ by
        rw [biproduct.ι_fromSubtype_assoc, biproduct.ι_toSubtype]
        simp [j.2]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h₁, h₂]

/-! ### The essential image of `l` on compact objects -/

section EssImage

variable (l) in
/-- The essential image of `l` on compact objects. -/
def InEssImCompact (Y : D) : Prop :=
  ∃ R : derivedCategory' C, IsCompactObject.{u} R ∧ Nonempty (l.obj R ≅ Y)

omit [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [l.CommShift ℤ] [l.IsTriangulated] in
lemma InEssImCompact.of_iso {Y₁ Y₂ : D} (h : InEssImCompact l Y₁) (e : Y₁ ≅ Y₂) :
    InEssImCompact l Y₂ := by
  obtain ⟨R, hR, ⟨eR⟩⟩ := h
  exact ⟨R, hR, ⟨eR ≪≫ e⟩⟩

lemma InEssImCompact.zero : InEssImCompact l (0 : D) :=
  ⟨0, isCompactObject_of_retract (isCompactObject_q_regularModule C)
    (0 : (0 : derivedCategory' C) ⟶ _) 0 (by simp), ⟨l.mapZeroObject⟩⟩

/-- The essential image on compacts is closed under cones, by roofs. -/
lemma InEssImCompact.of_distTriang₃
    [IsTriangulated D] [LocallySmall.{u} D] [HasCoproducts.{u} D]
    (adj : l ⊣ r) (hff : r.FullyFaithful)
    {ι : Type u} (E : ι → derivedCategory' C)
    (hE : ∀ i, IsCompactObject.{u} (E i))
    (hlE : ∀ i, IsZero (l.obj (E i)))
    (hloc : ∀ Z : derivedCategory' C,
      (∀ i (n : ℤ), Subsingleton ((E i)⟦n⟧ ⟶ Z)) → ∃ W : D, Nonempty (r.obj W ≅ Z))
    {Y₁ Y₂ Y₃ : D} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) (h : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang D)
    (h₁ : InEssImCompact l Y₁) (h₂ : InEssImCompact l Y₂) : InEssImCompact l Y₃ := by
  obtain ⟨R₁, hR₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨R₂, hR₂, ⟨e₂⟩⟩ := h₂
  obtain ⟨R₁', t, k', hR₁', ht_iso, htk⟩ :=
    exists_roof_of_test_family adj hff E hE hlE hloc hR₁ (e₁.hom ≫ f ≫ e₂.inv)
  obtain ⟨R₃, u, v, hTR⟩ := distinguished_cocone_triangle k'
  have hR₃ : IsCompactObject.{u} R₃ := isCompactObject_obj₃ _ hTR hR₁' hR₂
  have hTl := l.map_distinguished _ hTR
  let e1' : l.obj R₁' ≅ Y₁ := asIso (l.map t) ≪≫ e₁
  have hsq : e1'.hom ≫ f = l.map k' ≫ e₂.hom := by
    dsimp [e1']
    calc (l.map t ≫ e₁.hom) ≫ f
        = (l.map t ≫ (e₁.hom ≫ f ≫ e₂.inv)) ≫ e₂.hom := by simp [Category.assoc]
      _ = l.map k' ≫ e₂.hom := by rw [htk]
  obtain ⟨eTri, -, -⟩ := exists_iso_of_arrow_iso _ _ hTl hT (Arrow.isoMk e1' e₂ hsq)
  exact ⟨R₃, hR₃, ⟨Triangle.π₃.mapIso eTri⟩⟩

variable [HasFiniteBiproducts D]

omit [HasFiniteBiproducts D] in
/-- The essential image on compacts is closed under binary biproducts. -/
lemma InEssImCompact.biprod [HasBinaryBiproducts (derivedCategory' C)] [l.Additive] {Y₁ Y₂ : D}
    (h₁ : InEssImCompact l Y₁) (h₂ : InEssImCompact l Y₂) : InEssImCompact l (Y₁ ⊞ Y₂) := by
  obtain ⟨R₁, hR₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨R₂, hR₂, ⟨e₂⟩⟩ := h₂
  let el : l.obj (R₁ ⊞ R₂) ≅ l.obj R₁ ⊞ l.obj R₂ :=
    { hom := biprod.lift (l.map biprod.fst) (l.map biprod.snd)
      inv := biprod.desc (l.map biprod.inl) (l.map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← l.map_comp, ← l.map_comp, ← l.map_add, biprod.total, l.map_id]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [← l.map_comp, l.map_id, l.map_zero] }
  exact ⟨R₁ ⊞ R₂, isCompactObject_biprod hR₁ hR₂, ⟨el ≪≫ biprod.mapIso e₁ e₂⟩⟩

/-- The essential image on compacts is closed under finite biproducts. -/
lemma InEssImCompact.biproduct [HasBinaryBiproducts (derivedCategory' C)] [l.Additive]
    {J : Type} [Fintype J] (F : J → D) (hF : ∀ j, InEssImCompact l (F j)) :
    InEssImCompact l (⨁ F) := by
  classical
  suffices ∀ (s : Finset J), InEssImCompact l (⨁ fun j : s ↦ F j.1) by
    have e : (⨁ fun j : (Finset.univ : Finset J) ↦ F j.1) ≅ ⨁ F :=
      { hom := biproduct.desc fun j ↦ biproduct.ι F j.1
        inv := biproduct.desc fun j ↦ biproduct.ι (fun j' : (Finset.univ : Finset J) ↦ F j'.1)
          ⟨j, Finset.mem_univ j⟩
        hom_inv_id := by apply biproduct.hom_ext'; intro j; simp
        inv_hom_id := by apply biproduct.hom_ext'; intro j; simp }
    exact (this Finset.univ).of_iso e
  intro s
  induction s using Finset.induction with
  | empty =>
    have h0 : IsZero (⨁ fun j : (∅ : Finset J) ↦ F j.1) := by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext'
      rintro ⟨j, hj⟩
      exact absurd hj (Finset.notMem_empty j)
    exact InEssImCompact.zero.of_iso
      { hom := 0, inv := 0, hom_inv_id := (isZero_zero _).eq_of_src _ _,
        inv_hom_id := h0.eq_of_src _ _ }
  | @insert a s ha ih =>
    let s' : Finset J := insert a s
    let eIns : F a ⊞ (⨁ fun j : s ↦ F j.1) ≅ ⨁ fun j : s' ↦ F j.1 :=
      { hom := biprod.desc
          (biproduct.ι (fun j : s' ↦ F j.1) ⟨a, Finset.mem_insert_self a s⟩)
          (biproduct.desc fun j : s ↦
            biproduct.ι (fun j' : s' ↦ F j'.1) ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        inv := biproduct.desc fun j : s' ↦
          if hj : j.1 = a then eqToHom (by rw [hj]) ≫ biprod.inl
          else biproduct.ι (fun j' : s ↦ F j'.1)
            ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩ ≫ biprod.inr
        hom_inv_id := by
          apply biprod.hom_ext'
          · simp
          · apply biproduct.hom_ext'
            intro j
            have hne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
            simp [hne]
        inv_hom_id := by
          apply biproduct.hom_ext'
          intro j
          by_cases hj : j.1 = a
          · have hsub : j = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext hj
            subst hsub
            simp
          · simp [hj] }
    exact ((hF a).biprod ih).of_iso eIns

/-- **Vertex summands lie in the essential image.** Let the values `⨁_{α} L_{α.1}` over the copy
indices of every vertex lie in the essential image, where the multiplicities are `1` at `p` and
`z_v + δ_{v i}` at `v ≠ p`. Then every `L_i` lies in it. -/
theorem InEssImCompact.vertex
    [IsTriangulated D] [LocallySmall.{u} D] [HasCoproducts.{u} D]
    [HasBinaryBiproducts (derivedCategory' C)] [l.Additive]
    (adj : l ⊣ r) (hff : r.FullyFaithful)
    {ι : Type u} (E : ι → derivedCategory' C)
    (hE : ∀ i, IsCompactObject.{u} (E i))
    (hlE : ∀ i, IsZero (l.obj (E i)))
    (hloc : ∀ Z : derivedCategory' C,
      (∀ i (n : ℤ), Subsingleton ((E i)⟦n⟧ ⟶ Z)) → ∃ W : D, Nonempty (r.obj W ≅ Z))
    {V : Type} [Fintype V] [DecidableEq V] (p : V) (Lv : V → D) (mult : V → V → ℕ)
    (z : V → ℕ) (hp : ∀ i, mult p i = 1)
    (hv : ∀ v, v ≠ p → ∀ i, mult v i = z v + if v = i then 1 else 0)
    (hAll : ∀ v, InEssImCompact l (⨁ fun α : (Σ i, Fin (mult v i)) ↦ Lv α.1))
    (i : V) : InEssImCompact l (Lv i) := by
  have hsplit : ∀ {Z Y : D}, InEssImCompact l Z → InEssImCompact l (Z ⊞ Y) →
      InEssImCompact l Y := fun hZ hZY ↦
    InEssImCompact.of_distTriang₃ adj hff E hE hlE hloc biprod.inl biprod.snd 0
      (binaryBiproductTriangle_distinguished _ _) hZ hZY
  -- the sum of all vertex summands
  let eP : (Σ i, Fin (mult p i)) ≃ V :=
    { toFun := fun α ↦ α.1
      invFun := fun v ↦ ⟨v, ⟨0, by have := hp v; omega⟩⟩
      left_inv := fun ⟨v, c⟩ ↦ by
        have h1 : (c : ℕ) < mult p v := c.2
        have h2 := hp v
        have : c = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
        exact (congrArg (Sigma.mk v) this).symm
      right_inv := fun _ ↦ rfl }
  have hS : InEssImCompact l (⨁ Lv) :=
    (hAll p).of_iso (biproduct.whiskerEquiv eP fun _ ↦ Iso.refl _)
  have hNeP : ∀ v : V, v ≠ p → InEssImCompact l (Lv v) := by
    intro v hvp
    let F := fun α : (Σ i, Fin (mult v i)) ↦ Lv α.1
    let P := fun α : (Σ i, Fin (mult v i)) ↦ (α.2 : ℕ) < z v
    -- the copies below `z v` form `z v` copies of the sum of all vertex summands
    let eLow : (Σ _ : Fin (z v), V) ≃ {α // P α} :=
      { toFun := fun c ↦ ⟨⟨c.2, ⟨c.1, by
            have h1 := c.1.2
            have h2 := hv v hvp c.2
            split_ifs at h2 <;> omega⟩⟩, c.1.2⟩
        invFun := fun α ↦ ⟨⟨α.1.2, α.2⟩, α.1.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hLow : InEssImCompact l (⨁ Subtype.restrict P F) :=
      (InEssImCompact.biproduct (fun _ : Fin (z v) ↦ ⨁ Lv) fun _ ↦ hS).of_iso
        (biproductBiproductIso (fun _ : Fin (z v) ↦ V) (fun _ i ↦ Lv i) ≪≫
          biproduct.whiskerEquiv (f := fun p : (Σ _ : Fin (z v), V) ↦ Lv p.2)
            (g := Subtype.restrict P F) eLow fun _ ↦ Iso.refl _)
    have hHigh := hsplit hLow ((hAll v).of_iso (biproductSplitIso F P))
    -- the remaining copy is `L_v`
    have hlt : z v < mult v v := by have := hv v hvp v; simp at this; omega
    let top : {α // ¬ P α} := ⟨⟨v, ⟨z v, hlt⟩⟩, lt_irrefl _⟩
    have huniq : ∀ α : {α // ¬ P α}, α = top := by
      rintro ⟨⟨w, c⟩, hc⟩
      have hc' : z v ≤ c := not_lt.1 hc
      have hcw : (c : ℕ) < mult v w := c.2
      have hm := hv v hvp w
      have hw : v = w := by
        by_contra h
        simp only [h, ↓reduceIte] at hm
        omega
      subst hw
      simp only [↓reduceIte] at hm
      have : c = ⟨z v, hlt⟩ := Fin.ext (by simp only; omega)
      subst this
      rfl
    let _ : Unique {α // ¬ P α} := ⟨⟨top⟩, huniq⟩
    exact hHigh.of_iso (biproductUniqueIso _)
  by_cases hi : i = p
  · subst hi
    let J := {v : V // v ≠ i}
    have hRest : InEssImCompact l (⨁ fun j : J ↦ Lv j.1) :=
      InEssImCompact.biproduct (fun j : J ↦ Lv j.1) (fun j ↦ hNeP j.1 j.2)
    let eSplit : (⨁ Lv) ≅ (⨁ fun j : J ↦ Lv j.1) ⊞ Lv i :=
      { hom := biproduct.desc fun v : V ↦
          if hv : v = i then eqToHom (by rw [hv]) ≫ biprod.inr
          else biproduct.ι (fun j : J ↦ Lv j.1) ⟨v, hv⟩ ≫ biprod.inl
        inv := biprod.desc (biproduct.desc fun j : J ↦ biproduct.ι Lv j.1) (biproduct.ι Lv i)
        hom_inv_id := by
          apply biproduct.hom_ext'
          intro v
          by_cases hv : v = i
          · subst hv; simp
          · simp [hv]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biproduct.hom_ext'
            rintro ⟨v, hv⟩
            simp [hv]
          · simp }
    exact hsplit hRest (hS.of_iso eSplit)
  · exact hNeP i hi

end EssImage

end GorensteinSymmetry.Part4
