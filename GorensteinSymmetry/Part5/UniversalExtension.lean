module

public import GorensteinSymmetry.Part5.ShiftedHom

/-! # Lowering amplitude by a universal extension

We work with shifts of the source. In the critical degree, exactness
reduces the vanishing to a nondegenerate composition pairing. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5.Triangular
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra.{u, u} k}

attribute [local instance] hasFiniteBiproducts_derivedCategory'

private lemma subsingleton_from_copies {a Y : derivedCategory' T}
    (m : ℕ) (h : Subsingleton (a ⟶ Y)) : Subsingleton ((⨁ fun _ : Fin m ↦ a) ⟶ Y) :=
  ⟨fun _ _ ↦ biproduct.hom_ext' _ _ fun _ ↦ h.elim _ _⟩

private lemma subsingleton_to_copies {X a : derivedCategory' T}
    (m : ℕ) (h : Subsingleton (X ⟶ a)) : Subsingleton (X ⟶ (⨁ fun _ : Fin m ↦ a)) :=
  ⟨fun _ _ ↦ biproduct.hom_ext _ _ fun _ ↦ h.elim _ _⟩

/-- Suppose a has no nonzero-degree self maps, U is left orthogonal to a, and maps out of
a detect the bottom degree of the graded endomorphisms of U. Complete a
right add(a)-approximation of U to a triangle. The cone W together with
a[1] generates the same thick subcategory and drops the bottom degree. -/
lemma exists_universal_extension {d : ℕ} {U a : derivedCategory' T}
    (hfin : FiniteDimensional k (a ⟶ U))
    (haa : ∀ i : ℤ, i ≠ 0 → Subsingleton (a ⟶ a⟦i⟧))
    (hua : ∀ i : ℤ, Subsingleton (U ⟶ a⟦i⟧))
    (huu : ∀ n : ℤ, n < 0 ∨ (d : ℤ) + 1 < n → Subsingleton (U⟦n⟧ ⟶ U))
    (hau : ∀ n : ℤ, n < 0 ∨ (d : ℤ) + 1 < n → Subsingleton (a⟦n⟧ ⟶ U))
    (hdetect : ∀ f : U⟦(d : ℤ) + 1⟧ ⟶ U,
      (∀ x : a ⟶ U, x⟦(d : ℤ) + 1⟧' ≫ f = 0) → f = 0) :
    ∃ u' : derivedCategory' T,
      (∀ i : ℤ, 0 < i ∨ i < -(d : ℤ) → Subsingleton (u' ⟶ u'⟦i⟧)) ∧
      ∀ (P : ObjectProperty (derivedCategory' T)) [P.IsTriangulated] [P.IsStableUnderRetracts],
        P u' ↔ P U ∧ P a := by
  classical
  let m := Module.finrank k (a ⟶ U)
  let e := Module.finBasis k (a ⟶ U)
  let A := ⨁ fun _ : Fin m ↦ a
  let p : A ⟶ U := biproduct.desc e
  obtain ⟨W, α, β, hd⟩ := distinguished_cocone_triangle p
  let w := a⟦(1 : ℤ)⟧
  have hα (x : a ⟶ U) : x ≫ α = 0 := by
    have hp : p ≫ α = 0 := comp_distTriang_mor_zero₁₂ _ hd
    rw [← e.sum_repr x, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : biproduct.ι (fun _ : Fin m ↦ a) j ≫ p = e j := biproduct.ι_desc e j
    rw [Linear.smul_comp, ← hj, Category.assoc, hp, comp_zero, smul_zero]
  refine ⟨W ⊞ w, fun i hi ↦ ?_, fun P _ _ ↦ ?_⟩
  · have hi₀ : i ≠ 0 := by omega
    have hww : Subsingleton (w ⟶ w⟦i⟧) := by
      rw [subsingleton_hom_shift_shift _ a 1 i (1+i) rfl, subsingleton_shift_hom_iff,
        subsingleton_hom_shift_shift _ _ _ _ i (by omega)]
      exact haa i hi₀
    -- In degree one, all maps a → U die under α. In the other degrees
    -- the vanishing follows from the support of Hom(a, U).
    have hAW : Subsingleton (w ⟶ W⟦i⟧) := by
      rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ _ _ (-(1-i)) (by omega),
        ← subsingleton_shift_hom_iff]
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      have hAB : Subsingleton (a⟦1-i⟧ ⟶ A⟦(1 : ℤ)⟧) := by
        rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ _ _ (-(-i)) (by omega),
          ← subsingleton_shift_hom_iff]
        apply subsingleton_to_copies
        rw [subsingleton_shift_hom_iff, neg_neg]
        exact haa i hi₀
      obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ hd x (hAB.elim _ _)
      change g ≫ α = 0
      by_cases h : 1 - i = 0
      · let b : a⟦1-i⟧ ≅ a := (shiftFunctorZero' _ (1-i) h).app a
        rw [← cancel_epi b.inv, comp_zero, ← Category.assoc, hα]
      · rw [(hau (1-i) (by omega)).elim g 0, zero_comp]
    have hWw : Subsingleton (W ⟶ w⟦i⟧) := by
      refine subsingleton_of_forall_eq 0 fun f ↦ ?_
      have hu : Subsingleton (U ⟶ w⟦i⟧) := by
        rw [subsingleton_hom_shift_shift _ a 1 i (1+i) rfl]
        exact hua _
      obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ _ hd f (hu.elim _ _)
      have h : Subsingleton (A⟦(1 : ℤ)⟧ ⟶ w⟦i⟧) := by
        rw [subsingleton_shift_hom_iff]
        exact subsingleton_from_copies m ((subsingleton_shift_hom_iff a _ 1).mp hww)
      rw [h.elim g 0, comp_zero]
    refine subsingleton_biprod_shift ?_ hWw hAW hww
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    -- Lift the restriction of f to a map U[-i] → U. At the boundary
    -- its composites with all shifted maps from a vanish by exactness.
    have hαf : α ≫ f = 0 := by
      let adj := (shiftEquiv (derivedCategory' T) i).symm.toAdjunction
      let g : U⟦-i⟧ ⟶ W := (adj.homEquiv _ _).symm (α ≫ f)
      have hg (x : a ⟶ U) : x⟦-i⟧' ≫ g = 0 := by
        refine (adj.homEquiv_naturality_left_symm x (α ≫ f)).symm.trans ?_
        rw [← Category.assoc, hα, zero_comp]
        simp [adj]
      have hUB : Subsingleton (U⟦-i⟧ ⟶ A⟦(1 : ℤ)⟧) := by
        rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ _ _ (-( -i - 1)) (by omega),
          ← subsingleton_shift_hom_iff]
        apply subsingleton_to_copies
        rw [subsingleton_shift_hom_iff]
        exact hua _
      obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₃ _ hd g (hUB.elim _ _)
      change g = t ≫ α at ht
      have ht₀ : t = 0 := by
        by_cases h : -i = (d : ℤ) + 1
        · have hkill (x : a ⟶ U) : x⟦-i⟧' ≫ t = 0 := by
            have h₀ : (x⟦-i⟧' ≫ t) ≫ α = 0 := by rw [Category.assoc, ← ht, hg]
            obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hd _ h₀
            have ha : Subsingleton (a⟦-i⟧ ⟶ A) := by
              apply subsingleton_to_copies
              rw [subsingleton_shift_hom_iff, neg_neg]
              exact haa i hi₀
            rw [hy, ha.elim y 0, zero_comp]
          exact (show ∀ z : U⟦-i⟧ ⟶ U, (∀ x : a ⟶ U, x⟦-i⟧' ≫ z = 0) → z = 0 by
            rw [h]; exact hdetect) t hkill
        · exact (huu (-i) (by omega)).elim _ _
      have hg₀ : g = 0 := by rw [ht, ht₀, zero_comp]
      apply (adj.homEquiv _ _).symm.injective
      exact hg₀.trans (by simp [adj])
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ _ hd f hαf
    have h : Subsingleton (A⟦(1 : ℤ)⟧ ⟶ W⟦i⟧) := by
      rw [subsingleton_shift_hom_iff]
      exact subsingleton_from_copies m ((subsingleton_shift_hom_iff a _ 1).mp hAW)
    rw [h.elim g 0, comp_zero]
  · have hA (ha : P a) : P A := mem_of_biproduct P _ fun _ ↦ ha
    constructor
    · intro h
      have hw : P w := P.prop_of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ h
      have ha := (P.prop_shift_iff_of_isStableUnderShift a (1 : ℤ)).mp hw
      have hW : P W := P.prop_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ h
      exact ⟨P.ext_of_isTriangulatedClosed₂ _ hd (hA ha) hW, ha⟩
    · rintro ⟨hU, ha⟩
      exact P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished W w)
        (P.ext_of_isTriangulatedClosed₃ _ hd (hA ha) hU) (P.le_shift _ a ha)

/-- The exceptional row v represents Hom from Λu on the embedded category.
The Serre pairing makes the boundary composition nondegenerate. -/
lemma reduce_by_exceptional_row {C : DifferentialGradedAlgebra.{u, u} k} {d : ℕ}
    (hfin : CompactHomFinite k C) (hfinT : CompactHomFinite k T)
    {u L : derivedCategory' C} (hu : IsCompactObject.{u} u) (p : LeftSerrePairing k u L)
    (h : ∀ n : ℤ, n < 0 ∨ (d : ℤ) + 1 < n → Subsingleton (u⟦n⟧ ⟶ u))
    {t : derivedCategory' C ⥤ derivedCategory' T} [t.Additive] [t.CommShift ℤ]
    (ht : t.FullyFaithful) (htu : IsCompactObject.{u} (t.obj u))
    {v : derivedCategory' T} (hv : IsCompactObject.{u} v)
    (hvv : ∀ i : ℤ, i ≠ 0 → Subsingleton (v ⟶ v⟦i⟧))
    (huv : ∀ i : ℤ, Subsingleton (t.obj u ⟶ v⟦i⟧))
    (ε : v ⟶ t.obj L) (he : ∀ X, Function.Bijective (fun x : L ⟶ X ↦ ε ≫ t.map x)) :
    ∃ u' : derivedCategory' T, IsCompactObject.{u} u' ∧
      (∀ i : ℤ, 0 < i ∨ i < -(d : ℤ) → Subsingleton (u' ⟶ u'⟦i⟧)) ∧
      thickObj k u' = (ObjectProperty.ofObj (fun b : Bool ↦ cond b (t.obj u) v)).triangEnvelope := by
  let D : ℤ := d + 1
  let a := v⟦-D⟧
  have haa (i : ℤ) (hi : i ≠ 0) : Subsingleton (a ⟶ a⟦i⟧) := by
    rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ i _ (i+D) (by omega),
      subsingleton_hom_shift_shift _ v _ _ i (by omega)]
    exact hvv _ hi
  have hua (i : ℤ) : Subsingleton (t.obj u ⟶ a⟦i⟧) := by
    rw [subsingleton_hom_shift_shift _ v _ _ (-D+i) rfl]
    exact huv _
  have huu (n : ℤ) (hn : n < 0 ∨ D < n) : Subsingleton ((t.obj u)⟦n⟧ ⟶ t.obj u) :=
    (((t.commShiftIso n).app u).homCongr (Iso.refl _)).subsingleton_congr.mp
      (ht.homEquiv.subsingleton_congr.mp (h _ hn))
  have hau (n : ℤ) (hn : n < 0 ∨ D < n) : Subsingleton (a⟦n⟧ ⟶ t.obj u) := by
    have h₀ := h (D-n) (by dsimp only [D] at *; omega)
    have hd : Subsingleton (Module.Dual k (u⟦D-n⟧ ⟶ u)) :=
      ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [h₀.elim x 0, map_zero, map_zero]⟩
    have hL := (p.equiv _ (isCompactObject_shift hu (D-n))).injective.subsingleton
    rw [subsingleton_shift_hom_iff, subsingleton_shift_hom_iff,
      subsingleton_hom_shift_shift _ _ _ _ (D-n) (by omega)]
    exact ((Iso.refl v).homCongr ((t.commShiftIso _).app u)).subsingleton_congr.mp
      ((he _).surjective.subsingleton)
  have hdetect (f : (t.obj u)⟦D⟧ ⟶ t.obj u) (hf : ∀ x : a ⟶ t.obj u, x⟦D⟧' ≫ f = 0) :
      f = 0 := by
    let b := (t.commShiftIso D).app u
    obtain ⟨g, hg⟩ := (ht.map_bijective _ _).2 (b.hom ≫ f)
    have hg₀ : g = 0 := by
      have hD := isCompactObject_shift hu D
      apply ((p.toRightSerrePairing k hfin hu).equiv _ hD).injective
      rw [map_zero]
      apply LinearMap.ext
      intro δ
      have hδ : δ ≫ g = 0 := by
        let e : a⟦D⟧ ≅ v := (shiftFunctorCompIsoId _ (-D) D (by omega)).app v
        obtain ⟨x, hx⟩ := (CategoryTheory.shiftFunctor (derivedCategory' T) D).map_surjective (X := a) (Y := t.obj u)
          (e.hom ≫ ε ≫ t.map δ ≫ b.hom)
        have hzero := hf x
        rw [hx, Category.assoc, Category.assoc, Category.assoc, ← hg, ← t.map_comp] at hzero
        apply (he u).injective
        simp only [t.map_zero, comp_zero]
        exact (cancel_epi e.hom).mp (hzero.trans (comp_zero.symm))
      change p.equiv _ hD δ g = 0
      have htr := p.naturality hD hu g δ (𝟙 u)
      rwa [Category.comp_id, hδ, map_zero, LinearMap.zero_apply, eq_comm] at htr
    rw [hg₀, t.map_zero] at hg
    exact (cancel_epi b.hom).mp (hg.symm.trans comp_zero.symm)
  obtain ⟨u', hvan, hmem⟩ := exists_universal_extension (d := d)
    (hfinT _ _ (isCompactObject_shift hv (-D)) htu) haa hua huu hau hdetect
  let G := ObjectProperty.ofObj (fun b : Bool ↦ cond b (t.obj u) v)
  have heq : thickObj k u' = G.triangEnvelope := by
    apply le_antisymm
    · refine (ObjectProperty.triangEnvelope_le_iff _).mpr (ObjectProperty.singleton_le_iff.mpr ?_)
      exact (hmem G.triangEnvelope).mpr ⟨G.le_triangEnvelope _ ⟨true⟩,
        G.triangEnvelope.le_shift _ _ (G.le_triangEnvelope _ ⟨false⟩)⟩
    · obtain ⟨hu', ha⟩ := (hmem (thickObj k u')).mp (ObjectProperty.le_triangEnvelope _ _ ⟨()⟩)
      refine (ObjectProperty.triangEnvelope_le_iff _).mpr ?_
      rintro _ ⟨b⟩
      cases b
      · exact ((thickObj k u').prop_shift_iff_of_isStableUnderShift v (-D)).mp ha
      · exact hu'
  have hcomp : IsCompactObject.{u} u' := by
    have ⟨_, htri, _, _⟩ :=
      isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
        (D := derivedCategory' T)
    have : ObjectProperty.IsStableUnderRetracts (IsCompactObject.{u} (C := derivedCategory' T)) :=
      ⟨fun r hy ↦ isCompactObject_of_retract hy r.i r.r r.retract⟩
    exact (hmem IsCompactObject.{u}).mpr ⟨htu, isCompactObject_shift hv (-D)⟩
  exact ⟨u', hcomp, hvan, heq⟩

end GorensteinSymmetry.Part5
