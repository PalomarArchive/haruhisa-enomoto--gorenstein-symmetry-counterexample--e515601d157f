module

public import GorensteinSymmetry.Part4.DirectedProper
public import GorensteinSymmetry.Part4.TruncationGeneration
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCohomology

/-! # Finite cell modules over vertex idempotents

For a dg algebra `C` with a family of closed degree-zero idempotents `e_x`, a cell module is
built from the shifted vertex projectives `e_x C[n]` by finitely many mapping cones. Cell
modules are orthogonal on the left to the acyclic modules, so morphisms out of them in the
derived category are homotopy classes of dg maps, and they are compact. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open DirectedStructure Part23

universe u

variable {k : Type u} [Field k]

/-- A family of closed degree-zero idempotents of a dg algebra. -/
structure Idems (C : DifferentialGradedAlgebra.{u, u} k) where
  ι : Type
  e : ι → C.A
  e_mem : ∀ x, e x ∈ C.grading 0
  d_e : ∀ x, C.d (e x) = 0
  e_mul_self : ∀ x, e x * e x = e x

namespace Idems

variable {C : DifferentialGradedAlgebra.{u, u} k} (E : Idems C)

lemma d_e_mul (x : E.ι) (y : C.A) : C.d (E.e x * y) = E.e x * C.d y := by
  induction y using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | homogeneous y =>
    rw [C.leibniz 0 _ _ _ (E.e_mem x) y.2, E.d_e]
    simp
  | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]

/-- Left multiplication by `e_x` on the regular module. -/
def leftMul (x : E.ι) : regularModule C ⟶ regularModule C where
  toFun := LinearMap.mulLeft k (E.e x)
  map_smul y a := by
    change E.e x * (y * a) = E.e x * y * a
    rw [mul_assoc]
  map_grading n y hy := by
    have := SetLike.mul_mem_graded (E.e_mem x) hy
    simpa using this
  map_d := LinearMap.ext fun y ↦ (E.d_e_mul x y).symm

lemma leftMul_idem (x : E.ι) : E.leftMul x ≫ E.leftMul x = E.leftMul x :=
  Hom.ext (LinearMap.ext fun y ↦ by
    change E.e x * (E.e x * y) = E.e x * y
    rw [← mul_assoc, E.e_mul_self])

/-- The vertex projective `e_x C`. -/
abbrev proj (x : E.ι) : DifferentialGradedModule.{u, u, u} C := fixObj (E.leftMul x)

end Idems

/-- **Cell modules**: built from shifted vertex projectives by mapping cones, up to
isomorphism. -/
inductive IsCell {C : DifferentialGradedAlgebra.{u, u} k} (E : Idems C) :
    DifferentialGradedModule.{u, u, u} C → Prop
  | zero (M : DifferentialGradedModule.{u, u, u} C) : Subsingleton M.M → IsCell E M
  | proj (x : E.ι) : IsCell E (E.proj x)
  | ofShift {M : DifferentialGradedModule.{u, u, u} C} (n : ℤ) :
      IsCell E M → IsCell E (shift M n)
  | cone {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N) :
      IsCell E M → IsCell E N → IsCell E (coneModule f)
  | iso {M N : DifferentialGradedModule.{u, u, u} C} (e : M ≅ N) : IsCell E M → IsCell E N

namespace IsCell

variable {C : DifferentialGradedAlgebra.{u, u} k} {E : Idems C}

/-- The class of modules orthogonal on the left to the acyclics, as a property of modules. -/
abbrev KProj (M : DifferentialGradedModule.{u, u, u} C) : Prop :=
  (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj M)

lemma kProj_proj (x : E.ι) : KProj (E.proj x) := by
  intro Y f hY
  have hr := leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := C)
    ((toHomotopyCategory C).map (fixRetr (E.leftMul_idem x)) ≫ f) hY
  have hret : (toHomotopyCategory C).map (𝟙 _ - E.leftMul x).kernelι ≫
      (toHomotopyCategory C).map (fixRetr (E.leftMul_idem x)) = 𝟙 _ := by
    rw [← Functor.map_comp, fix_retract, CategoryTheory.Functor.map_id]
  rw [← Category.id_comp f, ← hret, Category.assoc, hr, comp_zero]

lemma kProj_cone {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N) (hM : KProj M)
    (hN : KProj N) : KProj (coneModule f) :=
  (acyclic' C).leftOrthogonal.ext_of_isTriangulatedClosed₃ _
    (mappingConeTriangle_mem_distTriang f) hM hN

lemma kProj_shift {M : DifferentialGradedModule.{u, u, u} C} (n : ℤ) (h : KProj M) :
    KProj (shift M n) := by
  have hshift : (((toHomotopyCategory C).obj M)⟦n⟧) = (toHomotopyCategory C).obj (shift M n) :=
    CategoryTheory.Quotient.functor_obj_shift (homotopyRel C) ℤ M n
  rw [KProj, ← hshift]
  exact ObjectProperty.le_shift (acyclic' C).leftOrthogonal n _ h

/-- **Cell modules are orthogonal on the left to the acyclic modules.** -/
lemma kProj {M : DifferentialGradedModule.{u, u, u} C} (h : IsCell E M) : KProj M := by
  induction h with
  | zero M hM =>
    intro Y f _
    have : IsZero ((toHomotopyCategory C).obj M) :=
      (toHomotopyCategory C).map_isZero (by
        rw [IsZero.iff_id_eq_zero]
        exact Hom.ext (LinearMap.ext fun x ↦ Subsingleton.elim _ _))
    exact this.eq_of_src _ _
  | proj x => exact kProj_proj x
  | ofShift n _ hM => exact kProj_shift n hM
  | cone f _ _ hM hN => exact kProj_cone f hM hN
  | iso e _ hM => exact leftOrthogonal_acyclic_of_iso C e hM

/-- Morphisms in the derived category out of a cell module are homotopy classes of dg maps. -/
lemma bijective_q_map {M : DifferentialGradedModule.{u, u, u} C} (h : IsCell E M)
    (N : DifferentialGradedModule.{u, u, u} C) :
    Function.Bijective ((quasiIsomorphisms' C).Q.map :
      ((toHomotopyCategory C).obj M ⟶ (toHomotopyCategory C).obj N) → _) :=
  bijective_q_map_of_leftOrthogonal h.kProj _

/-- Every morphism in the derived category out of a cell module is the image of a dg map. -/
lemma exists_map_eq {M N : DifferentialGradedModule.{u, u, u} C} (h : IsCell E M)
    (φ : (toDerivedCategory' C).obj M ⟶ (toDerivedCategory' C).obj N) :
    ∃ f : M ⟶ N, (toDerivedCategory' C).map f = φ := by
  obtain ⟨g, hg⟩ := (h.bijective_q_map N).2 φ
  obtain ⟨f, rfl⟩ := (toHomotopyCategory C).map_surjective g
  exact ⟨f, hg⟩

/-- The distinguished triangle of a mapping cone in the derived category. -/
lemma cone_distTriang {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N) :
    (quasiIsomorphisms' C).Q.mapTriangle.obj (mappingConeTriangle f) ∈
      distTriang (derivedCategory' C) :=
  (quasiIsomorphisms' C).Q.map_distinguished _ (mappingConeTriangle_mem_distTriang f)

lemma isCompactObject_proj (x : E.ι) :
    IsCompactObject.{u} ((toDerivedCategory' C).obj (E.proj x)) :=
  isCompactObject_of_retract (inferInstance : IsCompactObject.{u}
      ((toDerivedCategory' C).obj (regularModule C)))
    ((toDerivedCategory' C).map (𝟙 _ - E.leftMul x).kernelι)
    ((toDerivedCategory' C).map (fixRetr (E.leftMul_idem x)))
    (by rw [← Functor.map_comp, fix_retract, CategoryTheory.Functor.map_id])

/-- **Cell modules are compact.** -/
lemma isCompactObject {M : DifferentialGradedModule.{u, u, u} C} (h : IsCell E M) :
    IsCompactObject.{u} ((toDerivedCategory' C).obj M) := by
  induction h with
  | zero M hM =>
    exact isCompactObject_of_retract (inferInstance : IsCompactObject.{u}
      ((toDerivedCategory' C).obj (regularModule C))) 0 0
      ((isZero_toDerived_of_subsingleton M hM).eq_of_src _ _)
  | proj x => exact isCompactObject_proj x
  | ofShift n _ hM =>
    exact isCompactObject_of_iso (toDerivedShiftIso _ n) (isCompactObject_shift hM n)
  | cone f _ _ hM hN => exact isCompactObject_obj₃ _ (cone_distTriang f) hM hN
  | iso e _ hM => exact isCompactObject_of_iso ((toDerivedCategory' C).mapIso e).symm hM

end IsCell

/-! ### The cell objects of the derived category -/

variable {C : DifferentialGradedAlgebra.{u, u} k} (E : Idems C)

/-- The objects of `D(C)` isomorphic to the image of a cell module. -/
def cellObj : ObjectProperty (derivedCategory' C) :=
  fun X ↦ ∃ M, IsCell E M ∧ Nonempty ((toDerivedCategory' C).obj M ≅ X)

instance : (cellObj E).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨M, hM, ⟨e'⟩⟩ ↦ ⟨M, hM, ⟨e' ≪≫ e⟩⟩

lemma cellObj_obj {M : DifferentialGradedModule.{u, u, u} C} (h : IsCell E M) :
    cellObj E ((toDerivedCategory' C).obj M) := ⟨M, h, ⟨Iso.refl _⟩⟩

lemma cellObj_ext₃ (T : Triangle (derivedCategory' C)) (hT : T ∈ distTriang _)
    (h₁ : cellObj E T.obj₁) (h₂ : cellObj E T.obj₂) : cellObj E T.obj₃ := by
  obtain ⟨M, hM, ⟨e₁⟩⟩ := h₁
  obtain ⟨N, hN, ⟨e₂⟩⟩ := h₂
  obtain ⟨f, hf⟩ := hM.exists_map_eq (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ T (IsCell.cone_distTriang f) hT
    (Arrow.isoMk e₁ e₂ (by
      change e₁.hom ≫ T.mor₁ = (toDerivedCategory' C).map f ≫ e₂.hom
      rw [hf]; simp))
  exact ⟨_, IsCell.cone f hM hN, ⟨Triangle.π₃.mapIso e'⟩⟩

instance : (cellObj E).ContainsZero where
  exists_zero := by
    let Z := Hom.cokernelObj (𝟙 (regularModule C))
    have hZ : Subsingleton Z.M := by
      constructor
      intro a b
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq]
      exact ⟨a - b, rfl⟩
    exact ⟨_, isZero_toDerived_of_subsingleton Z hZ, cellObj_obj E (IsCell.zero Z hZ)⟩

instance (n : ℤ) : (cellObj E).IsStableUnderShiftBy n where
  le_shift _ := fun ⟨M, hM, ⟨e⟩⟩ ↦
    ⟨shift M n, IsCell.ofShift n hM, ⟨toDerivedShiftIso M n ≪≫ (CategoryTheory.shiftFunctor _ n).mapIso e⟩⟩

instance : (cellObj E).IsStableUnderShift ℤ where

instance : (cellObj E).IsTriangulated where
  ext₂' T hT h₁ h₃ := by
    refine ObjectProperty.le_isoClosure _ _ ?_
    have := cellObj_ext₃ E _ (inv_rot_of_distTriang _ hT)
      ((cellObj E).le_shift (-1) _ h₃) h₁
    exact this

/-! ### Bounded objects from their cohomology -/

section Bounded

variable {B : DifferentialGradedAlgebra.{u, u} k}
  (T : ObjectProperty (derivedCategory' B)) [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]

/-- A dg module concentrated in degree `0` with finite-dimensional cohomology is
finite-dimensional. -/
lemma finiteDimensional_of_concentrated (H : DifferentialGradedModule.{u, u, u} B)
    (hH : ∀ q ≠ 0, H.grading q = ⊥)
    (hfin : FiniteDimensional k ((dH B 0).obj ((toDerivedCategory' B).obj H))) :
    FiniteDimensional k H.M := by
  classical
  let K := H.toCochainComplex
  have hz : ∀ q ≠ 0, IsZero (K.X q) := fun q hq ↦ by
    have : Subsingleton (H.grading q) := by rw [hH q hq]; infer_instance
    have : Subsingleton (K.X q) := this
    exact ModuleCat.isZero_of_subsingleton _
  have h1 : K.d 0 1 = 0 := (hz 1 one_ne_zero).eq_of_tgt _ _
  have h0 : K.d (-1) 0 = 0 := (hz (-1) (by norm_num)).eq_of_src _ _
  let e : (dH B 0).obj ((toDerivedCategory' B).obj H) ≅ K.X 0 :=
    (dHIso B 0).app H ≪≫ (K.isoHomologyπ (-1) 0 (by simp) h0).symm ≪≫
      K.iCyclesIso 0 1 (by simp) h1
  have hfin0 : FiniteDimensional k (H.grading 0) :=
    LinearEquiv.finiteDimensional e.toLinearEquiv
  have htop : H.grading 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← DirectSum.sum_support_decompose H.grading x]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    by_cases hq : q = 0
    · subst hq; exact (DirectSum.decompose H.grading x 0).2
    · have h := (DirectSum.decompose H.grading x q).2
      have h' : ((DirectSum.decompose H.grading x q : H.grading q) : H.M) ∈ (⊥ : Submodule k H.M) :=
        hH q hq ▸ h
      rw [(Submodule.mem_bot k).1 h']; exact Submodule.zero_mem _
  rw [htop] at hfin0
  exact LinearEquiv.finiteDimensional (LinearEquiv.ofTop ⊤ rfl)

variable {T}

lemma prop_of_concentrated (hB : IsConnective B)
    (heart : ∀ H : DifferentialGradedModule.{u, u, u} B, (∀ q ≠ 0, H.grading q = ⊥) →
      FiniteDimensional k H.M → T ((toDerivedCategory' B).obj H))
    (X : derivedCategory' B) (a : ℤ) (hfin : FiniteDimensional k ((dH B a).obj X))
    (hq : ∀ q, q ≠ a → IsZero ((dH B q).obj X)) : T X := by
  obtain ⟨H, hH, ⟨e⟩⟩ := exists_concentrated hB (X⟦a⟧) (fun q hq' ↦
    IsZero.of_iso (hq (a + q) (by omega)) ((degreeZeroCohomologyOnLocalization' B).mapIso
      ((shiftFunctorAdd' (derivedCategory' B) a q (a + q) rfl).app X).symm))
  have hfin' : FiniteDimensional k ((dH B 0).obj ((toDerivedCategory' B).obj H)) := by
    let e' : (dH B 0).obj ((toDerivedCategory' B).obj H) ≅ (dH B a).obj X :=
      (dH B 0).mapIso e ≪≫ (degreeZeroCohomologyOnLocalization' B).mapIso
        ((shiftFunctorAdd' (derivedCategory' B) a 0 a (by simp)).app X).symm
    exact LinearEquiv.finiteDimensional e'.symm.toLinearEquiv
  have h := heart H hH (finiteDimensional_of_concentrated H hH hfin')
  have h' : T (X⟦a⟧) := T.prop_of_iso e h
  exact T.prop_of_iso ((shiftFunctorCompIsoId (derivedCategory' B) a (-a)
    (add_neg_cancel a)).app X) (T.le_shift (-a) _ h')

/-- **Bounded objects with finite-dimensional cohomology** lie in every triangulated
subcategory containing the finite-dimensional dg modules concentrated in degree `0`. -/
theorem prop_of_bounded (hB : IsConnective B)
    (heart : ∀ H : DifferentialGradedModule.{u, u, u} B, (∀ q ≠ 0, H.grading q = ⊥) →
      FiniteDimensional k H.M → T ((toDerivedCategory' B).obj H)) (a : ℤ) :
    ∀ (m : ℕ) (X : derivedCategory' B), (∀ q, FiniteDimensional k ((dH B q).obj X)) →
      (∀ q, (q < a ∨ a + m < q) → IsZero ((dH B q).obj X)) → T X
  | 0, X, hfin, hq => prop_of_concentrated hB heart X a (hfin a) (fun q hne ↦ hq q (by omega))
  | m + 1, X, hfin, hq => by
    let M := rep X
    let e := repIso X
    have hMq : ∀ q, (q < a ∨ a + (m + 1 : ℕ) < q) →
        IsZero ((dH B q).obj ((toDerivedCategory' B).obj M)) := fun q hq' ↦
      IsZero.of_iso (hq q hq') ((dH B q).mapIso e)
    have hMfin : ∀ q, FiniteDimensional k ((dH B q).obj ((toDerivedCategory' B).obj M)) :=
      fun q ↦ LinearEquiv.finiteDimensional ((dH B q).mapIso e).symm.toLinearEquiv
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle
      ((toDerivedCategory' B).map (smartTruncIncl M (a + m) hB))
    obtain ⟨hC₁, hC₂⟩ := dH_truncCone hB M (a + m) g h hT
    have hτe : T ((toDerivedCategory' B).obj (smartTrunc M (a + m) hB)) := by
      refine prop_of_bounded hB heart a m _ (fun q ↦ ?_) (fun q hq' ↦ ?_)
      · by_cases hqm : q ≤ a + m
        · have := (isIso_dH_map_iff (smartTruncIncl M (a + m) hB) q).2
            (quasiIsoAt_smartTruncIncl_of_le M (a + m) hB hqm)
          exact LinearEquiv.finiteDimensional (asIso ((dH B q).map
            ((toDerivedCategory' B).map (smartTruncIncl M (a + m) hB)))).symm.toLinearEquiv
        · have hz := (isZero_dH_iff _ q).2 (exactAt_smartTrunc_of_lt M (a + m) hB (by omega))
          have : Subsingleton ((dH B q).obj ((toDerivedCategory' B).obj
              (smartTrunc M (a + m) hB))) := ModuleCat.subsingleton_of_isZero hz
          infer_instance
      rcases hq' with hq' | hq'
      · have := (isIso_dH_map_iff (smartTruncIncl M (a + m) hB) q).2
          (quasiIsoAt_smartTruncIncl_of_le M (a + m) hB (by omega))
        exact IsZero.of_iso (hMq q (Or.inl hq')) (asIso ((dH B q).map
          ((toDerivedCategory' B).map (smartTruncIncl M (a + m) hB))))
      · exact (isZero_dH_iff _ q).2 (exactAt_smartTrunc_of_lt M (a + m) hB hq')
    have hCe : T C := by
      refine prop_of_concentrated hB heart C (a + m + 1) ?_ (fun q hne ↦ ?_)
      · have := hC₂ (a + m + 1) (by omega)
        exact LinearEquiv.finiteDimensional (asIso ((dH B (a + m + 1)).map g)).toLinearEquiv
      · by_cases hqm : q ≤ a + m
        · exact hC₁ q hqm
        · have := hC₂ q (by omega)
          exact IsZero.of_iso (hMq q (Or.inr (by omega))) (asIso ((dH B q).map g)).symm
    exact T.prop_of_iso e (T.ext_of_isTriangulatedClosed₂ _ hT hτe hCe)

end Bounded

/-! ### Compact objects over a finite directed algebra are cells -/

namespace DirectedStructure

variable {C : DifferentialGradedAlgebra.{u, u} k} (D : DirectedStructure C)

/-- The vertex idempotents of a directed structure. -/
abbrev toIdems : Idems C := ⟨D.ι, D.e, D.e_mem, D.d_e, D.e_mul_self⟩

/-- Simple modules lie in every triangulated subcategory containing the vertex projectives. -/
theorem prop_simple_of_proj (P : ObjectProperty (derivedCategory' C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms]
    (hproj : ∀ v, P ((toDerivedCategory' C).obj (D.proj v))) (v : D.ι) :
    P ((toDerivedCategory' C).obj (D.simple v)) := by
  classical
  let N := Finset.univ.sup D.rank
  have hN : ∀ w, D.rank w ≤ N := fun w ↦ Finset.le_sup (Finset.mem_univ w)
  suffices h : ∀ m, ∀ w, N - D.rank w = m → P ((toDerivedCategory' C).obj (D.simple w)) from
    h _ v rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hw
  let π := D.projToSimple w
  let K := π.kernelObj
  have hKfin : FiniteDimensional k K.M := by
    have := D.findim
    exact Module.Finite.of_injective
      (((((𝟙 _ - D.leftE w).ker).restrictScalars k).subtype).comp
        (((π.ker).restrictScalars k).subtype))
      (fun x y h ↦ Subtype.ext (Subtype.ext h))
  have hK : P ((toDerivedCategory' C).obj K) := by
    refine D.prop_of_finiteDimensional P (fun u ↦ D.rank w < D.rank u) (fun u hu ↦ ?_) K ?_
    · exact ih (N - D.rank u) (by have := hN u; omega) u rfl
    · rintro u ⟨x, hx⟩
      have hx1 : D.e w * x.1.1 = x.1.1 := (mem_proj_iff D w _).mp x.1.2
      have hx2 : D.chiLin w x.1.1 = 0 := x.2
      have hne : x.1.1 * D.e u ≠ 0 := fun h ↦ hx (Subtype.ext (Subtype.ext h))
      rw [← hx1] at hne
      rcases D.corner w u x.1.1 hne with h | h
      · subst h
        rw [e_mul_mul_e, hx2, zero_smul] at hne
        exact absurd rfl hne
      · exact h
  refine prop_right_of_ses P π.kernelι π (fun x y h ↦ Subtype.ext h)
    (D.projToSimple_surjective w) (fun y ↦ ?_) hK (hproj w)
  exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

/-- **Finite-dimensional modules over a finite directed algebra are cell objects.** -/
theorem cellObj_of_finiteDimensional (X : DifferentialGradedModule.{u, u, u} C)
    [FiniteDimensional k X.M] : cellObj D.toIdems ((toDerivedCategory' C).obj X) :=
  D.prop_of_finiteDimensional _ (fun _ ↦ True)
    (fun v _ ↦ D.prop_simple_of_proj _ (fun w ↦ cellObj_obj _ (IsCell.proj (E := D.toIdems) w)) v)
    X (fun _ _ ↦ trivial)

/-- **Compact objects over a connective finite directed algebra are cell objects.** -/
theorem cellObj_of_isCompactObject (hC : IsConnective C) (X : derivedCategory' C)
    (hX : IsCompactObject.{u} X) : cellObj D.toIdems X := by
  have := D.findim
  have hprop := compactHomProper_of_finiteDimensional C
  have hreg : IsCompactObject.{u} ((toDerivedCategory' C).obj (regularModule C)) := inferInstance
  have hfin : ∀ q, FiniteDimensional k ((dH C q).obj X) := fun q ↦ by
    have h1 := hprop.1 _ _ hreg (isCompactObject_shift hX q)
    have : FiniteDimensional k ((quasiIsomorphisms' C).Q.obj ((toHomotopyCategory C).obj
      (regularModule C)) ⟶ X⟦q⟧) := h1
    exact LinearEquiv.finiteDimensional (cohomologyLinearEquivHomRegular C q X).symm
  obtain ⟨N, hN⟩ := hprop.2 _ _ hreg hX
  refine prop_of_bounded hC (fun H _ _ ↦ D.cellObj_of_finiteDimensional H) (-N) (2 * N) X hfin
    (fun q hq ↦ ?_)
  have hs := hN q (by rcases hq with hq | hq <;> rw [lt_abs] <;> omega)
  have : Subsingleton ((dH C q).obj X) := (cohomologyLinearEquivHomRegular C q X).subsingleton_congr.2 hs
  exact ModuleCat.isZero_of_subsingleton _

end DirectedStructure

end GorensteinSymmetry.Part4
