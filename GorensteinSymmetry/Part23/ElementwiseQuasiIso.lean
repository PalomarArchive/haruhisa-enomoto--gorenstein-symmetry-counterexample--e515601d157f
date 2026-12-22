module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage

/-! # Quasi-isomorphisms checked on elements

A morphism of dg modules is a quasi-isomorphism when every cycle of the
target is homologous to the image of a cycle, and a cycle whose image is a
boundary is itself a boundary. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGradedAlgebra

universe u

variable {k : Type u} [Field k]

variable {T : DifferentialGradedAlgebra.{u, u} k}

/-- Extract the underlying element of `M.M` from a term of `M.toCochainComplex.X i`. -/
def cochainElemVal (M : DifferentialGradedModule.{u, u, u} T) (i : ℤ)
    (y : M.toCochainComplex.X i) : M.M :=
  Subtype.val (α := M.M) (p := (· ∈ M.grading i)) y

/-- Helper: differential of `M.toCochainComplex` from `i` to `j` (with `i + 1 = j`) is `M.d`. -/
lemma toCochainComplex_d_val (M : DifferentialGradedModule.{u, u, u} T) {i j : ℤ}
    (hij : i + 1 = j) (y : M.toCochainComplex.X i) :
    cochainElemVal M j (M.toCochainComplex.d i j y) = M.d (cochainElemVal M i y) := by
  rw [DifferentialGradedModule.toCochainComplex_d_eq_of_eq (A := T) M hij]
  cases hij
  rfl

/-- Characterization of exactness at degree `i` of `M.toCochainComplex` in elementwise terms. -/
lemma exactAt_toCochainComplex_iff (M : DifferentialGradedModule.{u, u, u} T) (i : ℤ) :
    M.toCochainComplex.ExactAt i ↔
      ∀ x ∈ M.grading i, M.d x = 0 → ∃ y ∈ M.grading (i - 1), M.d y = x := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_surjective_moduleCatToCycles]
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 :=
    ComplexShape.prev_eq' _ (show (i - 1) + 1 = i by omega)
  have hprev_rel : (ComplexShape.up ℤ).prev i + 1 = i := by rw [hprev]; omega
  have hnext_rel : i + 1 = (ComplexShape.up ℤ).next i :=
    (ComplexShape.next_eq' _ rfl).symm
  constructor
  · intro hsurj x hx hdx
    have hxker : (⟨x, hx⟩ : M.grading i) ∈ LinearMap.ker (M.toCochainComplex.sc i).g.hom := by
      change (M.toCochainComplex.d i ((ComplexShape.up ℤ).next i) (⟨x, hx⟩ : M.grading i)) = 0
      apply Subtype.ext
      exact (toCochainComplex_d_val M hnext_rel (⟨x, hx⟩ : M.grading i)).trans hdx
    obtain ⟨y, hy⟩ := hsurj ⟨⟨x, hx⟩, hxker⟩
    let y' : M.grading ((ComplexShape.up ℤ).prev i) := y
    have hy' : M.d y'.1 = x := by
      have h1 := congrArg (fun z : LinearMap.ker (M.toCochainComplex.sc i).g.hom ↦
        cochainElemVal M i z.1) hy
      exact (toCochainComplex_d_val M hprev_rel y).symm.trans h1
    exact ⟨y'.1, hprev ▸ y'.2, hy'⟩
  · intro h ⟨x, hker⟩
    let x' : M.grading i := x
    have hdx : M.d x'.1 = 0 := by
      have hval : cochainElemVal M ((ComplexShape.up ℤ).next i)
          (M.toCochainComplex.d i ((ComplexShape.up ℤ).next i) x) = 0 :=
        congrArg (cochainElemVal M ((ComplexShape.up ℤ).next i)) hker
      rw [toCochainComplex_d_val M hnext_rel] at hval
      exact hval
    obtain ⟨y, hy, hdy⟩ := h x'.1 x'.2 hdx
    refine ⟨(⟨y, hprev.symm ▸ hy⟩ : M.grading ((ComplexShape.up ℤ).prev i)), Subtype.ext (Subtype.ext ?_)⟩
    exact (toCochainComplex_d_val M hprev_rel (⟨y, hprev.symm ▸ hy⟩ :
      M.grading ((ComplexShape.up ℤ).prev i))).trans hdy

/-- Helper: `homologyMap` commutes with `homologyπ` on elements. -/
lemma moduleCat_homologyMap_homologyπ {S₁ S₂ : ShortComplex (ModuleCat.{u} k)} (f : S₁ ⟶ S₂)
    (w : S₁.cycles) :
    ShortComplex.homologyMap f (S₁.homologyπ w) = S₂.homologyπ (ShortComplex.cyclesMap f w) :=
  ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) w

/-- Helper: `moduleCatCyclesIso.hom ∘ cyclesMap f ∘ moduleCatCyclesIso.inv` acts by `f.τ₂` on
underlying elements of `ker g`. -/
lemma moduleCatCyclesIso_cyclesMap_val {S₁ S₂ : ShortComplex (ModuleCat.{u} k)} (f : S₁ ⟶ S₂)
    (z : LinearMap.ker S₁.g.hom) :
    (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap f (S₁.moduleCatCyclesIso.inv z))).1 =
      f.τ₂ z.1 := by
  have h1 : S₂.moduleCatLeftHomologyData.i
      (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap f (S₁.moduleCatCyclesIso.inv z))) =
      S₂.iCycles (ShortComplex.cyclesMap f (S₁.moduleCatCyclesIso.inv z)) := by simp
  have h2 : S₂.iCycles (ShortComplex.cyclesMap f (S₁.moduleCatCyclesIso.inv z)) =
      f.τ₂ (S₁.iCycles (S₁.moduleCatCyclesIso.inv z)) :=
    ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) (S₁.moduleCatCyclesIso.inv z)
  have h3 : S₁.iCycles (S₁.moduleCatCyclesIso.inv z) = z.1 := by simp
  exact h1.trans (h2.trans (congrArg f.τ₂ h3))

/-- Test surjectivity and injectivity on cohomology in a single degree. -/
theorem quasiIsoAt_of_elementwise {B : DifferentialGradedAlgebra.{u, u} k}
    {M N : DifferentialGradedModule.{u, u, u} B} (f : M ⟶ N)
    (i : ℤ)
    (hsurj : ∀ y, y ∈ N.grading i → N.d y = 0 →
      ∃ x ∈ M.grading i, M.d x = 0 ∧ ∃ w ∈ N.grading (i - 1), N.d w = f.toFun x - y)
    (hinj : ∀ x, x ∈ M.grading i → M.d x = 0 → ∀ w ∈ N.grading (i - 1), N.d w = f.toFun x →
      ∃ v ∈ M.grading (i - 1), M.d v = x) :
    QuasiIsoAt ((forgetToCochainComplex B).map f) i := by
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 :=
    ComplexShape.prev_eq' _ (show (i - 1) + 1 = i by omega)
  have hprev_rel : (ComplexShape.up ℤ).prev i + 1 = i := by rw [hprev]; omega
  have hnext_rel : i + 1 = (ComplexShape.up ℤ).next i :=
    (ComplexShape.next_eq' _ rfl).symm
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let φ := (forgetToCochainComplex B).map f
  let S₁ := M.toCochainComplex.sc i
  let S₂ := N.toCochainComplex.sc i
  let fm : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) _ i).map φ
  have hbij : Function.Bijective (ShortComplex.homologyMap fm) := by
    let e₁ := S₁.moduleCatHomologyIso
    let e₂ := S₂.moduleCatHomologyIso
    let g : S₁.moduleCatLeftHomologyData.H →ₗ[k] S₂.moduleCatLeftHomologyData.H :=
      (e₁.inv ≫ ShortComplex.homologyMap fm ≫ e₂.hom).hom
    suffices hg : Function.Bijective g by
      have hcomp : (ShortComplex.homologyMap fm : S₁.homology → S₂.homology) =
          (e₂.inv : _ → _) ∘ g ∘ (e₁.hom : _ → _) := by
        funext x
        change (ShortComplex.homologyMap fm) x =
          e₂.inv ((e₁.inv ≫ ShortComplex.homologyMap fm ≫ e₂.hom) (e₁.hom x))
        simp
      rw [hcomp]
      exact ((ConcreteCategory.isIso_iff_bijective e₂.inv).mp inferInstance).comp
        (hg.comp ((ConcreteCategory.isIso_iff_bijective e₁.hom).mp inferInstance))
    have hg_apply : ∀ z : LinearMap.ker S₁.g.hom,
        g (Submodule.Quotient.mk z) =
          Submodule.Quotient.mk ⟨(⟨f.toFun (z.1 : M.grading i).1,
            f.map_grading i _ (z.1 : M.grading i).2⟩ : N.grading i), by
            change N.toCochainComplex.d i ((ComplexShape.up ℤ).next i) _ = 0
            apply Subtype.ext
            let zv : M.grading i := z.1
            have hz : M.d zv.1 = 0 := by
              have hval := congrArg (cochainElemVal M ((ComplexShape.up ℤ).next i)) z.2
              exact (toCochainComplex_d_val M hnext_rel z.1).symm.trans hval
            have hfd := LinearMap.congr_fun f.map_d zv.1
            change f.toFun (M.d zv.1) = N.d (f.toFun zv.1) at hfd
            exact (toCochainComplex_d_val N hnext_rel _).trans
              (hfd.symm.trans (by rw [hz, map_zero]; rfl))⟩ := by
      intro z
      change e₂.hom ((ShortComplex.homologyMap fm) (e₁.inv (S₁.moduleCatLeftHomologyData.π z))) = _
      have h1 : e₁.inv (S₁.moduleCatLeftHomologyData.π z) =
          S₁.homologyπ (S₁.moduleCatCyclesIso.inv z) :=
        (ShortComplex.moduleCatCyclesIso_inv_π_apply S₁ z).symm
      rw [h1, moduleCat_homologyMap_homologyπ fm, ShortComplex.π_moduleCatCyclesIso_hom_apply]
      congr 1
      apply Subtype.ext
      exact moduleCatCyclesIso_cyclesMap_val fm z
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a hab
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [hg_apply, Submodule.Quotient.mk_eq_zero] at hab
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨y, hy⟩ := hab
      let zv : M.grading i := z.1
      let yv : N.grading ((ComplexShape.up ℤ).prev i) := y
      have hdz : M.d zv.1 = 0 := by
        have hz := congrArg (cochainElemVal M ((ComplexShape.up ℤ).next i)) z.2
        exact (toCochainComplex_d_val M hnext_rel z.1).symm.trans hz
      have hdy : N.d yv.1 = f.toFun zv.1 := by
        have h1 := congrArg (fun w : LinearMap.ker S₂.g.hom ↦ cochainElemVal N i w.1) hy
        exact (toCochainComplex_d_val N hprev_rel y).symm.trans h1
      have hy' : yv.1 ∈ N.grading (i - 1) := hprev ▸ yv.2
      obtain ⟨v, hv, hdv⟩ := hinj zv.1 zv.2 hdz yv.1 hy' hdy
      have hv' : v ∈ M.grading ((ComplexShape.up ℤ).prev i) := hprev ▸ hv
      refine ⟨(⟨v, hv'⟩ : M.grading ((ComplexShape.up ℤ).prev i)), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact (toCochainComplex_d_val M hprev_rel _).trans hdv
    · intro b
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      let zv : N.grading i := z.1
      have hdz : N.d zv.1 = 0 := by
        have hz := congrArg (cochainElemVal N ((ComplexShape.up ℤ).next i)) z.2
        exact (toCochainComplex_d_val N hnext_rel z.1).symm.trans hz
      obtain ⟨x, hx, hdx, w, hw, hdw⟩ := hsurj zv.1 zv.2 hdz
      let z₁elem : M.grading i := ⟨x, hx⟩
      let z₁ : LinearMap.ker S₁.g.hom :=
        ⟨z₁elem, by
          change M.toCochainComplex.d i ((ComplexShape.up ℤ).next i) z₁elem = 0
          apply Subtype.ext
          refine (toCochainComplex_d_val M hnext_rel z₁elem).trans ?_
          exact hdx⟩
      refine ⟨Submodule.Quotient.mk z₁, ?_⟩
      rw [hg_apply, Submodule.Quotient.eq]
      have hw' : w ∈ N.grading ((ComplexShape.up ℤ).prev i) := hprev ▸ hw
      refine ⟨(⟨w, hw'⟩ : N.grading ((ComplexShape.up ℤ).prev i)), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact (toCochainComplex_d_val N hprev_rel _).trans hdw
  exact (ConcreteCategory.isIso_iff_bijective (ShortComplex.homologyMap fm)).mpr hbij

theorem quasiIso_of_elementwise {B : DifferentialGradedAlgebra.{u, u} k}
    {M N : DifferentialGradedModule.{u, u, u} B} (f : M ⟶ N)
    (hsurj : ∀ n y, y ∈ N.grading n → N.d y = 0 →
      ∃ x ∈ M.grading n, M.d x = 0 ∧ ∃ w ∈ N.grading (n - 1), N.d w = f.toFun x - y)
    (hinj : ∀ n x, x ∈ M.grading n → M.d x = 0 → ∀ w ∈ N.grading (n - 1), N.d w = f.toFun x →
      ∃ v ∈ M.grading (n - 1), M.d v = x) :
    QuasiIso ((forgetToCochainComplex B).map f) := by
  rw [quasiIso_iff]
  exact fun i ↦ quasiIsoAt_of_elementwise f i (hsurj i) (hinj i)

end GorensteinSymmetry.Part23
