module

public import GorensteinSymmetry.Part4.TargetFix
public import GorensteinSymmetry.Part4.StrictCorrection
public import GorensteinSymmetry.Part4.StateCompact
public import GorensteinSymmetry.Part5.TriangularSerre

/-! # Strict data for the correction step

For a state `T`, a cell module `R` over the window and `ũ : e_v Lᵒᵖ ⊠ R → Hom_B(T, V)`, there are
a K-projective compact `K`, `b : K → Φ(e_v L)` with `g π (b)` invertible, and `w : R ⊗_B T → K`
with `w ≫ β_b = γ(ũ)` strictly (`exists_strict_target`). This uses the co-roof into
`j f (e_v L) ≅ Φ(e_v L)`, cell models, and a strict correction. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window DirectedStructure

universe u

variable {k : Type u} [Field k] {D : RelationBlockData k}

/-- `R ⊗_B T` is K-projective and compact. -/
lemma wz_props (s : State D) {R : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)}
    (hR : IsCell (DSw D).toIdems R) :
    (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj (WZ R s.Z)) ∧
      IsCompactObject.{u} ((toDerivedCategory' (dga D.L.toDGA)).obj (WZ R s.Z)) := by
  refine ⟨kProj_tensor s.T s.kproj hR.kProj, ?_⟩
  exact isCompactObject_of_iso (derivedTensorIsoOfLeftOrthogonal s.T R hR.kProj (Iso.refl _)).symm
    (Part5.Triangular.isCompactObject_derivedTensorFunctor _ _ s.T s.compact
      hR.isCompactObject)

/-- **The strict data of the step.** -/
theorem exists_strict_target (s : State D) {v : D.L.V}
    {R : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)} (hR : IsCell (DSw D).toIdems R)
    (ũ : SRe R (epsV D v) ⟶ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).obj (HZ (Vb D) s.Z)) :
    ∃ (K : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA))
      (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) (w : WZ R s.Z ⟶ K),
      (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K) ∧
      IsCompactObject.{u} ((toDerivedCategory' _).obj K) ∧
      IsIso ((gpi D).map ((toDerivedCategory' _).map b)) ∧ w ≫ betaV b = gammaOf ũ := by
  obtain ⟨hWk, hWc⟩ := wz_props s hR
  let Q := toDerivedCategory' (dga D.L.toDGA)
  let adj := adjGpi D
  let eJ := nu D ((DGMatrixSubst.vtx D.L).proj v)
  obtain ⟨R₀, hR₀, ⟨e₀⟩⟩ := inEssImCompact_vtxL D v
  have : (jf D).Full := (ffJf D).full
  have : (jf D).Faithful := (ffJf D).faithful
  let g₀ := adj.homEquiv _ _ e₀.hom
  have hg₀ : IsIso ((gpi D).map g₀) := by
    have h := adj.homEquiv_counit _ _ g₀
    rw [Equiv.symm_apply_apply] at h
    have : IsIso ((gpi D).map g₀ ≫ adj.counit.app _) := by
      rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_right _ (adj.counit.app _)
  let b₀ := g₀ ≫ eJ.hom
  have hb₀ : IsIso ((gpi D).map b₀) := by
    rw [Functor.map_comp]; infer_instance
  obtain ⟨K₁, a, b₁, w₁, hK₁, ha, hab, hwb⟩ := exists_coroof adj (ffJf D) (testFamily D)
    (isCompactObject_testFamily D) (isZero_testFamily D)
    (fun Z hZ ↦ exists_testFamily_iso D Z hZ) eJ hR₀ hWc b₀ (Q.map (u0 ũ))
  have hb₁ : IsIso ((gpi D).map b₁) := by
    rw [← hab, Functor.map_comp] at hb₀
    exact IsIso.of_isIso_comp_left ((gpi D).map a) _
  obtain ⟨Kt, hKt, ⟨eK⟩⟩ := (DSw D).cellObj_of_isCompactObject (State.isConnective_window (D := D))
    K₁ hK₁
  obtain ⟨bt, hbt⟩ := hKt.exists_map_eq (eK.hom ≫ b₁)
  have hQ := bijective_q_map_of_leftOrthogonal hWk ((toHomotopyCategory _).obj Kt)
  obtain ⟨g, hg⟩ := hQ.2 (w₁ ≫ eK.inv)
  obtain ⟨wt, rfl⟩ := (toHomotopyCategory _).map_surjective g
  have hQ' := bijective_q_map_of_leftOrthogonal hWk
    ((toHomotopyCategory _).obj (Phi D ((DGMatrixSubst.vtx D.L).proj v)))
  have hh : (toHomotopyCategory _).map (u0 ũ) = (toHomotopyCategory _).map (wt ≫ bt) := by
    apply hQ'.1
    change Q.map (u0 ũ) = Q.map (wt ≫ bt)
    rw [Q.map_comp, hbt]
    change _ = (quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map wt) ≫ _
    rw [hg, Category.assoc, Iso.inv_hom_id_assoc, hwb]
  obtain ⟨K', i, w', b', hi, hib, hwb'⟩ := exists_strict_correction wt bt (u0 ũ)
    ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 hh)
  have hQi : IsIso (Q.map i) := by
    change IsIso ((quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map i))
    infer_instance
  refine ⟨K', b', w', ?_, ?_, ?_, ?_⟩
  · exact ObjectProperty.prop_of_iso _ (asIso ((toHomotopyCategory _).map i)) hKt.kProj
  · exact isCompactObject_of_iso (asIso (Q.map i)).symm (isCompactObject_of_iso eK hK₁)
  · have h1 : Q.map bt = Q.map i ≫ Q.map b' := by rw [← Q.map_comp, hib]
    have h2 : IsIso ((gpi D).map (Q.map bt)) := by
      rw [hbt, Functor.map_comp]; infer_instance
    rw [h1, Functor.map_comp] at h2
    exact IsIso.of_isIso_comp_left ((gpi D).map (Q.map i)) _
  · rw [betaV, ← Category.assoc, hwb']
    exact u0_comp ũ

end GorensteinSymmetry.Part4
