module

public import GorensteinSymmetry.Part4.PsiCoev
public import GorensteinSymmetry.Part4.PsiQI
public import GorensteinSymmetry.Part4.States

/-! # The correction step from strict data

Let `Z` be a state, `e_v` a vertex idempotent of `Lᵒᵖ`, `R` a right dg `B`-module with a
homogeneous dual basis, `K` a K-projective right dg `B`-module with `b : K → Φ(e_v L)` whose
image under `gπ` is invertible, and `ũ : e_v Lᵒᵖ ⊠ R → Hom_B(Z, V)`. If `w : R ⊗_B Z → K`
satisfies `w ≫ β = γ(ũ)` (`β = b ≫ Φ(ι) ≫ σ₀`), then with `ρ = coev ≫ (R^* ⊠ w) : Z → R^* ⊠ K`
the map `Q(ũ)` is the first map of a distinguished triangle
`Q(e_v Lᵒᵖ ⊠ R) → E(Z) → E(cylK ρ) → ` (`exists_distTriang_of_strict`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

open Part23 Window DirectedStructure

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

universe u

variable {k : Type u} [Field k] {D : RelationBlockData k}

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable (D) in
/-- The vertex idempotent `e_v` of `Lᵒᵖ`. -/
abbrev epsV (v : D.L.V) : DGIdem (oppAlgebra D.L.toDGA) := (VD D).oppCorner.idem v

variable {v : D.L.V} {R K : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)} (E : KBasis R)

/-- `ψ = Ψ_β ∘ (ι ⊠ R) : e_v Lᵒᵖ ⊠ R → Hom_B(R^* ⊠ K, V)`. -/
abbrev psiB (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) :
    SRe R (epsV D v) ⟶ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).obj (HY (Vb D) R K) :=
  extMap (iota (epsV D v)) (𝟙 R) ≫ psi (betaV b) E

lemma psiB_tmul (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) (p q : ℤ)
    (x : (idemObj (epsV D v)).M) (r : R.M) (hx : x ∈ (idemObj (epsV D v)).grading p)
    (hr : r ∈ R.grading q) :
    (psiB E b).toFun (x ⊗ₜ[k] r) = cFun (Vb D) E ((lam b).toFun x ⊗ₜ[k] r) := by
  change psiFun (betaV b) E ((iota (epsV D v)).toFun x ⊗ₜ[k] r) = _
  have hι : (iota (epsV D v)).toFun x ∈ (oppAlgebra D.L.toDGA).grading p :=
    (iota (epsV D v)).map_grading p x hx
  have hh : (lam b).toFun x ∈ (HKd (Vb D) K).rightModule.grading p :=
    (lam b).map_grading p x hx
  have h1 := psiFun_mem (betaV b) E hι hr
  have h2 := cFun_mem (Vb D) E hh hr
  refine hext_TY h1 (by rw [add_comm] at h2; exact h2) fun s t ξ κ _ _ ↦ ?_
  rw [hval_psiFun (betaV b) E hι hr, hval_congr _ h2 rfl (add_comm q p),
    hval_cFun (Vb D) E hh hr]
  congr 2
  exact (lam_equiv b hx κ).symm

variable (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra (dga D.L.toDGA) (dga D.L.toDGA)))

/-- `ρ = coev ≫ (R^* ⊠ w) : Z → R^* ⊠ K`. -/
abbrev rhoW (w : WZ R Z ⟶ K) : Z ⟶ YK R K := coev E Z ≫ extMap (𝟙 (kDualOpp R)) w

variable {Z}

lemma psiB_comp (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v))
    (u : SRe R (epsV D v) ⟶ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).obj (HZ (Vb D) Z))
    (w : WZ R Z ⟶ K) (hw : w ≫ betaV b = gammaOf u) :
    psiB E b ≫ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).map
      (homHMap (Vb D) (ofTensorHom _ _ (rhoW E Z w))) = u := by
  rw [ofTensorHom_comp, homHMap_comp, Functor.map_comp, psiB, Category.assoc,
    ← Category.assoc (psi (betaV b) E), psi_naturality, hw]
  exact psi_coev E u

/-- **The step triangle from strict data.** -/
theorem exists_distTriang_of_strict
    {A : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))}
    (φ : A ≅ (toDerivedCategory' _).obj (SRe R (epsV D v)))
    (u : SRe R (epsV D v) ⟶ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).obj (HZ (Vb D) Z))
    (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v))
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K))
    (hb : IsIso ((gpi D).map ((toDerivedCategory' _).map b)))
    (w : WZ R Z ⟶ K) (hw : w ≫ betaV b = gammaOf u) :
    ∃ w₀, Triangle.mk (φ.hom ≫ (toDerivedCategory' _).map u)
      (inv (hEm (Vb D) (cylI (T := Z) (Y := YK R K))) ≫
        hEm (Vb D) (cylP (rhoW E Z w)).kernelι) w₀ ∈ distTriang _ := by
  obtain ⟨w₀, hw₀⟩ := exists_distTriang_step (Vb D) (rhoW E Z w)
  have hlam : QuasiIso ((forgetToCochainComplex _).map (lam b)) :=
    quasiIso_of_isQuasiIsomorphism _ (isQuasiIsomorphism_lam b hK hb)
  have hψ : IsIso ((toDerivedCategory' _).map (psiB E b)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2
      (quasiIso_of_factor (Vb D) E (lam b) hlam (psiB E b) (psiB_tmul E b))
  let e := φ ≪≫ asIso ((toDerivedCategory' _).map (psiB E b))
  have hu : φ.hom ≫ (toDerivedCategory' _).map u = e.hom ≫ hEm (Vb D) (rhoW E Z w) := by
    rw [← psiB_comp E b u w hw]
    simp only [e, Iso.trans_hom, asIso_hom, Category.assoc, hEm, Functor.map_comp]
  refine ⟨w₀ ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map e.inv, isomorphic_distinguished _ hw₀ _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans hu
  · simp
  · simp [← Functor.map_comp]

end GorensteinSymmetry.Part4
