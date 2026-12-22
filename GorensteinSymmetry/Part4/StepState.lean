module

public import GorensteinSymmetry.Part4.K0Facts
public import GorensteinSymmetry.Part4.StepStrict

/-! # The new state of a correction step

For a state `Z` and `ρ : Z → R^* ⊠ K` with `R` finite-dimensional and `K` K-projective and
compact, the kernel `Z'` of `Z ⊕ C → R^* ⊠ K` is again a state (`cylState`): restricted to `B`,
`Z' → Z ⊕ C → R^* ⊠ K` is an admissible short exact sequence whose middle term is homotopy
equivalent to `Z` and whose last term is `R^* ⊗_k K`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

/-! ### Restricting admissible sequences -/

section Res

variable {C C' : DifferentialGradedAlgebra.{u, u} k} (φ : C.Hom C')

/-- A graded map, restricted along `φ`. -/
def gradedHomRes {M N : DifferentialGradedModule.{u, u, u} C'} (g : GradedHom M N) :
    GradedHom (restrictScalars φ M) (restrictScalars φ N) where
  toFun := g.toFun
  map_smul x a := g.map_smul x (φ.toAlgebraHom a)
  map_grading := g.map_grading

/-- Restriction keeps admissible short exact sequences. -/
lemma _root_.DifferentialGradedModule.IsAdmissibleShortExact.res {K L M : DifferentialGradedModule.{u, u, u} C'} {f : K ⟶ L}
    {g : L ⟶ M} (h : IsAdmissibleShortExact f g) :
    IsAdmissibleShortExact ((restrictScalarsFunctor φ).map f)
      ((restrictScalarsFunctor φ).map g) where
  injective := h.injective
  surjective := h.surjective
  exact := h.exact
  admissibleMono := by
    obtain ⟨π, hπ⟩ := h.admissibleMono
    exact ⟨gradedHomRes φ π, hπ⟩
  admissibleEpi := by
    obtain ⟨σ, hσ⟩ := h.admissibleEpi
    exact ⟨gradedHomRes φ σ, hσ⟩

end Res

/-! ### The new state -/

variable {D : RelationBlockData k}

/-- Restriction from `Bᵉ` to `B` on the right. -/
abbrev φB (D : RelationBlockData k) :=
  DifferentialGradedAlgebra.tensorIncludeRightHom (oppAlgebra (dga D.L.toDGA)) (dga D.L.toDGA)

instance finiteDimensional_kDualOpp {A : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} A) [FiniteDimensional k M.M] :
    FiniteDimensional k (kDualOpp M).M :=
  FiniteDimensional.of_injective
    ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (kDualOpp M).M →ₗ[k] Module.Dual k M.M) Subtype.val_injective

variable (s : State D) {R K : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)}

lemma isIso_res_cylI :
    IsIso ((toHomotopyCategory _).map ((restrictScalarsFunctor (φB D)).map
      (cylI (T := s.Z) (Y := YK R K)))) :=
  (Triangle.isZero₃_iff_isIso₁ _ (associatedTriangle_mem_distTriang _ _ _
    ((cyl_isAdmissibleShortExact₂ (T := s.Z) (Y := YK R K)).res (φB D)))).1
    (isZero_restrictScalars (φB D) isZero_cylC)

variable [FiniteDimensional k R.M]
  (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K))
  (hKc : IsCompactObject.{u} ((toDerivedCategory' (dga D.L.toDGA)).obj K))
  (ρ : s.Z ⟶ YK R K)

/-- **The new state** `ker(Z ⊕ C → R^* ⊠ K)`. -/
def cylState : State D where
  Z := cylK ρ
  kproj := by
    have := isIso_res_cylI (R := R) (K := K) s
    have h2 := ObjectProperty.prop_of_iso _
      (asIso ((toHomotopyCategory _).map ((restrictScalarsFunctor (φB D)).map
        (cylI (T := s.Z) (Y := YK R K))))) s.kproj
    have h3 := kProj_resExt (X := oppAlgebra (dga D.L.toDGA)) (V := kDualOpp R) hK
    exact (acyclic' _).leftOrthogonal.ext_of_isTriangulatedClosed₁ _
      (associatedTriangle_mem_distTriang _ _ _ ((cyl_isAdmissibleShortExact ρ).res (φB D))) h2 h3
  compact := by
    have := isIso_res_cylI (R := R) (K := K) s
    have h2 : IsCompactObject.{u} ((toDerivedCategory' (dga D.L.toDGA)).obj
        (restrictScalars (φB D) (cyl s.Z (YK R K)))) :=
      isCompactObject_of_iso ((quasiIsomorphisms' _).Q.mapIso
        (asIso ((toHomotopyCategory _).map ((restrictScalarsFunctor (φB D)).map
          (cylI (T := s.Z) (Y := YK R K)))))).symm s.compact
    have h3 := isCompactObject_resExt (X := oppAlgebra (dga D.L.toDGA)) (V := kDualOpp R) hKc
    have hT := (quasiIsomorphisms' _).Q.map_distinguished _ (associatedTriangle_mem_distTriang _ _ _
      ((cyl_isAdmissibleShortExact ρ).res (φB D)))
    have := isTriangulated_isCompactObject.{u} (D := derivedCategory' (dga D.L.toDGA))
    obtain ⟨X, hX, ⟨e⟩⟩ := ObjectProperty.ext_of_isTriangulatedClosed₁'
      (IsCompactObject.{u, _, _} (C := derivedCategory' (dga D.L.toDGA))) _ hT h2 h3
    exact isCompactObject_of_iso e hX

end GorensteinSymmetry.Part4
