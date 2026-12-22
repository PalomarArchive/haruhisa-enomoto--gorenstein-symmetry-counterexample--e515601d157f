module

public import GorensteinSymmetry.Part4.States
public import GorensteinSymmetry.Part4.DirectedProper

/-! # Compactness of `G_T(B)` and `F_T(B)`

Over a connective finite directed algebra an object is compact as soon as its cohomology
`Hom(B, X[q])` is finite-dimensional and bounded. For a compact `T`, adjunction turns the
cohomology of `RHom(T, B)` into `Hom(T, B[q])`, and that of `F(B)`, with `F` right adjoint to
`G = - ⊗^L X`, into `Hom(G B, B[q])`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DifferentialGradedModule
  DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open DirectedStructure Part23

universe u

variable {k : Type u} [Field k]

/-- **Bounded finite cohomology gives compactness** over a connective finite directed algebra. -/
theorem DirectedStructure.isCompactObject_of_hom_regular {C : DifferentialGradedAlgebra.{u, u} k}
    (DS : DirectedStructure C) (hC : IsConnective C) (X : derivedCategory' C)
    (hfin : ∀ q : ℤ, FiniteDimensional k
      ((toDerivedCategory' C).obj (regularModule C) ⟶ X⟦q⟧))
    (N : ℕ) (hN : ∀ q : ℤ, (N : ℤ) < |q| →
      Subsingleton ((toDerivedCategory' C).obj (regularModule C) ⟶ X⟦q⟧)) :
    IsCompactObject.{u} X := by
  have hfin' : ∀ q, FiniteDimensional k ((dH C q).obj X) := fun q ↦ by
    have : FiniteDimensional k ((quasiIsomorphisms' C).Q.obj ((toHomotopyCategory C).obj
      (regularModule C)) ⟶ X⟦q⟧) := hfin q
    exact LinearEquiv.finiteDimensional (cohomologyLinearEquivHomRegular C q X).symm
  have hcell : cellObj DS.toIdems X := by
    refine prop_of_bounded hC (fun H _ _ ↦ DS.cellObj_of_finiteDimensional H) (-N) (2 * N) X
      hfin' (fun q hq ↦ ?_)
    have hs := hN q (by rcases hq with hq | hq <;> rw [lt_abs] <;> omega)
    have : Subsingleton ((dH C q).obj X) :=
      (cohomologyLinearEquivHomRegular C q X).subsingleton_congr.2 hs
    exact ModuleCat.isZero_of_subsingleton _
  obtain ⟨M, hM, ⟨e⟩⟩ := hcell
  exact isCompactObject_of_iso e.symm hM.isCompactObject

/-- The `k`-linear hom equivalence of an adjunction with a linear left adjoint. -/
def adjLinearEquiv {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive] [F.Linear k]
    (X : C) (Y : D) : (X ⟶ G.obj Y) ≃ₗ[k] (F.obj X ⟶ Y) where
  toFun g := (adj.homEquiv X Y).symm g
  invFun f := adj.homEquiv X Y f
  left_inv g := by simp
  right_inv f := by simp
  map_add' g g' := by simp [Adjunction.homEquiv_counit, Preadditive.add_comp]
  map_smul' c g := by simp [Adjunction.homEquiv_counit, Functor.map_smul, Linear.smul_comp]

variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- `(X ⟶ Y⟦q⟧) ≃ₗ (X⟦-q⟧ ⟶ Y)` in `D(C)`. -/
def shiftHomLinearEquiv (X Y : derivedCategory' C) (q : ℤ) :
    (X ⟶ Y⟦q⟧) ≃ₗ[k] (X⟦-q⟧ ⟶ Y) :=
  haveI : (shiftEquiv' (derivedCategory' C) (-q) q (by omega)).functor.Additive :=
    inferInstanceAs (shiftFunctor (derivedCategory' C) (-q)).Additive
  haveI : (shiftEquiv' (derivedCategory' C) (-q) q (by omega)).functor.Linear k :=
    inferInstanceAs ((shiftFunctor (derivedCategory' C) (-q)).Linear k)
  adjLinearEquiv (shiftEquiv' (derivedCategory' C) (-q) q (by omega)).toAdjunction X Y

/-- **The value at `B` of a right adjoint is compact** when the left adjoint is linear,
commutes with shifts and sends `B` to a compact object. -/
theorem DirectedStructure.isCompactObject_rightAdjoint (DS : DirectedStructure C)
    (hC : IsConnective C) {Φ G : derivedCategory' C ⥤ derivedCategory' C} (adj : Φ ⊣ G)
    [Φ.Additive] [Φ.Linear k] [Φ.CommShift ℤ]
    (hΦ : IsCompactObject.{u} (Φ.obj ((toDerivedCategory' C).obj (regularModule C)))) :
    IsCompactObject.{u} (G.obj ((toDerivedCategory' C).obj (regularModule C))) := by
  have := DS.findim
  have hprop := compactHomProper_of_finiteDimensional C
  set R := (toDerivedCategory' C).obj (regularModule C)
  have hR : IsCompactObject.{u} R := inferInstance
  let e : ∀ q : ℤ, (R ⟶ (G.obj R)⟦q⟧) ≃ₗ[k] (Φ.obj R ⟶ R⟦q⟧) := fun q ↦
    shiftHomLinearEquiv R (G.obj R) q ≪≫ₗ adjLinearEquiv adj _ _ ≪≫ₗ
      Linear.homCongr k ((Φ.commShiftIso (-q)).app R) (Iso.refl _) ≪≫ₗ
      (shiftHomLinearEquiv (Φ.obj R) R q).symm
  obtain ⟨N, hN⟩ := hprop.2 _ _ hΦ hR
  exact DS.isCompactObject_of_hom_regular hC _
    (fun q ↦ haveI := hprop.1 _ _ hΦ (isCompactObject_shift hR q)
      LinearEquiv.finiteDimensional (e q).symm)
    N (fun q hq ↦ (e q).toEquiv.subsingleton_congr.2 (hN q hq))

namespace State

open Window

variable {D : RelationBlockData k} (s : State D)

lemma isConnective_window : IsConnective (dga D.L.toDGA) :=
  isConnective_dga (isConnective_freeQuiver D.L)

/-- `G_T(B) ≅ RHom(T, B)`. -/
def gRegularIso : (derivedTensorFunctor s.X).obj
      ((toDerivedCategory' (dga D.L.toDGA)).obj (regularModule _)) ≅
    (derivedHomData _ _ s.T.rightModule s.T.leftAction).functor.obj
      ((toDerivedCategory' (dga D.L.toDGA)).obj (regularModule _)) :=
  ((homGIso s.T s.kproj s.compact).app (regularModule _)).symm ≪≫
    (homRHomIso s.T s.kproj).app (regularModule _)

/-- **`G_T(B)` is compact.** -/
theorem hG : IsCompactObject.{u} ((derivedTensorFunctor s.X).obj
    ((toDerivedCategory' (dga D.L.toDGA)).obj (regularModule _))) :=
  isCompactObject_of_iso (gRegularIso s)
    ((FreeGradedQuiverPathData.vertexData D.L).windowDirected.isCompactObject_rightAdjoint
      isConnective_window (derivedTensorFunctor_adj_derivedHomFunctor s.T)
      (isCompactObject_of_iso (by exact derivedTensorRegularIso s.T) s.compact))

/-- **`F_T(B)` is compact.** -/
theorem hF : IsCompactObject.{u}
    ((derivedHomData (dga D.L.toDGA) (dga D.L.toDGA) s.X.rightModule s.X.leftAction).functor.obj
      ((toDerivedCategory' (dga D.L.toDGA)).obj (regularModule _))) :=
  (FreeGradedQuiverPathData.vertexData D.L).windowDirected.isCompactObject_rightAdjoint
    isConnective_window (derivedTensorFunctor_adj_derivedHomFunctor s.X) s.hG

end State

end GorensteinSymmetry.Part4
