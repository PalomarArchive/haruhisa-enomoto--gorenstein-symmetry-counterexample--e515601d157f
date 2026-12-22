module

public import GorensteinSymmetry.Part4.QFactor
public import GorensteinSymmetry.Part4.StepStrict
public import GorensteinSymmetry.Part4.BaseState
public import GorensteinSymmetry.Part4.TensorKProj

/-! # The factors of `Q`, strictly

A factor `A` of `Q` (a shift of an indecomposable summand of `Lᵒᵖ ⊠ P`) is isomorphic to
`Q(e_v Lᵒᵖ ⊠ R̃)` for a vertex `v` and a cell module `R̃` over the window with `π R̃ = 0`
(`exists_cell_of_qFactor`). Since `e_v Lᵒᵖ ⊠ R̃` is K-projective, every map out of `A` comes from
a strict map (`exists_strict_of_qFactor`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window DirectedStructure

universe u

variable {k : Type u} [Field k]

/-! ### K-projectivity of `e Lᵒᵖ ⊠ R` -/

section KProj

variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- A retract of a K-projective module is K-projective. -/
lemma kProj_of_retract {M N : DifferentialGradedModule.{u, u, u} C} (i : M ⟶ N) (r : N ⟶ M)
    (hir : i ≫ r = 𝟙 M) (hN : (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj N)) :
    (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj M) := by
  intro Y f hY
  have h0 := hN ((toHomotopyCategory C).map r ≫ f) hY
  have hret : (toHomotopyCategory C).map i ≫ (toHomotopyCategory C).map r = 𝟙 _ := by
    rw [← Functor.map_comp, hir, CategoryTheory.Functor.map_id]
  rw [← Category.id_comp f, ← hret, Category.assoc, h0, comp_zero]

variable {X Y : DifferentialGradedAlgebra.{u, u} k}

/-- `X ⊠ M` is K-projective when `M` is. -/
lemma kProj_extTensor_regular {M : DifferentialGradedModule.{u, u, u} Y}
    (hM : (acyclic' Y).leftOrthogonal ((toHomotopyCategory Y).obj M)) :
    (acyclic' _).leftOrthogonal
      ((toHomotopyCategory (DifferentialGradedAlgebra.tensorProduct X Y)).obj
        (ExtTensor.extTensor (regularModule X) M)) :=
  ObjectProperty.prop_of_iso _ ((toHomotopyCategory _).mapIso (ExtCompare.iso (X := X) M))
    (kProj_tensor (regular (DifferentialGradedAlgebra.tensorInclRight X Y))
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule _) hM)

/-- `e X ⊠ M` is K-projective when `M` is. -/
lemma kProj_extTensor_idem (ε : DGIdem X) {M : DifferentialGradedModule.{u, u, u} Y}
    (hM : (acyclic' Y).leftOrthogonal ((toHomotopyCategory Y).obj M)) :
    (acyclic' _).leftOrthogonal
      ((toHomotopyCategory (DifferentialGradedAlgebra.tensorProduct X Y)).obj
        (ExtTensor.extTensor (idemObj ε) M)) :=
  kProj_of_retract (extMap (𝟙 _ - idemLmul ε).kernelι (𝟙 M))
    (extMap (fixRetr (idemLmul_idem ε)) (𝟙 M))
    (by rw [CornerData.extMap_comp, fix_retract, Category.comp_id, extMap_id])
    (kProj_extTensor_regular hM)

end KProj

/-! ### The factors -/

variable {D : RelationBlockData k}

/-- **A factor of `Q` is `e_v Lᵒᵖ ⊠ R̃`** for a cell module `R̃` with `π R̃ = 0`. -/
theorem exists_cell_of_qFactor {A : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))}
    (hA : QFactor D A) :
    ∃ (v : D.L.V) (R : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)),
      IsCell (DSw D).toIdems R ∧
      IsZero ((derivedTensorFunctor (colsB D.L.toDGA)).obj ((toDerivedCategory' _).obj R)) ∧
      Nonempty (A ≅ (toDerivedCategory' _).obj (SRe R (epsV D v))) := by
  obtain ⟨P', n, hP, ⟨eA⟩⟩ := hA
  obtain ⟨v, R, iR, pR, α, β, hip, hαβ, hβα⟩ := exists_corner_of_indecSummand (VD D) hP
  have hRc : IsCompactObject.{u} R := isCompactObject_of_retract isCompactObject_kernP iR pR hip
  obtain ⟨M, hM, ⟨eM⟩⟩ := (DSw D).cellObj_of_isCompactObject (State.isConnective_window (D := D)) (R⟦n⟧)
    (isCompactObject_shift hRc n)
  let π := derivedTensorFunctor (colsB D.L.toDGA)
  have hπR : IsZero (π.obj R) := by
    rw [IsZero.iff_id_eq_zero, ← π.map_id, ← hip, π.map_comp,
      (isZero_π_kernP (L := D.L.toDGA)).eq_of_tgt (π.map iR) 0, zero_comp]
  have hπM : IsZero (π.obj ((toDerivedCategory' _).obj M)) :=
    (((CategoryTheory.shiftFunctor _ n).map_isZero hπR).of_iso ((π.commShiftIso n).app R)).of_iso
      (π.mapIso eM)
  let ext := extW D.L.toDGA
  let c := (ext.commShiftIso n).app R
  obtain ⟨γ, δ, hγδ, hδγ⟩ := eps_split (VD D).oppCorner v M
  refine ⟨v, M, hM, hπM, ⟨eA ≪≫ isoOfSplit (α⟦n⟧' ≫ c.inv ≫ ext.map eM.inv)
    (ext.map eM.hom ≫ c.hom ≫ β⟦n⟧') γ δ ?_ hγδ ?_⟩⟩
  · simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      hαβ]
  · have h1 : c.hom ≫ (β ≫ α)⟦n⟧' ≫ c.inv = epsW (VD D) v (R⟦n⟧) := by
      rw [hβα, epsW, NatTrans.shift_app]
      simp only [c, ext, extW, CornerData.ext, Iso.app_hom, Iso.app_inv, Category.assoc,
        Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
      exact Category.comp_id _
    have h2 := epsW_nat (VD D) v eM.inv
    calc _ = ext.map eM.hom ≫ (c.hom ≫ (β ≫ α)⟦n⟧' ≫ c.inv) ≫ ext.map eM.inv := by
            simp only [Functor.map_comp, Category.assoc]
      _ = _ := by
            rw [h1, ← h2, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.id_comp, hδγ]

/-- **Strict form of a map out of a factor of `Q`.** -/
theorem exists_strict_of_qFactor {A : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA))}
    (hA : QFactor D A) {N : DifferentialGradedModule.{u, u, u}
      (tensorAlgebra D.L.toDGA (dga D.L.toDGA))} (u : A ⟶ (toDerivedCategory' _).obj N) :
    ∃ (v : D.L.V) (R : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)),
      IsCell (DSw D).toIdems R ∧
      IsZero ((derivedTensorFunctor (colsB D.L.toDGA)).obj ((toDerivedCategory' _).obj R)) ∧
      ∃ (φ : A ≅ (toDerivedCategory' _).obj (SRe R (epsV D v))) (ũ : SRe R (epsV D v) ⟶ N),
        φ.hom ≫ (toDerivedCategory' _).map ũ = u := by
  obtain ⟨v, R, hR, hπ, ⟨φ⟩⟩ := exists_cell_of_qFactor hA
  have hK := kProj_extTensor_idem (X := oppAlgebra D.L.toDGA) (epsV D v) hR.kProj
  obtain ⟨g, hg⟩ := (bijective_q_map_of_leftOrthogonal hK ((toHomotopyCategory _).obj N)).2
    (φ.inv ≫ u)
  obtain ⟨ũ, rfl⟩ := (toHomotopyCategory _).map_surjective g
  refine ⟨v, R, hR, hπ, φ, ũ, ?_⟩
  change φ.hom ≫ (quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map ũ) = u
  rw [hg, Iso.hom_inv_id_assoc]

end GorensteinSymmetry.Part4
