module

public import GorensteinSymmetry.Part4.WindowSecondAssembly
public import GorensteinSymmetry.Part4.WindowPath
public import GorensteinSymmetry.Part4.DirectedProper
public import GorensteinSymmetry.Part23.RelationVertexCorners
public import GorensteinSymmetry.Part23.CohomologyImage
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCohomology

/-! # The simple modules of the final algebra

For a vertex `v` the vertex character `χ_v : H⁰ → k` reads off the coefficient of `e_v` in the
corner `e_v x e_v`. Pulling `k` back along `χ_v ∘ π_L` gives the simple dg `L`-module `S_v`.

* `j(S_v)` is compact in `D(B)`: it is a finite-dimensional module over the finite directed
  window (`isCompactObject_jS`).
* `S_p` is not in the image of `f`: its cohomology is one-dimensional
  (`isEmpty_substF_iso_simple`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Part1 DirectedStructure Window

universe u

variable {k : Type u} [Field k]

/-! ### The vertex characters of `H⁰` -/

section VertexChar

lemma vertexCorner_corner (v : Vertex) (x : RelationH0 k) :
    relationVertex k v * (relationVertex k v * x * relationVertex k v) * relationVertex k v =
      relationVertex k v * x * relationVertex k v := by
  simp only [← mul_assoc, relationVertex_sq]
  rw [mul_assoc _ _ (relationVertex k v), relationVertex_sq]

/-- The coefficient of `e_v` in `e_v x e_v`. -/
def vertexCoeff (v : Vertex) (x : RelationH0 k) : k :=
  (relationVertexCorner_eq_smul k v _ (vertexCorner_corner v x)).choose

lemma vertexCoeff_spec (v : Vertex) (x : RelationH0 k) :
    relationVertex k v * x * relationVertex k v = vertexCoeff v x • relationVertex k v :=
  (relationVertexCorner_eq_smul k v _ (vertexCorner_corner v x)).choose_spec

lemma smul_relationVertex_injective (v : Vertex) :
    Function.Injective (fun c : k ↦ c • relationVertex k v) :=
  smul_left_injective k (relationVertex_ne_zero k v)

lemma vertexCoeff_eq (v : Vertex) (x : RelationH0 k) (c : k)
    (h : relationVertex k v * x * relationVertex k v = c • relationVertex k v) :
    vertexCoeff v x = c :=
  smul_relationVertex_injective v ((vertexCoeff_spec v x).symm.trans h)

lemma vertex_mul_mul_vertex_eq_zero {u v : Vertex} (huv : u ≠ v) (x y : RelationH0 k) :
    relationVertex k v * x * relationVertex k u * (relationVertex k u * y * relationVertex k v) =
      0 := by
  have hc (a b : Vertex) (z : RelationH0 k) :
      relationVertex k a * (relationVertex k a * z * relationVertex k b) * relationVertex k b =
        relationVertex k a * z * relationVertex k b := by
    simp only [← mul_assoc, relationVertex_sq]
    rw [mul_assoc _ _ (relationVertex k b), relationVertex_sq]
  rcases lt_or_gt_of_ne huv with h | h
  · rw [relationVertexCorner_eq_zero k h _ (hc v u x), zero_mul]
  · rw [relationVertexCorner_eq_zero k h _ (hc u v y), mul_zero]

lemma vertexCoeff_mul (v : Vertex) (x y : RelationH0 k) :
    vertexCoeff v (x * y) = vertexCoeff v x * vertexCoeff v y := by
  apply vertexCoeff_eq
  have hsplit : relationVertex k v * (x * y) * relationVertex k v =
      ∑ u, relationVertex k v * x * relationVertex k u *
        (relationVertex k u * y * relationVertex k v) := by
    have : x * y = ∑ u, x * relationVertex k u * (relationVertex k u * y) := by
      calc x * y = x * (∑ u, relationVertex k u) * y := by rw [relationVertex_sum, mul_one]
        _ = ∑ u, x * relationVertex k u * y := by rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := Finset.sum_congr rfl fun u _ ↦ by
          rw [mul_assoc x _ (relationVertex k u * y), ← mul_assoc (relationVertex k u),
            relationVertex_sq, mul_assoc]
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [mul_assoc]
  rw [hsplit, Finset.sum_eq_single v (fun u _ hu ↦ vertex_mul_mul_vertex_eq_zero hu x y)
    (fun h ↦ (h (Finset.mem_univ v)).elim), vertexCoeff_spec, vertexCoeff_spec,
    smul_mul_smul_comm, relationVertex_sq]

lemma vertexCoeff_one (v : Vertex) : vertexCoeff v (1 : RelationH0 k) = 1 :=
  vertexCoeff_eq v 1 1 (by rw [mul_one, relationVertex_sq, one_smul])

lemma vertexCoeff_add (v : Vertex) (x y : RelationH0 k) :
    vertexCoeff v (x + y) = vertexCoeff v x + vertexCoeff v y :=
  vertexCoeff_eq v _ _ (by rw [mul_add, add_mul, vertexCoeff_spec, vertexCoeff_spec, add_smul])

lemma vertexCoeff_smul (v : Vertex) (c : k) (x : RelationH0 k) :
    vertexCoeff v (c • x) = c * vertexCoeff v x :=
  vertexCoeff_eq v _ _ (by rw [mul_smul_comm, smul_mul_assoc, vertexCoeff_spec, smul_smul])

/-- **The vertex character `χ_v : H⁰ → k`.** -/
def vertexChar (v : Vertex) : RelationH0 k →ₐ[k] k where
  toFun := vertexCoeff v
  map_one' := vertexCoeff_one v
  map_mul' := vertexCoeff_mul v
  map_zero' := vertexCoeff_eq v 0 0 (by rw [mul_zero, zero_mul, zero_smul])
  map_add' := vertexCoeff_add v
  commutes' c := by
    change vertexCoeff v (algebraMap k (RelationH0 k) c) = algebraMap k k c
    rw [Algebra.algebraMap_eq_smul_one, vertexCoeff_smul, vertexCoeff_one, mul_one,
      Algebra.algebraMap_self_apply]

lemma vertexChar_vertex (v w : Vertex) :
    vertexChar v (relationVertex k w) = if w = v then 1 else 0 := by
  change vertexCoeff v _ = _
  split_ifs with h
  · subst h; exact vertexCoeff_eq w _ 1 (by rw [relationVertex_sq, relationVertex_sq, one_smul])
  · refine vertexCoeff_eq v _ 0 ?_
    rw [relationVertex_orthogonal k (Ne.symm h), zero_mul, zero_smul]

end VertexChar

/-! ### The simple module at a vertex -/

section Simple

variable (v : Vertex)

/-- `k` as a right `H⁰`-module through `χ_v`. -/
abbrev simpleAct : Module (RelationH0 k)ᵐᵒᵖ k :=
  Module.compHom k ((vertexChar v).toRingHom.fromOpposite fun _ _ ↦ Commute.all _ _)

lemma simpleAct_smul (a : RelationH0 k) (c : k) :
    (letI := simpleAct (k := k) v; MulOpposite.op a • c) = vertexChar v a * c := rfl

lemma simpleTower : letI := simpleAct (k := k) v; IsScalarTower k (RelationH0 k)ᵐᵒᵖ k :=
  letI := simpleAct (k := k) v
  ⟨fun c a x ↦ by
    change vertexChar v (c • a).unop * x = c • (vertexChar v a.unop * x)
    rw [MulOpposite.unop_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

lemma simpleComm : letI := simpleAct (k := k) v; SMulCommClass (RelationH0 k)ᵐᵒᵖ k k :=
  letI := simpleAct (k := k) v
  ⟨fun a c x ↦ by
    change vertexChar v a.unop * (c • x) = c • (vertexChar v a.unop * x)
    simp only [smul_eq_mul]; ring⟩

variable (D : RelationBlockData k)

/-- **The simple dg `L`-module at a vertex.** -/
def simpleL : DifferentialGradedModule.{u, u, u} D.L.toDGA :=
  @pullModule k _ D.L.toDGA (RelationH0 k) _ _ D.πL k _ _ (simpleAct v) (simpleTower v)

lemma simpleL_grading (q : ℤ) (hq : q ≠ 0) : (simpleL v D).grading q = ⊥ :=
  @pullModule_grading k _ D.L.toDGA (RelationH0 k) _ _ D.πL k _ _ (simpleAct v) (simpleTower v) q hq

/-- The simple object `S_v` of `D(L)`. -/
abbrev simpleObj : derivedCategory' D.L.toDGA := (toDerivedCategory' D.L.toDGA).obj (simpleL v D)

lemma finiteDimensional_simpleL : FiniteDimensional k (simpleL v D).M :=
  inferInstanceAs (FiniteDimensional k k)

/-- `H⁰(S_v) ≅ k`. -/
def cohomologySimpleIso :
    (cohomologyFunctor D.L.toDGA 0).obj (simpleObj v D) ≅ ModuleCat.of k k :=
  (cohomologyFunctorIso D.L.toDGA 0).app (simpleL v D) ≪≫
    ((heartEquiv (simpleL_grading v D)).symm.trans (LinearEquiv.refl k k)).toModuleIso

instance : Nontrivial Vertex := ⟨⟨.p, .o, by decide⟩⟩

/-- **`S_p` is not in the image of the substitution functor.** -/
theorem isEmpty_substF_iso_simple (W : derivedCategory' D.L.toDGA) :
    IsEmpty ((substF D).obj W ≅ simpleObj v D) :=
  D.S_L.isEmpty_iso_of_oneDimensionalCohomology (fun v i ↦ multMatrix_pos m₀_pos v i) W _ 0
    (cohomologySimpleIso v D)

end Simple

/-! ### Finite-dimensional modules over the window are compact -/

theorem DirectedStructure.isCompactObject_of_finiteDimensional {C : DifferentialGradedAlgebra.{u, u} k}
    (DS : DirectedStructure C) (X : DifferentialGradedModule.{u, u, u} C)
    [FiniteDimensional k X.M] : IsCompactObject.{u} ((toDerivedCategory' C).obj X) :=
  Part5.isCompactObject_of_mem_thickObj k (isCompactObject_q_regularModule C)
    (DS.prop_of_finiteDimensional _ (fun _ ↦ True)
      (fun v _ ↦ DS.prop_simple_of_regular _ (ObjectProperty.le_triangEnvelope _ _ ⟨⟨⟩⟩) v) X
      (fun _ _ ↦ trivial))

variable (D : RelationBlockData k)

/-- **`j(S_v)` is compact.** -/
theorem isCompactObject_jS (v : Vertex) :
    IsCompactObject.{u} ((jFun D.L.toDGA).obj (simpleObj v D)) := by
  have : FiniteDimensional k (simpleL v D).M := finiteDimensional_simpleL v D
  have : FiniteDimensional k (rowsMod (simpleL v D)).M :=
    inferInstanceAs (FiniteDimensional k (Fin 3 → (simpleL v D).M))
  exact isCompactObject_of_iso (jObjIso (simpleL v D))
    ((FreeGradedQuiverPathData.vertexData D.L).windowDirected.isCompactObject_of_finiteDimensional _)

/-! ### Compact objects have cohomology bounded above -/

section BoundedAbove

variable {T : DifferentialGradedAlgebra.{u, u} k}

/-- `H^q(X⟦a⟧) ≅ H^{a+q}(X)`. -/
def dHShiftIso (X : derivedCategory' T) (a q : ℤ) : (dH T q).obj (X⟦a⟧) ≅ (dH T (a + q)).obj X :=
  (degreeZeroCohomologyOnLocalization' T).mapIso
    ((shiftFunctorAdd' (derivedCategory' T) a q (a + q) rfl).app X).symm

variable (T) in
/-- Objects whose cohomology vanishes in all large degrees. -/
def bddAboveObj : ObjectProperty (derivedCategory' T) := fun X ↦
  ∃ n : ℤ, ∀ q, n < q → IsZero ((dH T q).obj X)

instance : (bddAboveObj T).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨n, h⟩ ↦ ⟨n, fun q hq ↦ IsZero.of_iso (h q hq) ((dH T q).mapIso e.symm)⟩

instance : (bddAboveObj T).IsStableUnderRetracts where
  of_retract h := fun ⟨n, hY⟩ ↦ ⟨n, fun q hq ↦ by
    rw [IsZero.iff_id_eq_zero, ← (dH T q).map_id, ← h.retract, Functor.map_comp,
      (hY q hq).eq_of_tgt ((dH T q).map h.i) 0, zero_comp]⟩

instance : (bddAboveObj T).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, ⟨0, fun q _ ↦ Functor.map_isZero _ (isZero_zero _)⟩⟩
  isStableUnderShiftBy a := ⟨fun X ⟨n, h⟩ ↦ ⟨n - a, fun q hq ↦
    IsZero.of_iso (h (a + q) (by omega)) (dHShiftIso X a q)⟩⟩
  ext₂' Tr hT h₁ h₃ := by
    obtain ⟨n₁, h₁⟩ := h₁
    obtain ⟨n₃, h₃⟩ := h₃
    refine ObjectProperty.le_isoClosure _ _ ⟨max n₁ n₃, fun q hq ↦ ?_⟩
    let _ := Functor.ShiftSequence.tautological (degreeZeroCohomologyOnLocalization' T) ℤ
    exact ((degreeZeroCohomologyOnLocalization' T).homologySequence_exact₂ Tr hT q).isZero_X₂
      ((h₁ q (lt_of_le_of_lt (le_max_left _ _) hq)).eq_of_src _ _)
      ((h₃ q (lt_of_le_of_lt (le_max_right _ _) hq)).eq_of_tgt _ _)

/-- **A compact object over a connective dg algebra has cohomology bounded above.** -/
theorem bddAboveObj_of_isCompactObject (hT : IsConnective T) (X : derivedCategory' T)
    (hX : IsCompactObject.{u} X) : bddAboveObj T X := by
  refine ((ObjectProperty.triangEnvelope_le_iff _).2 ?_) X
    (Part5.isCompactObject_le_thickObj_regular k T X hX)
  rintro _ ⟨⟨⟩⟩
  exact ⟨0, fun q hq ↦ (isZero_dH_iff _ q).2 (exactAt_of_grading_eq_bot _ (hT q hq))⟩

end BoundedAbove

/-! ### A nonzero `H⁰`-module maps onto a simple module -/

section SimpleQuotient

variable {Y : Type u} [AddCommGroup Y] [Module k Y] [Module (RelationH0 k)ᵐᵒᵖ Y]
  [SMulCommClass (RelationH0 k)ᵐᵒᵖ k Y] [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y]

/-- **A nonzero right `H⁰`-module has a nonzero map to a simple module.** At a lowest vertex `v`
of the support no arrow lands in `Y e_v`, so any functional on `Y e_v` is `H⁰`-linear. -/
theorem exists_simple_functional [Nontrivial Y] :
    ∃ (v : Vertex) (ψ : Y →ₗ[k] k), ψ ≠ 0 ∧
      ∀ (a : RelationH0 k) (y : Y), ψ (MulOpposite.op a • y) = vertexChar v a * ψ y := by
  classical
  let supp : Finset Vertex :=
    Finset.univ.filter fun v ↦ ∃ y : Y, MulOpposite.op (relationVertex k v) • y ≠ 0
  have hne : supp.Nonempty := by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hy
    rw [← sum_vproj (k := k) y]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_contra hv
    exact h (Finset.mem_univ v) ⟨y, hv⟩
  let v := supp.min' hne
  have hv : ∃ y : Y, MulOpposite.op (relationVertex k v) • y ≠ 0 :=
    (Finset.mem_filter.1 (supp.min'_mem hne)).2
  have hlow : ∀ u < v, ∀ y : Y, MulOpposite.op (relationVertex k u) • y = 0 := by
    intro u hu y
    by_contra h
    exact absurd (supp.min'_le u (Finset.mem_filter.2 ⟨Finset.mem_univ u, y, h⟩)) (not_le.2 hu)
  obtain ⟨y₀, hy₀⟩ := hv
  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual k (relationVertexSpace k Y v), lam (vproj (k := k) Y v y₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hy₀ (congrArg Subtype.val
      ((Module.forall_dual_apply_eq_zero_iff k (vproj (k := k) Y v y₀)).1 h))
  refine ⟨v, lam ∘ₗ vproj (k := k) Y v, fun h ↦ hlam (LinearMap.congr_fun h y₀), fun a y ↦ ?_⟩
  have key : vproj (k := k) Y v (MulOpposite.op a • y) = vertexChar v a • vproj (k := k) Y v y := by
    apply Subtype.ext
    change MulOpposite.op (relationVertex k v) • MulOpposite.op a • y =
      vertexChar v a • (MulOpposite.op (relationVertex k v) • y)
    have hsplit : a * relationVertex k v = ∑ u, relationVertex k u * a * relationVertex k v := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, relationVertex_sum, one_mul]
    rw [← mul_smul, ← MulOpposite.op_mul, hsplit, Finset.op_sum, Finset.sum_smul,
      Finset.sum_eq_single v]
    · rw [show relationVertex k v * a * relationVertex k v = vertexChar v a • relationVertex k v
        from vertexCoeff_spec v a, MulOpposite.op_smul, smul_assoc]
    · intro u _ hu
      rcases lt_or_gt_of_ne hu with h | h
      · rw [mul_assoc, MulOpposite.op_mul, mul_smul, hlow u h, smul_zero]
      · have hc : relationVertex k u * (relationVertex k u * a * relationVertex k v) *
            relationVertex k v = relationVertex k u * a * relationVertex k v := by
          simp only [← mul_assoc, relationVertex_sq]
          rw [mul_assoc _ _ (relationVertex k v), relationVertex_sq]
        rw [relationVertexCorner_eq_zero k h _ hc, MulOpposite.op_zero, zero_smul]
    · exact fun h ↦ (h (Finset.mem_univ v)).elim
  change lam (vproj (k := k) Y v (MulOpposite.op a • y)) = vertexChar v a * lam (vproj (k := k) Y v y)
  rw [key, map_smul, smul_eq_mul]

end SimpleQuotient

/-! ### Every nonzero compact object maps nontrivially to a shifted simple -/

section SimpleHom

variable (D : RelationBlockData k)

/-- The `H⁰`-module of top cohomology, pulled back to `L`. -/
abbrev topModule (M : DifferentialGradedModule.{u, u, u} D.L.toDGA) :
    DifferentialGradedModule.{u, u, u} D.L.toDGA :=
  restrictScalars D.πL (topCohomDGModule (isConnective_freeQuiver D.L) D.πL D.isH0Quotient_πL M 0)

lemma topModule_grading (M : DifferentialGradedModule.{u, u, u} D.L.toDGA) (q : ℤ) (hq : q ≠ 0) :
    (topModule D M).grading q = ⊥ := by
  change (if q = 0 then ⊤ else ⊥ : Submodule k (topCohom M 0)) = ⊥
  simp [hq]

/-- A linear map between dg modules concentrated in degree `0` that commutes with the action
is a map of dg modules. -/
def heartHom {T : DifferentialGradedAlgebra.{u, u} k} {A A' : DifferentialGradedModule.{u, u, u} T}
    (hA : ∀ q : ℤ, q ≠ 0 → A.grading q = ⊥) (hA' : ∀ q : ℤ, q ≠ 0 → A'.grading q = ⊥)
    (ψ : A.M →ₗ[k] A'.M) (hψ : ∀ x (t : T.A), ψ (MulOpposite.op t • x) = MulOpposite.op t • ψ x) :
    A ⟶ A' where
  toFun := ψ
  map_smul x t := hψ x t
  map_grading n x hx := by
    by_cases hn : n = 0
    · subst hn; exact heartG_mem hA' _
    · rw [heartG_eq_zero hA hn hx, map_zero]; exact zero_mem _
  map_d := LinearMap.ext fun x ↦ by
    change ψ (A.d x) = A'.d (ψ x)
    rw [heartG_d hA x, heartG_d hA' _, map_zero]

/-- **An object with top cohomology in degree `0` maps nontrivially to a simple module.** -/
theorem exists_simple_hom_of_top (Z : derivedCategory' D.L.toDGA)
    (h0 : ¬ IsZero ((dH D.L.toDGA 0).obj Z)) (hpos : ∀ q, 0 < q → IsZero ((dH D.L.toDGA q).obj Z)) :
    ∃ (v : Vertex) (φ : Z ⟶ simpleObj v D), φ ≠ 0 := by
  let hL := isConnective_freeQuiver D.L
  let M := rep Z
  let e := repIso Z
  have hM : ∀ q, 0 < q → M.toCochainComplex.ExactAt q := fun q hq ↦
    (isZero_dH_iff M q).1 (IsZero.of_iso (hpos q hq) ((dH _ q).mapIso e))
  have hincl : IsIso ((toDerivedCategory' D.L.toDGA).map (smartTruncIncl M 0 hL)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2 (quasiIso_smartTruncIncl M 0 hL hM)
  let proj := smartTruncProj hL D.πL D.isH0Quotient_πL M 0
  have hproj : IsIso ((dH D.L.toDGA 0).map ((toDerivedCategory' D.L.toDGA).map proj)) :=
    (isIso_dH_map_iff proj 0).2 (quasiIsoAt_smartTruncProj hL D.πL D.isH0Quotient_πL M 0)
  let _ := topCohomModule hL D.πL D.isH0Quotient_πL M 0
  have : IsScalarTower k (RelationH0 k)ᵐᵒᵖ (topCohom M 0) :=
    (topCohomDGModule hL D.πL D.isH0Quotient_πL M 0).isScalarTower
  have : SMulCommClass (RelationH0 k)ᵐᵒᵖ k (topCohom M 0) := IsScalarTower.to_smulCommClass'
  have : Nontrivial (topCohom M 0) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hz : IsZero ((toDerivedCategory' D.L.toDGA).obj (topModule D M)) :=
      Functor.map_isZero _ (by
        rw [IsZero.iff_id_eq_zero]
        exact Hom.ext (LinearMap.ext fun x ↦ Subsingleton.elim (α := topCohom M 0) _ _))
    apply h0
    refine IsZero.of_iso ((dH _ 0).map_isZero hz) ?_
    exact (dH _ 0).mapIso (e.symm ≪≫ (asIso ((toDerivedCategory' D.L.toDGA).map
      (smartTruncIncl M 0 hL))).symm) ≪≫ asIso ((dH D.L.toDGA 0).map
        ((toDerivedCategory' D.L.toDGA).map proj))
  obtain ⟨v, ψ, hψ0, hψ⟩ := exists_simple_functional (k := k) (Y := topCohom M 0)
  let f : topModule D M ⟶ simpleL v D :=
    heartHom (topModule_grading D M) (simpleL_grading v D) ψ fun x t ↦ hψ (D.πL.toAlgebraHom t) x
  refine ⟨v, e.inv ≫ inv ((toDerivedCategory' D.L.toDGA).map (smartTruncIncl M 0 hL)) ≫
    (toDerivedCategory' D.L.toDGA).map (proj ≫ f), fun hφ ↦ hψ0 ?_⟩
  have hzero : (toDerivedCategory' D.L.toDGA).map (proj ≫ f) = 0 := by
    simpa only [Preadditive.IsIso.comp_left_eq_zero] using hφ
  -- read off the map on `H⁰`
  have hpi : IsIso ((gradedCohomologyFunctor D.L.toDGA 0).map proj) :=
    (NatIso.isIso_map_iff (cohomologyFunctorIso D.L.toDGA 0) proj).1 hproj
  have hnat := (cohomologyFunctorIso D.L.toDGA 0).hom.naturality (proj ≫ f)
  have h1 : (toDerivedCategory D.L.toDGA ⋙ cohomologyFunctor D.L.toDGA 0).map (proj ≫ f) = 0 := by
    change (dH D.L.toDGA 0).map ((toDerivedCategory' D.L.toDGA).map (proj ≫ f)) = 0
    rw [hzero, Functor.map_zero]
  rw [h1, zero_comp, Functor.map_comp] at hnat
  have h5 : (gradedCohomologyFunctor D.L.toDGA 0).map f = 0 := by
    rw [← cancel_epi ((cohomologyFunctorIso D.L.toDGA 0).hom.app _ ≫
      (gradedCohomologyFunctor D.L.toDGA 0).map proj), comp_zero, Category.assoc, ← hnat]
  refine LinearMap.ext fun x ↦ (heartMk_bijective (simpleL_grading v D)).1 ?_
  rw [LinearMap.zero_apply]
  exact (congrArg (fun g ↦ g.hom (heartMk (topModule_grading D M) x)) h5).trans
    (map_zero (heartMk (simpleL_grading v D))).symm

/-- **Every nonzero compact object of `D(L)` maps nontrivially to a shifted simple module.** -/
theorem exists_simple_hom (Z : derivedCategory' D.L.toDGA) (hZ : IsCompactObject.{u} Z)
    (hne : ¬ IsZero Z) : ∃ (v : Vertex) (n : ℤ) (φ : Z ⟶ (simpleObj v D)⟦n⟧), φ ≠ 0 := by
  classical
  obtain ⟨N, hN⟩ := bddAboveObj_of_isCompactObject (isConnective_freeQuiver D.L) Z hZ
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun q ↦ ¬ IsZero ((dH _ q).obj Z))
    ⟨N, fun q hq ↦ by by_contra h; exact hq (hN q (by omega))⟩
    (by
      by_contra h
      push Not at h
      exact hne (isZero_of_forall_isZero_dH Z h))
  obtain ⟨v, φ, hφ⟩ := exists_simple_hom_of_top D (Z⟦m⟧)
    (fun h ↦ hm (IsZero.of_iso h (dHShiftIso Z m 0).symm |>.of_iso (by rw [add_zero])))
    (fun q hq ↦ IsZero.of_iso (by
      by_contra h
      exact absurd (hmax (m + q) h) (by omega)) (dHShiftIso Z m q))
  let adj := (shiftEquiv (derivedCategory' D.L.toDGA) m).toAdjunction
  refine ⟨v, -m, adj.homEquiv _ _ φ, fun h ↦ hφ ?_⟩
  have := (adj.homEquiv_counit _ _ (adj.homEquiv _ _ φ))
  rw [Equiv.symm_apply_apply, h, Functor.map_zero, zero_comp] at this
  exact this

end SimpleHom

end GorensteinSymmetry.Part4
