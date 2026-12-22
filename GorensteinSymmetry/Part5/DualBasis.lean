module

public import GorensteinSymmetry.Part5.DualEvaluation
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteFree

/-! # The evaluation isomorphisms for finite-cell modules -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped DirectSum ZeroObject TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

namespace DualPairing

attribute [local instance] DifferentialGraded.tensorRawAddCommGroup
attribute [local instance 2000] DifferentialGraded.tensorRawAddCommMonoid
attribute [local instance] KDual.dualModule KDual.dualIsScalarTower

variable {k : Type u} [Field k]
variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- Finite-coproduct projections on `∐ G` for `[Fintype J]`. -/
def finiteCoprodProj {J : Type u} [DecidableEq J] (G : J → DifferentialGradedModule C) (j : J) :
    (∐ G) ⟶ G j :=
  Limits.Sigma.desc fun i ↦ if h : i = j then eqToHom (congrArg G h) else 0

theorem finiteCoprod_sum_id {J : Type u} [Fintype J] [DecidableEq J]
    (G : J → DifferentialGradedModule C) :
    ∑ j : J, finiteCoprodProj G j ≫ Limits.Sigma.ι G j = 𝟙 (∐ G) := by
  refine Limits.Sigma.hom_ext _ _ fun i ↦ ?_
  rw [Preadditive.comp_sum, Category.comp_id]
  have hterm : ∀ j : J, Limits.Sigma.ι G i ≫ (finiteCoprodProj G j ≫ Limits.Sigma.ι G j) =
      if i = j then Limits.Sigma.ι G i else 0 := by
    intro j
    rw [← Category.assoc, finiteCoprodProj, Limits.Sigma.ι_comp_desc]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem hom_sum_toFun_apply {M N : DifferentialGradedModule C} {ι : Type*} (s : Finset ι)
    (f : ι → (M ⟶ N)) (x : M.M) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, (f i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Hom.hom_zero_toFun]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Hom.hom_add_toFun, LinearMap.add_apply, ih]

theorem dualFun_sum {M : DifferentialGraded.LeftModule C} {ι : Type*} (s : Finset ι)
    (f : ι → (KDual.kDualLeft k M).M) (x : M.M) :
    KDual.dualFun (∑ i ∈ s, f i) x = ∑ i ∈ s, KDual.dualFun (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [KDual.dualFun_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, KDual.dualFun_add, LinearMap.add_apply, ih]

theorem balancedBilinear_map_congr_left {W : DifferentialGradedModule C}
    {M : DifferentialGraded.LeftModule C} {Q : CochainComplex (ModuleCat.{u} k) ℤ}
    (b : DifferentialGraded.BalancedBilinear W M Q) {p₁ p₂ q n : ℤ}
    (h₁ : p₁ + q = n) (h₂ : p₂ + q = n) (w₁ : W.grading p₁) (w₂ : W.grading p₂)
    (y : M.grading q) (hw : w₁.val = w₂.val) :
    b.map p₁ q n h₁ w₁ y = b.map p₂ q n h₂ w₂ y := by
  have hp : p₁ = p₂ := by omega
  subst hp
  exact congrArg (fun u ↦ b.map p₁ q n h₁ u y) (Subtype.ext hw)



/-- A homogeneous dual basis for the underlying graded module. The coordinate
maps need not commute with the differential. -/
structure HomogeneousDualBasis (P : DifferentialGradedModule C) where
  ι : Type u
  [finite : Fintype ι]
  m : ι → ℤ
  x : ∀ i, P.grading (-m i)
  f : ∀ i, (homDualLeft P).grading (m i)
  expand : ∀ y : P.M, ∑ i, MulOpposite.op ((f i).val.val y) • (x i).val = y

attribute [instance] HomogeneousDualBasis.finite

namespace HomogeneousDualBasis

variable {P : DifferentialGradedModule C}

private def compose {U V W : DifferentialGradedModule C}
    (f : GradedHom U V) (g : GradedHom V W) : GradedHom U W where
  toFun := g.toFun.comp f.toFun
  map_grading n x hx := g.map_grading n _ (f.map_grading n x hx)
  map_smul x a := by simp [f.map_smul, g.map_smul]

/-- Read a basis and its coordinate maps from a graded sum of shifts of the regular module. -/
theorem nonempty (hP : HasFiniteCellFiltration P) : Nonempty (HomogeneousDualBasis P) := by
  classical
  obtain ⟨I, hI, m, φ, ψ, hψφ, -⟩ := isFiniteFreeAsGradedModule_of_hasFiniteCellFiltration hP
  let := Fintype.ofFinite I
  let G := fun i ↦ shift (regularModule C) (m i)
  let incl (i : I) : GradedHom (G i) P := compose (Limits.Sigma.ι G i).toGradedHom ψ
  let proj (i : I) : GradedHom P (G i) := compose φ (finiteCoprodProj G i).toGradedHom
  have h1 (i : I) : (1 : C.A) ∈ (G i).grading (-m i) := by
    change (1 : C.A) ∈ C.grading (-m i + m i)
    simpa using SetLike.one_mem_graded C.grading
  let x (i : I) : P.grading (-m i) :=
    ⟨(incl i).toFun (1 : C.A), (incl i).map_grading _ _ (h1 i)⟩
  let f (i : I) := (homDualLeftGradingEquiv P (m i)).symm
    ⟨(proj i).toFun, (proj i).map_grading, fun a y ↦ (proj i).map_smul y a⟩
  refine ⟨⟨I, m, x, f, ?_⟩⟩
  intro y
  have hs := hom_sum_toFun_apply Finset.univ
    (fun i ↦ finiteCoprodProj G i ≫ Limits.Sigma.ι G i) (φ.toFun y)
  rw [finiteCoprod_sum_id] at hs
  calc
    _ = ∑ i, (incl i).toFun ((proj i).toFun y) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let a : C.A := (proj i).toFun y
      change MulOpposite.op a • (incl i).toFun (1 : C.A) = _
      rw [← (incl i).map_smul]
      exact congrArg (incl i).toFun (one_mul a)
    _ = ψ.toFun (φ.toFun y) := by
      change (∑ i, ψ.toFun ((finiteCoprodProj G i ≫ Limits.Sigma.ι G i).toFun (φ.toFun y))) = _
      rw [← map_sum]
      exact congrArg ψ.toFun hs.symm
    _ = y := hψφ y

/-- The same identity on the dual side. -/
theorem expand_dual (B : HomogeneousDualBasis P) (g : (homDualLeft P).M) :
    ∑ i, g.val (B.x i).val • (B.f i).val = g := by
  apply Subtype.ext
  ext y
  have h := congrArg g.val (B.expand y)
  rw [map_sum] at h
  simp only [homDualCarrier_map_smul g.property] at h
  erw [Submodule.coe_sum, LinearMap.sum_apply]
  exact h

end HomogeneousDualBasis

/-- In degree n the inverse sends g to the sum of g(xᵢ) ⊗ fᵢ. -/
theorem evalHomComplex_bijective_of_hasFiniteCellFiltration (W : DifferentialGradedModule C)
    {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P) (n : ℤ) :
    Function.Bijective (((evalHomComplex P W).f n).hom) := by
  obtain ⟨B⟩ := HomogeneousDualBasis.nonempty hP
  let ev (i : B.ι) : ((homComplex P W).X n) →ₗ[k] W.grading (-B.m i + n) :=
    { toFun := fun g ↦ ⟨g.val (B.x i).val, g.property.1 _ _ (B.x i).property⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let b := DifferentialGraded.tensorTmul W (homDualLeft P)
  let inv : ((homComplex P W).X n) →ₗ[k] ((DifferentialGraded.tensorComplex W (homDualLeft P)).X n) :=
    ∑ i, ((b.map (-B.m i + n) (B.m i) n (by omega)).flip (B.f i)).comp (ev i)
  have hinv (g : (homComplex P W).X n) :
      inv g = ∑ i, b.map (-B.m i + n) (B.m i) n (by omega) (ev i g) (B.f i) := by
    simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · suffices inv.comp ((evalHomComplex P W).f n).hom = LinearMap.id from
      fun z ↦ LinearMap.congr_fun this z
    refine DifferentialGraded.tensorDeg_linearMap_ext W (homDualLeft P) fun p q hpq w f ↦ ?_
    let c (i : B.ι) : C.grading (-B.m i + q) :=
      ⟨f.val.val (B.x i).val, (Submodule.mem_inducedGrading.mp f.property).1 _ _ (B.x i).property⟩
    let z (i : B.ι) : (homDualLeft P).grading q :=
      ⟨(c i).val • (B.f i).val, by
        have h := (homDualLeft P).smul_mem _ _ _ _ (c i).property (B.f i).property
        rwa [show -B.m i + q + B.m i = q by omega] at h⟩
    have hz : ∑ i, z i = f := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact B.expand_dual f.val
    change inv (((evalHomComplex P W).f n).hom (b.map p q n hpq w f)) = b.map p q n hpq w f
    rw [hinv]
    refine Eq.trans ?_ (congrArg (b.map p q n hpq w) hz)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heval := evalHomComplex_tmul P W p q n hpq w f (B.x i).val
    refine (balancedBilinear_map_congr_left b (p₂ := p + (-B.m i + q)) _ (by omega)
      _ ⟨_, W.smul_mem _ _ _ _ w.property (c i).property⟩ _ heval).trans ?_
    refine (b.balance p (-B.m i + q) (B.m i) n (by omega) (by omega) w (c i) (B.f i)).trans ?_
    exact DifferentialGraded.BalancedBilinear.map_congr W (homDualLeft P) b _ _ _ _ _ _ _ _ _ rfl
  · intro g
    rw [hinv, map_sum]
    apply Subtype.ext
    ext y
    erw [Submodule.coe_sum, LinearMap.sum_apply]
    refine Eq.trans ?_ (congrArg g.val (B.expand y))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (evalHomComplex_tmul P W _ _ _ _ (ev i g) (B.f i) y).trans (g.property.2 _ _).symm

/-- Read a functional on the graded dual along the copy of C generated by f.
The parity factor cancels the parity in `evalDualHom_pure`. -/
private def readDual {P : DifferentialGradedModule C} {m : ℤ} (f : (homDualLeft P).grading m) :
    (KDual.kDualLeft k (homDualLeft P)).M →ₗ[k] (dualBimodule k C).rightModule.M :=
  let u : C.A →ₗ[k] (homDualLeft P).M :=
    { toFun := fun c ↦ c • f.val
      map_add' := fun c d ↦ add_smul c d _
      map_smul' := fun r c ↦ smul_assoc r c _ }
  let v := ((-m).negOnePow : ℤ) • u.dualMap
  { toFun := fun Φ ↦ ⟨v (KDual.dualFun Φ), by
      refine KDual.map_mem_dualCarrier (M := homDualLeft P)
        (N := DifferentialGraded.LeftModule.regular C) v.toAddMonoidHom ?_ (KDual.dualFun_mem Φ)
      intro q z hz
      refine Submodule.mem_iSup_of_mem (q + m) fun r hr c hc ↦ ?_
      change ((-m).negOnePow : ℤ) • z (c • f.val) = 0
      rw [hz (r + m) (by omega) _ ((homDualLeft P).smul_mem r m _ _ hc f.property), smul_zero]⟩
    map_add' := fun Φ Ψ ↦ Subtype.ext (map_add v (KDual.dualFun Φ) (KDual.dualFun Ψ))
    map_smul' := fun r Φ ↦ Subtype.ext (map_smul v r (KDual.dualFun Φ)) }

/-- Balancing moves the coefficient f(x) onto the dual bimodule. -/
private lemma pure_readDual {P : DifferentialGradedModule C} {m p q : ℤ}
    (x : P.grading p) (lam : (dualBimodule k C).rightModule.grading q)
    (v : P.grading (-m)) (f : (homDualLeft P).grading m) :
    let t := ((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).pure P).toLinearMap
    t v.val (readDual f ((evalDualHom P).toFun (t x.val lam.val))) =
      t (MulOpposite.op (f.val.val x.val) • v.val) lam.val := by
  intro t
  let a : C.grading (p + m) :=
    ⟨f.val.val x.val, (Submodule.mem_inducedGrading.mp f.property).1 p x.val x.property⟩
  refine Eq.trans ?_
    (((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).pure P).balance
      (-m) q (p + m) v lam a).symm
  apply congrArg (t v.val)
  apply KDual.dualFun_injective
  ext c
  rw [dualBimodule_leftAction_apply]
  change ((-m).negOnePow : ℤ) • KDual.dualFun ((evalDualHom P).toFun
    (t x.val lam.val)) (c • f.val) = KDual.dualFun lam.val (c * DirectSum.parity C.grading a.val)
  unfold t
  rw [evalDualHom_pure, DirectSum.parity_apply_of_mem P.grading x.property,
    DirectSum.parity_apply_of_mem C.grading a.property, map_zsmul, map_zsmul,
    mul_smul_comm, map_zsmul, smul_smul]
  have h : (-m).negOnePow * p.negOnePow = (p + m).negOnePow := by
    rw [Int.negOnePow_neg, mul_comm, ← Int.negOnePow_add]
  rw [← Units.val_mul, h]
  rfl

/-- The dual-basis formula gives the evaluation isomorphism with coefficients in DC. -/
theorem evalDualHom_bijective_of_hasFiniteCellFiltration {P : DifferentialGradedModule C}
    (hP : HasFiniteCellFiltration P) :
    Function.Bijective (evalDualHom P).toFun := by
  obtain ⟨B⟩ := HomogeneousDualBasis.nonempty hP
  let t := ((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).pure P).toLinearMap
  let inv : (KDual.kDualLeft k (homDualLeft P)).M →ₗ[k]
      (DifferentialGraded.Bimodule.tensorObj' (dualBimodule k C) P).M :=
    ∑ i, (t (B.x i).val).comp (readDual (B.f i))
  have hinv (Φ : (KDual.kDualLeft k (homDualLeft P)).M) :
      inv Φ = ∑ i, t (B.x i).val (readDual (B.f i) Φ) := by
    simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · suffices inv.comp (evalDualHom P).toFun = LinearMap.id from fun z ↦ LinearMap.congr_fun this z
    refine DifferentialGraded.Bimodule.tensorObj_linearMap_ext (dualBimodule k C) P _ _ fun x lam ↦ ?_
    change inv ((evalDualHom P).toFun (t x lam)) = t x lam
    induction x using DirectSum.Decomposition.inductionOn P.grading with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | homogeneous x =>
      induction lam using DirectSum.Decomposition.inductionOn
          (dualBimodule k C).rightModule.grading with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | homogeneous lam =>
        rw [hinv]
        refine Eq.trans ?_ (congrArg (fun y ↦ t y lam.val) (B.expand x.val))
        simp only [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ pure_readDual x lam (B.x i) (B.f i)
  · intro Φ
    apply KDual.dualFun_injective
    ext g
    rw [hinv, map_sum, dualFun_sum]
    refine Eq.trans ?_ (congrArg (KDual.dualFun Φ) (B.expand_dual g))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold t
    rw [evalDualHom_pure, DirectSum.parity_apply_of_mem P.grading (B.x i).property, map_zsmul, map_zsmul]
    change ((-B.m i).negOnePow : ℤ) • (((-B.m i).negOnePow : ℤ) •
      KDual.dualFun Φ (g.val (B.x i).val • (B.f i).val)) = _
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

end DualPairing

end GorensteinSymmetry.Part5
