module

public import GorensteinSymmetry.Part23.DiagonalCells

/-! # The diagonal augmentation and an explicit contraction -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

variable {k : Type u} [Field k]

/-- Componentwise additive and `k`-module structure on `{ a : B_L.A // a * p.val = a }`. -/
def leftIdemSubmodule {B_L : DifferentialGradedAlgebra.{u, u} k} (p : DGIdem B_L) :
    Submodule k B_L.A where
  carrier := { a : B_L.A | a * p.val = a }
  add_mem' {a b} ha hb := by show (a + b) * p.val = a + b; rw [add_mul, ha, hb]
  zero_mem' := by show (0 : B_L.A) * p.val = 0; rw [zero_mul]
  smul_mem' c {a} ha := by show (c • a) * p.val = c • a; rw [smul_mul_assoc, ha]

/-- Carrier of the `(B_L, T)`-bimodule attached to `R_L : MatrixRep T B_L`. -/
abbrev RepCarrier {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) : Type u :=
  Π v : T.V, Π α : R_L.Idx v, leftIdemSubmodule (R_L.idem α)

/-- Degree-`n` submodule of `RepCarrier R_L`. -/
def repGrading {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (n : ℤ) : Submodule k (RepCarrier R_L) where
  carrier := { f | ∀ v α, (f v α).1 ∈ B_L.grading n }
  add_mem' {_ _} hf hg v α := Submodule.add_mem _ (hf v α) (hg v α)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c {_} hf v α := Submodule.smul_mem _ c (hf v α)

lemma rep_d_mem_idem {B_L : DifferentialGradedAlgebra.{u, u} k} (p : DGIdem B_L)
    (a : leftIdemSubmodule p) : B_L.d a.1 * p.val = B_L.d a.1 := by
  have hdap : ∀ x : B_L.A, B_L.d (x * p.val) = B_L.d x * p.val := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | @homogeneous r x =>
      have := B_L.leibniz r 0 x.1 p.val x.2 p.mem_zero
      rw [p.d_eq_zero, mul_zero, smul_zero, add_zero] at this
      exact this
  rw [← hdap a.1, a.2]

/-- Right `T.toDGA.Aᵐᵒᵖ`-module structure on `RepCarrier R_L`. -/
@[instance_reducible]
def repRightModule {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) : Module T.toDGA.Aᵐᵒᵖ (RepCarrier R_L) where
  smul x f v α' :=
    let x' : PathAlg k T.toFreeGradedQuiver := x.unop
    ⟨∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' x', by
      show (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' x') *
          (R_L.idem α').val = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_assoc, R_L.evalEntry_idem_right]⟩
  one_smul f := funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
    change (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' (1 : PathAlg k T.toFreeGradedQuiver)) =
      (f v α').1
    rw [← PathAlg.sum_e]
    have h1 : ∀ u (α : R_L.Idx u),
        R_L.evalEntry u v α α' (∑ w : T.V, PathAlg.e w) =
          if hu : u = v then if hα : (hu ▸ α) = α' then (R_L.idem α').val else 0 else 0 := fun u α ↦ by
      rw [map_sum]
      by_cases hu : u = v
      · subst hu
        rw [Finset.sum_eq_single u]
        · simp only [MatrixRep.evalEntry_e, ↓reduceDIte]
          split_ifs with hα
          · subst hα; rfl
          · rfl
        · intro w _ hw
          simp [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hu, ↓reduceDIte]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hwu : w = u
        · subst hwu; simp [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, hu]
        · simp [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, hwu]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single α']
      · rw [h1 v α']; simp only [↓reduceDIte]; exact (f v α').2
      · intro α _ hα; rw [h1 v α]; simp [hα]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [h1 u α]; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_smul x y f := funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
    let x' : PathAlg k T.toFreeGradedQuiver := x.unop
    let y' : PathAlg k T.toFreeGradedQuiver := y.unop
    change (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' (y' * x')) =
      ∑ w : T.V, ∑ γ : R_L.Idx w,
        (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u w α γ y') *
          R_L.evalEntry w v γ α' x'
    simp_rw [R_L.evalEntry_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    trans ∑ p : (Σ u : T.V, R_L.Idx u), ∑ q : (Σ w : T.V, R_L.Idx w),
        (f p.1 p.2).1 * (R_L.evalEntry p.1 q.1 p.2 q.2 y' * R_L.evalEntry q.1 v q.2 α' x')
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Fintype.sum_sigma]
    · rw [Finset.sum_comm, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Fintype.sum_sigma]
  smul_zero x := funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
    change (∑ u : T.V, ∑ α : R_L.Idx u, (0 : B_L.A) * _) = 0; simp
  smul_add x f g := funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
    let x' : PathAlg k T.toFreeGradedQuiver := x.unop
    change (∑ u : T.V, ∑ α : R_L.Idx u, ((f u α).1 + (g u α).1) * R_L.evalEntry u v α α' x') =
      (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' x') +
      (∑ u : T.V, ∑ α : R_L.Idx u, (g u α).1 * R_L.evalEntry u v α α' x')
    simp_rw [add_mul, Finset.sum_add_distrib]
  add_smul x y f := funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
    let x' : PathAlg k T.toFreeGradedQuiver := x.unop
    let y' : PathAlg k T.toFreeGradedQuiver := y.unop
    change (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' (x' + y')) =
      (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' x') +
      (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' y')
    simp_rw [map_add, mul_add, Finset.sum_add_distrib]
  zero_smul f := funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
    change (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' (0 : PathAlg k T.toFreeGradedQuiver)) = 0
    simp

/-- `DirectSum.Decomposition` for `repGrading R_L`. -/
@[instance_reducible]
def repDecomposition {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) : DirectSum.Decomposition (repGrading R_L) :=
  Grading.finitePi (fun v ↦ Grading.pointwise (fun α : R_L.Idx v ↦
      fun n ↦ (B_L.grading n).comap (leftIdemSubmodule (R_L.idem α)).subtype))
    (fun v ↦ Grading.finitePi _ fun α ↦ by
      let e := R_L.idem α
      refine Grading.summand B_L.grading (leftIdemSubmodule e) (LinearMap.mulRight k e.val)
        ?_ (fun _ hx ↦ hx) ?_
      · intro x
        change x * e.val * e.val = x * e.val
        rw [mul_assoc, e.idem]
      · intro n x hx
        simpa using SetLike.mul_mem_graded hx e.mem_zero)

/-- Right dg `T.toDGA`-module attached to `R_L : MatrixRep T B_L`. -/
def rightModOfRep {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) : DifferentialGradedModule.{u, u, u} T.toDGA where
  M := RepCarrier R_L
  addCommGroup := inferInstance
  module := inferInstance
  rmodule := repRightModule R_L
  isScalarTower := @IsScalarTower.mk k T.toDGA.Aᵐᵒᵖ (RepCarrier R_L) _ (repRightModule R_L).toSMul _
    fun c x f ↦ funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
      let x' : PathAlg k T.toFreeGradedQuiver := x.unop
      change (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' (c • x')) =
        c • ∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' x'
      simp_rw [map_smul, mul_smul_comm, Finset.smul_sum]
  grading := repGrading R_L
  decomposition := repDecomposition R_L
  smul_mem p q f x hf hx v α' := Submodule.sum_mem _ fun u _ ↦
    Submodule.sum_mem _ fun α _ ↦
      SetLike.mul_mem_graded (hf u α) (R_L.evalEntry_mem u v α α' hx)
  d :=
    { toFun := fun f v α ↦ ⟨B_L.d (f v α).1, rep_d_mem_idem (R_L.idem α) (f v α)⟩
      map_add' := fun f g ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (map_add B_L.d _ _)
      map_smul' := fun c f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (map_smul B_L.d c _) }
  d_mem n f hf v α := B_L.d_mem n (f v α).1 (hf v α)
  d_comp_d := LinearMap.ext fun f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <|
    LinearMap.congr_fun B_L.d_comp_d (f v α).1
  leibniz p q f x hf hx := funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
    let x' : PathAlg k T.toFreeGradedQuiver := x
    change B_L.d (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' x') =
      (∑ u : T.V, ∑ α : R_L.Idx u, B_L.d (f u α).1 * R_L.evalEntry u v α α' x') +
      (p.negOnePow : ℤ) • (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' (PathAlg.gradedLeibnizExtend T.dGen x'))
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [B_L.leibniz p q (f u α).1 (R_L.evalEntry u v α α' x') (hf u α)
      (R_L.evalEntry_mem u v α α' hx), R_L.evalEntry_d]

/-- The `(B_L, T.toDGA)`-bimodule attached to `R_L : MatrixRep T B_L`. -/
def repBimodule {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) : DifferentialGraded.Bimodule B_L T.toDGA :=
  let lMod : Module B_L.A (RepCarrier R_L) :=
    { smul := fun a f v α ↦ ⟨a * (f v α).1, by show a * (f v α).1 * (R_L.idem α).val = _; rw [mul_assoc, (f v α).2]⟩
      one_smul := fun f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (one_mul _)
      mul_smul := fun a b f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (mul_assoc _ _ _)
      smul_zero := fun a ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (mul_zero a)
      smul_add := fun a f g ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (mul_add a _ _)
      add_smul := fun a b f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (add_mul a b _)
      zero_smul := fun f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (zero_mul _) }
  mkBimoduleOfLeftModule (rightModOfRep R_L) lMod
    (@IsScalarTower.mk k B_L.A (RepCarrier R_L) _ lMod.toSMul _
      fun c a f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (smul_mul_assoc c a (f v α).1))
    (fun r n a f ha hf v α ↦ SetLike.mul_mem_graded ha (hf v α))
    (fun r n a f ha hf ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (B_L.leibniz r n a (f v α).1 ha (hf v α)))
    (fun a f x ↦ funext fun v ↦ funext fun α' ↦ Subtype.ext <| by
      let x' : PathAlg k T.toFreeGradedQuiver := x
      change a * (∑ u : T.V, ∑ α : R_L.Idx u, (f u α).1 * R_L.evalEntry u v α α' x') =
        ∑ u : T.V, ∑ α : R_L.Idx u, (a * (f u α).1) * R_L.evalEntry u v α α' x'
      simp_rw [Finset.mul_sum, mul_assoc])

/-- For `R_L = MatrixRep.ofHom T (idHom T.toDGA)`, `rightModOfRep R_L` is canonically isomorphic
to `regularModule T.toDGA` via `f ↦ ∑ v, (f v ()).1`. -/
def rightModOfHomIdIso (T : FreeGradedQuiverDGA k) :
    rightModOfRep (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) ≅
      regularModule T.toDGA := by
  let R₀ := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)
  let eDGA (v : T.V) : T.toDGA.A := (T.vertexIdem v).val
  have he_self : ∀ v : T.V, eDGA v * eDGA v = eDGA v := fun v ↦ (T.vertexIdem v).idem
  have he_ne : ∀ {u v : T.V}, u ≠ v → eDGA u * eDGA v = 0 := fun {u v} h ↦ by
    have hp := PathAlg.e_mul_e (k := k) u v
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)] at hp
    exact hp
  have hsum_e : (∑ v : T.V, eDGA v) = 1 := PathAlg.sum_e
  let evalDGA (u v : T.V) (α : R₀.Idx u) (α' : R₀.Idx v) : T.toDGA.A →ₗ[k] T.toDGA.A :=
    R₀.evalEntry u v α α'
  have heval_eq : ∀ (u v : T.V) (x : T.toDGA.A),
      evalDGA u v PUnit.unit PUnit.unit x = eDGA u * x * eDGA v := fun u v x ↦
    MatrixRep.ofHom_evalEntry_eq_corner T (DifferentialGradedAlgebra.idHom T.toDGA) u v x
  let fwdLin : RepCarrier R₀ →ₗ[k] T.toDGA.A :=
    { toFun := fun f ↦ ∑ v : T.V, (f v PUnit.unit).1
      map_add' := fun f g ↦ by
        show (∑ v : T.V, ((f v PUnit.unit).1 + (g v PUnit.unit).1)) = _
        rw [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        show (∑ v : T.V, c • (f v PUnit.unit).1) = c • (∑ v : T.V, (f v PUnit.unit).1)
        rw [Finset.smul_sum] }
  let fwd : rightModOfRep R₀ ⟶ regularModule T.toDGA :=
    { toFun := fwdLin
      map_smul := fun f x ↦ by
        let f' : RepCarrier R₀ := f
        change (∑ v : T.V, ∑ u : T.V, ∑ α : R₀.Idx u, (f' u α).1 * evalDGA u v α PUnit.unit x) =
          (∑ u : T.V, (f' u PUnit.unit).1) * x
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hstep : ∀ v : T.V, (∑ α : R₀.Idx u, (f' u α).1 * evalDGA u v α PUnit.unit x) =
            (f' u PUnit.unit).1 * x * eDGA v := fun v ↦ by
          rw [Finset.univ_unique, Finset.sum_singleton, heval_eq, ← mul_assoc, ← mul_assoc]
          have hf : (f' u PUnit.unit).1 * eDGA u = (f' u PUnit.unit).1 := (f' u PUnit.unit).2
          rw [hf]
        simp_rw [hstep, ← Finset.mul_sum, hsum_e, mul_one]
      map_grading := fun n f hf ↦ Submodule.sum_mem _ fun v _ ↦ hf v PUnit.unit
      map_d := LinearMap.ext fun f ↦ by
        change (∑ v : T.V, T.toDGA.d (f v PUnit.unit).1) = T.toDGA.d (∑ v : T.V, (f v PUnit.unit).1)
        exact (map_sum T.toDGA.d _ _).symm }
  let invFun : T.toDGA.A → RepCarrier R₀ := fun x v _ ↦
    ⟨x * eDGA v, by show (x * eDGA v) * eDGA v = x * eDGA v; rw [mul_assoc, he_self]⟩
  refine dgModuleIsoOfBijective fwd invFun ?_ ?_
  · intro f
    let f' : RepCarrier R₀ := f
    funext v; funext α; cases α; apply Subtype.ext
    change (∑ u : T.V, (f' u PUnit.unit).1) * eDGA v = (f' v PUnit.unit).1
    rw [Finset.sum_mul, Finset.sum_eq_single v]
    · exact (f' v PUnit.unit).2
    · intro u _ hu
      have hfu : (f' u PUnit.unit).1 * eDGA u = (f' u PUnit.unit).1 := (f' u PUnit.unit).2
      rw [← hfu, mul_assoc, he_ne hu, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x
    change (∑ v : T.V, x * eDGA v) = x
    rw [← Finset.mul_sum, hsum_e, mul_one]

/-! #### Explicit augmentation `cellAug R_L` and contracting homotopy -/

section
variable {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k} (R_L : MatrixRep T B_L)

local notation "R₀" => MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)

/-- Evaluate a vertex cell in every component of the associated representation. -/
def cellAugPair (v : T.V) (α : R_L.Idx v) :
    B_L.A →ₗ[k] PathAlg k T.toFreeGradedQuiver →ₗ[k] RepCarrier R_L :=
  LinearMap.mk₂ k
    (fun a t w γ ↦ ⟨a * R_L.evalEntry v w α γ t, by
      change (a * R_L.evalEntry v w α γ t) * (R_L.idem γ).val = _
      rw [mul_assoc, R_L.evalEntry_idem_right]⟩)
    (fun a b t ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (add_mul a b _))
    (fun c a t ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (smul_mul_assoc c a _))
    (fun a t s ↦ funext fun w ↦ funext fun γ ↦ Subtype.ext <| by
      change a * R_L.evalEntry v w α γ (t + s) = a * R_L.evalEntry v w α γ t + a * R_L.evalEntry v w α γ s
      rw [map_add, mul_add])
    (fun c a t ↦ funext fun w ↦ funext fun γ ↦ Subtype.ext <| by
      change a * R_L.evalEntry v w α γ (c • t) = c • (a * R_L.evalEntry v w α γ t)
      rw [map_smul, mul_smul_comm])

def cellAugLin : CellCarrier T R_L R₀ →ₗ[k] RepCarrier R_L :=
  cellLift R_L R₀ (fun v α _ ↦ cellAugPair R_L v α) (fun _ _ _ ↦ 0)

lemma cellAugLin_cell0 (v : T.V) (α : R_L.Idx v) (a : B_L.A) (t : T.toDGA.A) (w : T.V) (γ : R_L.Idx w) :
    (cellAugLin R_L (cell0 v α PUnit.unit a t) w γ).1 = a * R_L.evalEntry v w α γ t := by
  unfold cellAugLin
  erw [cellLift_cell0]
  let x : PathAlg k T.toFreeGradedQuiver := t
  change a * (R_L.idem α).val * R_L.evalEntry v w α γ (PathAlg.e v * x) = a * R_L.evalEntry v w α γ x
  rw [mul_assoc, R_L.evalEntry_idem_left]
  suffices h : R_L.evalEntry v w α γ (PathAlg.e v * x) = R_L.evalEntry v w α γ x from congrArg (a * ·) h
  rw [R_L.evalEntry_mul, Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single α]
    · simp [R_L.evalEntry_idem_left]
    · intro δ _ hδ; simp [Ne.symm hδ]
    · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun δ _ ↦ ?_
    simp [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, Ne.symm hu]
  · simp

lemma cellAugLin_cell1 (g : T.G) (α : R_L.Idx (T.src g)) (a : B_L.A) (t : T.toDGA.A) :
    cellAugLin R_L (cell1 g α PUnit.unit a t) = 0 := by
  unfold cellAugLin
  erw [cellLift_cell1]
  rfl

end

/-- Augmentation morphism `CellBimodule T R_L (ofHom T id) ⟶ rightModOfRep R_L` sending
`cell0 v α () a t` to `(w, α') ↦ a * R_L.evalEntry v w α α' t` and `cell1` to `0`. -/
def cellAug {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) :
    (CellBimodule T R_L (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))).rightModule ⟶
      rightModOfRep R_L := by
  let R₀ := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)
  let evalDGA (v w : T.V) (α : R_L.Idx v) (γ : R_L.Idx w) : T.toDGA.A →ₗ[k] B_L.A :=
    R_L.evalEntry v w α γ
  have haug_cell0 (v : T.V) (α : R_L.Idx v) (a : B_L.A) (t : T.toDGA.A) (w : T.V) (γ : R_L.Idx w) :
      (cellAugLin R_L (cell0 v α PUnit.unit a t) w γ).1 = a * evalDGA v w α γ t :=
    cellAugLin_cell0 R_L v α a t w γ
  have haug_cell1 := cellAugLin_cell1 R_L
  refine
    { toFun := cellAugLin R_L
      map_smul := fun z x ↦ by
        let z' : CellCarrier T R_L R₀ := z
        let _ := repRightModule R_L
        show cellAugLin R_L (MulOpposite.op x • z') = MulOpposite.op x • cellAugLin R_L z'
        induction z' using cellCarrier_induction with
        | h0 => simp
        | hadd z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]
        | hc0 v α β a t =>
          cases β
          rw [cellRightSMul_cell0]
          funext w γ
          apply Subtype.ext
          change (cellAugLin R_L (cell0 v α PUnit.unit a (t * x)) w γ).1 =
            ∑ u : T.V, ∑ δ : R_L.Idx u, (cellAugLin R_L (cell0 v α PUnit.unit a t) u δ).1 *
              R_L.evalEntry u w δ γ x
          simp_rw [haug_cell0]
          have he := congrArg (a * ·) (R_L.evalEntry_mul v w α γ t x)
          simp_rw [Finset.mul_sum, ← mul_assoc] at he
          exact he
        | hc1 g α β a t =>
          cases β
          rw [cellRightSMul_cell1, haug_cell1, haug_cell1, smul_zero]
      map_grading := fun n z hz ↦ by
        change cellAugLin R_L z ∈ repGrading R_L n
        apply cellLift_mem _ _ _ _ _ _ _ hz
        · intro v α β p q a t ha ht hpq w γ
          have h := SetLike.mul_mem_graded ha (R_L.evalEntry_mem v w α γ ht)
          rw [hpq, sub_zero] at h
          exact h
        · intros; exact (repGrading R_L n).zero_mem
      map_d := LinearMap.ext fun z ↦ by
        let z' : CellCarrier T R_L R₀ := z
        let dRep : RepCarrier R_L →ₗ[k] RepCarrier R_L := (rightModOfRep R_L).d
        show cellAugLin R_L (cellTotalD R_L R₀ z') = dRep (cellAugLin R_L z')
        induction z' using cellCarrier_induction with
        | h0 => simp
        | hadd z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]
        | hc0 v α β a t =>
          cases β
          induction a using DirectSum.Decomposition.inductionOn B_L.grading with
          | zero => simp
          | add a₁ a₂ h₁ h₂ => simp [cell0_add_left, map_add, h₁, h₂]
          | @homogeneous r a =>
            simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0, add_zero,
              cellDiagD_cell0 R_L R₀ v α PUnit.unit a.2 t, map_add, map_zsmul]
            funext w; funext α'; apply Subtype.ext
            change (cellAugLin R_L (cell0 v α PUnit.unit (B_L.d a.1) t) w α').1 +
                (r.negOnePow : ℤ) • (cellAugLin R_L (cell0 v α PUnit.unit a.1 (T.toDGA.d t)) w α').1 =
              B_L.d (cellAugLin R_L (cell0 v α PUnit.unit a.1 t) w α').1
            rw [haug_cell0, haug_cell0, haug_cell0]
            induction t using DirectSum.Decomposition.inductionOn T.toDGA.grading with
            | zero => simp
            | add t₁ t₂ h₁ h₂ =>
              simp only [map_add, mul_add, smul_add] at h₁ h₂ ⊢
              rw [← h₁, ← h₂]; abel
            | @homogeneous s t =>
              let tP : PathAlg k T.toFreeGradedQuiver := t.1
              have hleib : B_L.d (a.1 * R_L.evalEntry v w α α' tP) =
                  B_L.d a.1 * R_L.evalEntry v w α α' tP +
                  (r.negOnePow : ℤ) • (a.1 * R_L.evalEntry v w α α' (T.d tP)) := by
                rw [B_L.leibniz r s a.1 (R_L.evalEntry v w α α' tP) a.2
                  (R_L.evalEntry_mem v w α α' t.2), R_L.evalEntry_d]; rfl
              exact hleib.symm
        | hc1 g α β a t =>
          cases β
          rw [haug_cell1, map_zero]
          induction a using DirectSum.Decomposition.inductionOn B_L.grading with
          | zero => simp
          | add a₁ a₂ h₁ h₂ => simp [cell1_add_left, map_add, h₁, h₂]
          | @homogeneous r a =>
            simp only [cellTotalD, LinearMap.add_apply, cellDiagD_cell1 R_L R₀ g α PUnit.unit a.2 t,
              cellTwist_cell1 R_L R₀ g α PUnit.unit a.2 t, cellPhi_cell1 R_L R₀ g α PUnit.unit a.2 t,
              map_add, map_zsmul, map_sub, map_sum, haug_cell1, smul_zero, add_zero]
            have htw0 : cellAugLin R_L (cellLeftSMul (a.1 * (R_L.idem α).val)
                (MulOpposite.op ((R₀.idem (v := T.tgt g) PUnit.unit).val * t) •
                  cellDeriv R_L R₀ (T.src g) (T.tgt g) α PUnit.unit (T.dGen g))) = 0 := by
              exact cellLift_zero_deriv (R_L := R_L) (R_R := R₀)
                (fun v α _ ↦ cellAugPair R_L v α) _ _ α PUnit.unit _ _ (T.dGen_deg g)
            rw [htw0, smul_zero, zero_add, zero_add]
            suffices hsub0 :
                (∑ α'' : R_L.Idx (T.tgt g), cellAugLin R_L (cell0 (T.tgt g) α'' PUnit.unit (a.1 * R_L.matGen g α α'') t)) -
                (∑ β' : R₀.Idx (T.src g), cellAugLin R_L (cell0 (T.src g) α β' a.1 (R₀.matGen g β' PUnit.unit * t))) = 0 by
              rw [hsub0, smul_zero]
            funext w; funext α'; apply Subtype.ext
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply,
              Submodule.coe_sub, Submodule.coe_sum, ZeroMemClass.coe_zero]
            rw [Finset.univ_unique (α := R₀.Idx (T.src g)), Finset.sum_singleton,
              show (default : R₀.Idx (T.src g)) = PUnit.unit from rfl]
            simp_rw [haug_cell0]
            let tP : PathAlg k T.toFreeGradedQuiver := t
            have hgen : R_L.evalEntry (T.src g) w α α' (PathAlg.gen g * tP) =
                ∑ α'' : R_L.Idx (T.tgt g), R_L.matGen g α α'' * R_L.evalEntry (T.tgt g) w α'' α' tP := by
              rw [R_L.evalEntry_mul, Finset.sum_eq_single (T.tgt g)]
              · refine Finset.sum_congr rfl fun α'' _ ↦ by rw [MatrixRep.evalEntry_gen]
              · intro u _ hu
                refine Finset.sum_eq_zero fun γ _ ↦ ?_
                have h0 : R_L.evalEntry (T.src g) u α γ (PathAlg.gen g) = 0 := by
                  simp [PathAlg.gen, PathWord.genWord, MatrixRep.evalEntry_ofWord, Ne.symm hu]
                rw [h0, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hfin : (∑ α'' : R_L.Idx (T.tgt g), a.1 * R_L.matGen g α α'' * R_L.evalEntry (T.tgt g) w α'' α' tP) -
                a.1 * R_L.evalEntry (T.src g) w α α' (PathAlg.gen g * tP) = 0 := by
              rw [hgen, Finset.mul_sum]
              simp_rw [mul_assoc]
              exact sub_self _
            exact hfin }

lemma cellAug_cell0 {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (v : T.V) (α : R_L.Idx v) (a : B_L.A) (t : T.toDGA.A)
    (w : T.V) (α' : R_L.Idx w) :
    ((cellAug R_L).toFun (cell0 (R_L := R_L) (R_R := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))
        v α PUnit.unit a t) w α').1 =
      a * R_L.evalEntry v w α α' t :=
  cellAugLin_cell0 R_L v α a t w α'

lemma cellAug_cell1 {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (g : T.G) (α : R_L.Idx (T.src g)) (a : B_L.A)
    (t : T.toDGA.A) :
    (cellAug R_L).toFun (cell1 (R_L := R_L)
      (R_R := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) g α PUnit.unit a t) = 0 :=
  cellAugLin_cell1 R_L g α a t

/-- **The contracting homotopy of the cell resolution.** `cellAug R_L` has a degree-`0` chain
section `s`, putting `f` into the vertex cells with right factor the vertex idempotent, and a
degree-`-1` homotopy `h` with `d h + h d = 1 - s ∘ cellAug R_L`. On a vertex cell `h` splits the
right factor by `cellDeriv`, and it vanishes on generator cells. -/
theorem exists_cellAug_contraction {T : FreeGradedQuiverDGA k}
    {B_L : DifferentialGradedAlgebra.{u, u} k} (R_L : MatrixRep T B_L) :
    ∃ (s : (rightModOfRep R_L).M →ₗ[k]
        CellCarrier T R_L (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)))
      (h : CellCarrier T R_L (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) →ₗ[k]
        CellCarrier T R_L (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))),
      (∀ f : RepCarrier R_L, s f = ∑ v : T.V, ∑ α : R_L.Idx v,
        cell0 (R_L := R_L) (R_R := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))
          v α PUnit.unit (f v α).1 (T.vertexIdem v).val) ∧
      (∀ (v : T.V) (α : R_L.Idx v) {r : ℤ} {a : B_L.A} (_ : a ∈ B_L.grading r)
        (t : T.toDGA.A),
        h (cell0 (R_L := R_L) (R_R := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))
          v α PUnit.unit a t) =
          - (r.negOnePow : ℤ) • ∑ w : T.V, cellLeftSMul a
            (cellDeriv R_L (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))
              v w α PUnit.unit t)) ∧
      (∀ (g : T.G) (α : R_L.Idx (T.src g)) (a : B_L.A) (t : T.toDGA.A),
        h (cell1 (R_L := R_L) (R_R := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))
          g α PUnit.unit a t) = 0) ∧
      (∀ n y, y ∈ (rightModOfRep R_L).grading n →
        s y ∈ (CellBimodule T R_L
          (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))).rightModule.grading n) ∧
      (∀ y, (CellBimodule T R_L
          (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))).rightModule.d (s y) =
        s ((rightModOfRep R_L).d y)) ∧
      (∀ y, (cellAug R_L).toFun (s y) = y) ∧
      (∀ n x, x ∈ (CellBimodule T R_L
          (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))).rightModule.grading n →
        h x ∈ (CellBimodule T R_L
          (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))).rightModule.grading
            (n - 1)) ∧
      (∀ x, cellTotalD R_L (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) (h x) +
        h (cellTotalD R_L (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) x) =
          x - s ((cellAug R_L).toFun x)) := by
  let R₀ := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)
  let s : (rightModOfRep R_L).M →ₗ[k] CellCarrier T R_L R₀ :=
    { toFun := fun f ↦ ∑ v : T.V, ∑ α : R_L.Idx v,
        cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit (f v α).1 (T.vertexIdem v).val
      map_add' := fun f g ↦ by
        let f' : RepCarrier R_L := f; let g' : RepCarrier R_L := g
        change (∑ v : T.V, ∑ α : R_L.Idx v,
            cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit ((f' v α).1 + (g' v α).1) (T.vertexIdem v).val) =
          (∑ v : T.V, ∑ α : R_L.Idx v,
            cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit (f' v α).1 (T.vertexIdem v).val) +
          (∑ v : T.V, ∑ α : R_L.Idx v,
            cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit (g' v α).1 (T.vertexIdem v).val)
        simp_rw [cell0_add_left, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        let f' : RepCarrier R_L := f
        change (∑ v : T.V, ∑ α : R_L.Idx v,
            cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit (c • (f' v α).1) (T.vertexIdem v).val) =
          c • (∑ v : T.V, ∑ α : R_L.Idx v,
            cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit (f' v α).1 (T.vertexIdem v).val)
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
        exact cell0_smul_left (R_L := R_L) (R_R := R₀) v α PUnit.unit c (f' v α).1 (T.vertexIdem v).val }
  let derivDGA (v w : T.V) (α : R_L.Idx v) : T.toDGA.A →ₗ[k] CellCarrier T R_L R₀ :=
    cellDeriv R_L R₀ v w α PUnit.unit
  let hPair (v : T.V) (α : R_L.Idx v) : B_L.A →ₗ[k] T.toDGA.A →ₗ[k] CellCarrier T R_L R₀ :=
    LinearMap.mk₂ k
      (fun a t ↦ - ∑ w : T.V, cellLeftSMul (dgaSignTwist B_L 1 0 a) (derivDGA v w α t))
      (fun a₁ a₂ t ↦ by simp_rw [map_add, cellLeftSMul_add_left, Finset.sum_add_distrib, neg_add])
      (fun c a t ↦ by
        rw [smul_neg]; congr 1; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, cellLeftSMul_smul_left])
      (fun a t₁ t₂ ↦ by
        rw [← neg_add]; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [map_add, cellLeftSMul_add])
      (fun c a t ↦ by
        rw [smul_neg]; congr 1; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, cellLeftSMul_smul_right])
  let h : CellCarrier T R_L R₀ →ₗ[k] CellCarrier T R_L R₀ :=
    cellLift R_L R₀ (fun v α _ ↦ hPair v α) (fun _ _ _ ↦ 0)
  have hh_cell0 : ∀ (v : T.V) (α : R_L.Idx v) {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r)
      (t : T.toDGA.A),
      h (cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit a t) =
        - (r.negOnePow : ℤ) • ∑ w : T.V, cellLeftSMul a (derivDGA v w α t) := fun v α {r a} ha t ↦ by
    unfold h; rw [cellLift_cell0]
    let tP : PathAlg k T.toFreeGradedQuiver := t
    simp only [hPair, LinearMap.mk₂_apply]
    have hap : a * (R_L.idem α).val ∈ B_L.grading r := by
      simpa using SetLike.mul_mem_graded ha (R_L.idem α).mem_zero
    rw [dgaSignTwist_of_mem 1 0 r hap, mul_one, add_zero, neg_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [cellLeftSMul_zsmul_left, cellLeftSMul_mul]
    congr 2
    refine (cellDeriv_idem_left R_L R₀ v w α PUnit.unit (PathAlg.e v * tP)).trans ?_
    suffices hstep : ∀ x : PathAlg k T.toFreeGradedQuiver,
        cellDeriv R_L R₀ v w α PUnit.unit (PathAlg.e v * x) =
          cellDeriv R_L R₀ v w α PUnit.unit x from hstep tP
    intro x
    induction x using PathAlg.induction_word with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
    | smul c x hx => rw [mul_smul_comm, map_smul, map_smul, hx]
    | ofWord wd =>
      rcases wd with ⟨u, v', p⟩
      by_cases hu : u = v
      · subst hu; simp [PathAlg.e_mul_ofWord]
      · simp [PathAlg.e_mul_ofWord, hu, Ne.symm hu, cellDeriv, PathAlg.liftWord_ofWord]
  have hh_cell1 : ∀ (g : T.G) (α : R_L.Idx (T.src g)) (a : B_L.A) (t : T.toDGA.A),
      h (cell1 (R_L := R_L) (R_R := R₀) g α PUnit.unit a t) = 0 := fun g α a t ↦ by
    simp [h, cellLift_cell1]
  refine ⟨s, h, fun _ ↦ rfl, hh_cell0, hh_cell1, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f hf i
    let f' : RepCarrier R_L := f
    change (∑ v : T.V, ∑ α : R_L.Idx v,
        cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit (f' v α).1 (T.vertexIdem v).val) i ∈
      (cellPiece T R_L R₀ i).grading n
    rw [Finset.sum_apply]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    rw [Finset.sum_apply]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    exact cell0_mem R_L R₀ v α PUnit.unit (hf v α) (T.vertexIdem v).mem_zero (by omega) i
  · intro f
    let f' : RepCarrier R_L := f
    change cellTotalD R_L R₀ (s f') = s ((rightModOfRep R_L).d f')
    dsimp only [s, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hstep : ∀ a : B_L.A,
        cellTotalD R_L R₀ (cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit a (T.vertexIdem v).val) =
          cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit (B_L.d a) (T.vertexIdem v).val := fun a ↦ by
      induction a using DirectSum.Decomposition.inductionOn B_L.grading with
      | zero => simp
      | add a₁ a₂ h₁ h₂ => rw [cell0_add_left, map_add, h₁, h₂, map_add, cell0_add_left]
      | @homogeneous r a =>
        simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0, add_zero,
          cellDiagD_cell0 R_L R₀ v α PUnit.unit a.2 (T.vertexIdem v).val, (T.vertexIdem v).d_eq_zero,
          cell0_zero_right, smul_zero, add_zero]
    exact hstep (f' v α).1
  · intro f
    let f' : RepCarrier R_L := f
    let augC : CellCarrier T R_L R₀ →ₗ[k] RepCarrier R_L := (cellAug R_L).toFun
    funext w; funext α'; apply Subtype.ext
    show (augC (∑ v : T.V, ∑ α : R_L.Idx v, cell0 v α PUnit.unit (f' v α).1 (T.vertexIdem v).val) w α').1 =
      (f' w α').1
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum, Finset.sum_eq_single w]
    · rw [map_sum, Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum, Finset.sum_eq_single α']
      · rw [show (augC (cell0 w α' PUnit.unit (f' w α').1 (T.vertexIdem w).val) w α').1 =
            (f' w α').1 * R_L.evalEntry w w α' α' (T.vertexIdem w).val from cellAug_cell0 R_L w α' _ _ w α']
        simp only [FreeGradedQuiverDGA.vertexIdem, MatrixRep.evalEntry_e, ↓reduceIte]
        exact (f' w α').2
      · intro α _ hα
        rw [show (augC (cell0 w α PUnit.unit (f' w α).1 (T.vertexIdem w).val) w α').1 =
            (f' w α).1 * R_L.evalEntry w w α α' (T.vertexIdem w).val from cellAug_cell0 R_L w α _ _ w α']
        simp [FreeGradedQuiverDGA.vertexIdem, hα]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      rw [map_sum, Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [show (augC (cell0 v α PUnit.unit (f' v α).1 (T.vertexIdem v).val) w α').1 =
          (f' v α).1 * R_L.evalEntry v w α α' (T.vertexIdem v).val from cellAug_cell0 R_L v α _ _ w α']
      have h0 : R_L.evalEntry v w α α' (PathAlg.e v) = 0 := by
        simp [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, hv]
      rw [show (T.vertexIdem v).val = PathAlg.e v from rfl, h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro n z hz i
    let z' : CellCarrier T R_L R₀ := z
    let V := ((cellPiece T R_L R₀ i).grading (n - 1)).comap
      (LinearMap.proj i : CellCarrier T R_L R₀ →ₗ[k] _)
    change h z' ∈ V
    apply cellLift_mem _ _ _ _ _ _ _ hz
    · intro v α β r s a t ha ht hrs
      simp only [V, Submodule.mem_comap, LinearMap.proj_apply, hPair, LinearMap.mk₂_apply,
        Pi.neg_apply, Finset.sum_apply]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun w _ ↦ ?_)
      have hmem := cellLeftSMul_mem R_L R₀ (dgaSignTwist_mem 1 0 r ha) _
        (cellDeriv_mem R_L R₀ v w α PUnit.unit ht).1 i
      rw [show r + (s - 1) = n - 1 by omega] at hmem
      exact hmem
    · intros; exact V.zero_mem
  · intro z
    let z' : CellCarrier T R_L R₀ := z
    let augC : CellCarrier T R_L R₀ →ₗ[k] RepCarrier R_L := (cellAug R_L).toFun
    let sC : RepCarrier R_L →ₗ[k] CellCarrier T R_L R₀ := s
    show cellTotalD R_L R₀ (h z') + h (cellTotalD R_L R₀ z') = z' - sC (augC z')
    induction z' using cellCarrier_induction with
    | h0 => simp
    | hadd z w hz hw => simp only [map_add]; rw [add_add_add_comm, hz, hw]; abel
    | hc0 v α β a t =>
      cases β
      induction a using DirectSum.Decomposition.inductionOn B_L.grading with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        simp only [cell0_add_left, map_add]
        rw [add_add_add_comm, h₁, h₂]; abel
      | @homogeneous r a =>
        induction t using DirectSum.Decomposition.inductionOn T.toDGA.grading with
        | zero => simp
        | add t₁ t₂ h₁ h₂ =>
          simp only [cell0_add_right, map_add]
          rw [add_add_add_comm, h₁, h₂]; abel
        | @homogeneous n t =>
          have hdt_eq : cellTotalD R_L R₀ (cell0 v α PUnit.unit a.1 t.1) =
              cell0 v α PUnit.unit (B_L.d a.1) t.1 + (r.negOnePow : ℤ) • cell0 v α PUnit.unit a.1 (T.toDGA.d t.1) := by
            simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0, add_zero,
              cellDiagD_cell0 R_L R₀ v α PUnit.unit a.2 t.1]
          have hr1 : ((r + 1).negOnePow : ℤ) = - (r.negOnePow : ℤ) := by
            rw [Int.negOnePow_succ, Units.val_neg]
          have hsq : (r.negOnePow : ℤ) * (r.negOnePow : ℤ) = 1 := by
            rw [← Units.val_mul, Int.units_mul_self]; rfl
          rw [hdt_eq, map_add, map_zsmul, hh_cell0 v α a.2 t.1, hh_cell0 v α (B_L.d_mem r a.1 a.2) t.1,
            hh_cell0 v α a.2 (T.toDGA.d t.1), map_zsmul, map_sum]
          let evalDGA (u z : T.V) (γ : R_L.Idx u) (γ' : R_L.Idx z) : T.toDGA.A →ₗ[k] B_L.A :=
            R_L.evalEntry u z γ γ'
          have hterm : ∀ w : T.V,
              cellTotalD R_L R₀ (cellLeftSMul a.1 (derivDGA v w α t.1)) =
                cellLeftSMul (B_L.d a.1) (derivDGA v w α t.1) -
                (r.negOnePow : ℤ) • cellLeftSMul a.1 (derivDGA v w α (T.toDGA.d t.1)) +
                (r.negOnePow : ℤ) •
                  ((∑ α' : R_L.Idx w, cell0 w α' PUnit.unit (a.1 * evalDGA v w α α' t.1) (T.vertexIdem w).val) -
                   cell0 v α PUnit.unit a.1 (t.1 * (T.vertexIdem w).val)) := fun w ↦ by
            let tP : PathAlg k T.toFreeGradedQuiver := t.1
            change (cellDiagD R_L R₀ + cellTwist R_L R₀) _ + cellPhi R_L R₀ _ = _
            have hdiag := cellDiagD_leftLeibniz R_L R₀ a.2 (derivDGA v w α t.1)
              (cellDeriv_mem R_L R₀ v w α PUnit.unit t.2).1
            rw [LinearMap.add_apply, hdiag,
              cellTwist_leftSMul R_L R₀ a.2, add_assoc (cellLeftSMul (B_L.d a.1) _),
              ← smul_add, ← cellLeftSMul_add]
            have hint := cellIntD_cellDeriv R_L R₀ v w α PUnit.unit tP
            rw [LinearMap.add_apply] at hint
            rw [show (cellDiagD R_L R₀ (derivDGA v w α t.1) + cellTwist R_L R₀ (derivDGA v w α t.1)) =
                - derivDGA v w α (T.toDGA.d t.1) from hint,
              cellLeftSMul_neg, smul_neg, ← sub_eq_add_neg]
            congr 1
            rw [cellPhi_leftSMul R_L R₀ a.2,
              show cellPhi R_L R₀ (derivDGA v w α t.1) = _ from cellPhi_cellDeriv R_L R₀ v w α PUnit.unit tP]
            congr 1
            rw [cellLeftSMul_sub, cellLeftSMul_sum, cellLeftSMul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun α' _ ↦ ?_
              rw [cellLeftSMul_cell0]; rfl
            · rw [Finset.univ_unique (α := R₀.Idx v), Finset.sum_singleton, cellLeftSMul_cell0, cell0_idem_left]
              have heval : R₀.evalEntry v w PUnit.unit PUnit.unit tP = (T.vertexIdem v).val * t.1 * (T.vertexIdem w).val :=
                MatrixRep.ofHom_evalEntry_eq_corner T (DifferentialGradedAlgebra.idHom T.toDGA) v w tP
              rw [show R₀.evalEntry v w PUnit.unit PUnit.unit tP = (T.vertexIdem v).val * (t.1 * (T.vertexIdem w).val) by
                rw [← mul_assoc]; exact heval]
              exact cell0_idem_right (R_L := R_L) (R_R := R₀) v α PUnit.unit a.1 (t.1 * (T.vertexIdem w).val)
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
          rw [Finset.sum_sub_distrib]
          have hsaug : sC (augC (cell0 v α PUnit.unit a.1 t.1)) =
              ∑ w : T.V, ∑ α' : R_L.Idx w,
                cell0 w α' PUnit.unit (a.1 * evalDGA v w α α' t.1) (T.vertexIdem w).val := by
            dsimp only [sC, s, LinearMap.coe_mk, AddHom.coe_mk]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
            rw [show (augC (cell0 v α PUnit.unit a.1 t.1) w α').1 = a.1 * evalDGA v w α α' t.1 from
              cellAug_cell0 R_L v α a.1 t.1 w α']
          have hsum_t : (∑ w : T.V, cell0 (R_L := R_L) (R_R := R₀) v α PUnit.unit a.1 (t.1 * (T.vertexIdem w).val)) =
              cell0 v α PUnit.unit a.1 t.1 := by
            have hsum_e : (∑ w : T.V, (T.vertexIdem w).val) = 1 := PathAlg.sum_e
            rw [← cell0_sum_right, ← Finset.mul_sum, hsum_e, mul_one]
          rw [hsaug, hsum_t, hr1]
          simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, neg_mul,
            neg_neg, hsq, one_smul]
          abel
    | hc1 g α β a t =>
      cases β
      rw [hh_cell1, map_zero, zero_add, show augC (cell1 g α PUnit.unit a t) = 0 from cellAug_cell1 R_L g α a t,
        map_zero, sub_zero]
      induction a using DirectSum.Decomposition.inductionOn B_L.grading with
      | zero => simp
      | add a₁ a₂ h₁ h₂ => simp [cell1_add_left, map_add, h₁, h₂]
      | @homogeneous r a =>
        simp only [cellTotalD, LinearMap.add_apply, cellDiagD_cell1 R_L R₀ g α PUnit.unit a.2 t,
          cellTwist_cell1 R_L R₀ g α PUnit.unit a.2 t, cellPhi_cell1 R_L R₀ g α PUnit.unit a.2 t,
          map_add, map_zsmul, map_sub, map_sum, hh_cell1, smul_zero, add_zero]
        have htw0 : h (cellLeftSMul (a.1 * (R_L.idem α).val)
            (MulOpposite.op ((R₀.idem (v := T.tgt g) PUnit.unit).val * t) •
              cellDeriv R_L R₀ (T.src g) (T.tgt g) α PUnit.unit (T.dGen g))) = 0 := by
          exact cellLift_zero_deriv (R_L := R_L) (R_R := R₀)
            (fun v α _ ↦ hPair v α) _ _ α PUnit.unit _ _ (T.dGen_deg g)
        rw [htw0, smul_zero, zero_add, zero_add, Finset.univ_unique (α := R₀.Idx (T.src g)),
          Finset.sum_singleton, show (default : R₀.Idx (T.src g)) = PUnit.unit from rfl]
        have h1 : ∀ α' : R_L.Idx (T.tgt g),
            h (cell0 (T.tgt g) α' PUnit.unit (a.1 * R_L.matGen g α α') t) =
              - ((r + T.deg g).negOnePow : ℤ) • ∑ w : T.V,
                cellLeftSMul (a.1 * R_L.matGen g α α') (derivDGA (T.tgt g) w α' t) :=
          fun α' ↦ hh_cell0 (T.tgt g) α' (SetLike.mul_mem_graded a.2 (R_L.matGen_mem g α α')) t
        have h2 : h (cell0 (T.src g) α PUnit.unit a.1 (R₀.matGen g PUnit.unit PUnit.unit * t)) =
            - (r.negOnePow : ℤ) • ∑ w : T.V,
              cellLeftSMul a.1 (derivDGA (T.src g) w α (R₀.matGen g PUnit.unit PUnit.unit * t)) :=
          hh_cell0 (T.src g) α a.2 (R₀.matGen g PUnit.unit PUnit.unit * t)
        simp_rw [h1, h2]
        have hmul_deriv : ∀ w : T.V,
            derivDGA (T.src g) w α (R₀.matGen g PUnit.unit PUnit.unit * t) =
              cell1 g α PUnit.unit (R_L.idem α).val ((T.vertexIdem (T.tgt g)).val * t * (T.vertexIdem w).val) +
              ((T.deg g).negOnePow : ℤ) • ∑ α' : R_L.Idx (T.tgt g),
                cellLeftSMul (R_L.matGen g α α') (derivDGA (T.tgt g) w α' t) := fun w ↦ by
          let tP : PathAlg k T.toFreeGradedQuiver := t
          have hP : cellDeriv R_L R₀ (T.src g) w α PUnit.unit (PathAlg.gen g * tP) =
              cell1 g α PUnit.unit (R_L.idem α).val ((T.vertexIdem (T.tgt g)).val * t * (T.vertexIdem w).val) +
              ((T.deg g).negOnePow : ℤ) • ∑ α' : R_L.Idx (T.tgt g),
                cellLeftSMul (R_L.matGen g α α') (cellDeriv R_L R₀ (T.tgt g) w α' PUnit.unit tP) := by
            rw [cellDeriv_mul R_L R₀ (T.src g) w α PUnit.unit (PathAlg.gen_mem_grading g)]
            congr 1
            · rw [Finset.sum_eq_single (T.tgt g)]
              · rw [Finset.univ_unique (α := R₀.Idx (T.tgt g)), Finset.sum_singleton,
                  show (default : R₀.Idx (T.tgt g)) = PUnit.unit from rfl]
                have hdg : cellDeriv R_L R₀ (T.src g) (T.tgt g) α PUnit.unit (PathAlg.gen g) =
                    cell1 g α PUnit.unit (R_L.idem α).val (T.vertexIdem (T.tgt g)).val :=
                  cellDeriv_gen R_L R₀ g α PUnit.unit
                rw [hdg, cellRightSMul_cell1]
                have hev : R₀.evalEntry (T.tgt g) w PUnit.unit PUnit.unit tP =
                    (T.vertexIdem (T.tgt g)).val * t * (T.vertexIdem w).val :=
                  MatrixRep.ofHom_evalEntry_eq_corner T (DifferentialGradedAlgebra.idHom T.toDGA) (T.tgt g) w tP
                rw [hev, ← mul_assoc, ← mul_assoc, (T.vertexIdem (T.tgt g)).idem]
              · intro u _ hu
                refine Finset.sum_eq_zero fun γ _ ↦ ?_
                have h0 : cellDeriv R_L R₀ (T.src g) u α γ (PathAlg.gen g) = 0 := by
                  simp [PathAlg.gen, PathWord.genWord, cellDeriv, PathAlg.liftWord_ofWord, Ne.symm hu]
                rw [h0, smul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · congr 1
              rw [Finset.sum_eq_single (T.tgt g)]
              · refine Finset.sum_congr rfl fun α' _ ↦ by rw [MatrixRep.evalEntry_gen]
              · intro u _ hu
                refine Finset.sum_eq_zero fun γ _ ↦ ?_
                have h0 : R_L.evalEntry (T.src g) u α γ (PathAlg.gen g) = 0 := by
                  simp [PathAlg.gen, PathWord.genWord, MatrixRep.evalEntry_ofWord, Ne.symm hu]
                rw [h0, cellLeftSMul_zero_left]
              · intro h; exact absurd (Finset.mem_univ _) h
          exact hP
        simp_rw [hmul_deriv, cellLeftSMul_add, cellLeftSMul_zsmul_right, cellLeftSMul_sum,
          ← cellLeftSMul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
        have hsum_c1 : (∑ w : T.V, cellLeftSMul a.1 (cell1 (R_L := R_L) (R_R := R₀) g α PUnit.unit
              (R_L.idem α).val ((T.vertexIdem (T.tgt g)).val * t * (T.vertexIdem w).val))) =
            cell1 g α PUnit.unit a.1 t := by
          have hstep : ∀ w : T.V, cellLeftSMul a.1 (cell1 (R_L := R_L) (R_R := R₀) g α PUnit.unit
                (R_L.idem α).val ((T.vertexIdem (T.tgt g)).val * t * (T.vertexIdem w).val)) =
              cell1 g α PUnit.unit a.1 ((T.vertexIdem (T.tgt g)).val * t * (T.vertexIdem w).val) := fun w ↦ by
            rw [cellLeftSMul_cell1]
            funext j; by_cases hj : j = Sum.inr ⟨g, α, PUnit.unit⟩
            · subst hj; rw [cell1_apply_eq, cell1_apply_eq]; apply Subtype.ext
              change bcTmul ((a.1 * (R_L.idem α).val) * (R_L.idem α).val) _ = bcTmul (a.1 * (R_L.idem α).val) _
              rw [mul_assoc, (R_L.idem α).idem]
            · rw [cell1_apply_ne _ _ _ _ _ hj, cell1_apply_ne _ _ _ _ _ hj]
          simp_rw [hstep]
          have hsum_e : (∑ w : T.V, (T.vertexIdem w).val) = 1 := PathAlg.sum_e
          rw [← cell1_sum_right, ← Finset.mul_sum, hsum_e, mul_one]
          funext j; by_cases hj : j = Sum.inr ⟨g, α, PUnit.unit⟩
          · subst hj; rw [cell1_apply_eq, cell1_apply_eq]; apply Subtype.ext
            change bcTmul _ ((T.vertexIdem (T.tgt g)).val * ((T.vertexIdem (T.tgt g)).val * t)) =
              bcTmul _ ((T.vertexIdem (T.tgt g)).val * t)
            rw [← mul_assoc, (T.vertexIdem (T.tgt g)).idem]
          · rw [cell1_apply_ne _ _ _ _ _ hj, cell1_apply_ne _ _ _ _ _ hj]
        rw [hsum_c1]
        have hcomm_sum : (∑ w : T.V, ∑ α' : R_L.Idx (T.tgt g),
              cellLeftSMul (a.1 * R_L.matGen g α α') (derivDGA (T.tgt g) w α' t)) =
            ∑ α' : R_L.Idx (T.tgt g), ∑ w : T.V,
              cellLeftSMul (a.1 * R_L.matGen g α α') (derivDGA (T.tgt g) w α' t) :=
          Finset.sum_comm
        rw [hcomm_sum]
        have hsq : (r.negOnePow : ℤ) * (r.negOnePow : ℤ) = 1 := by
          rw [← Units.val_mul, Int.units_mul_self]; rfl
        have hadd_pow : ((r + T.deg g).negOnePow : ℤ) = (r.negOnePow : ℤ) * ((T.deg g).negOnePow : ℤ) := by
          rw [Int.negOnePow_add, Units.val_mul]
        rw [hadd_pow]
        simp only [smul_sub, smul_neg, smul_add, neg_smul, smul_smul, ← mul_assoc,
          neg_mul, hsq, one_mul, one_smul]
        abel

/-- **Exactness of the cell resolution:** `cellAug R_L` is a quasi-isomorphism via explicit
contracting homotopy on `GPath`. -/
theorem quasiIso_cellAug {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) :
    QuasiIso ((forgetToCochainComplex T.toDGA).map (cellAug R_L)) := by
  obtain ⟨s, h, -, -, -, hs_gr, hs_d, hfs, hh_gr, hh_eq⟩ := exists_cellAug_contraction R_L
  exact quasiIso_of_chainHomotopyEquiv (cellAug R_L) s hs_gr hs_d hfs h hh_gr hh_eq

/-- The explicit diagonal augmentation `DiagRes T ⟶ T` as right dg `T`-modules. -/
def diagAug (T : FreeGradedQuiverDGA k) :
    (DiagRes T).rightModule ⟶ regularModule T.toDGA :=
  cellAug (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)) ≫
    (rightModOfHomIdIso T).hom

/-- `diagAug T : DiagRes T ⟶ T` is a quasi-isomorphism. -/
theorem quasiIso_diagAug (T : FreeGradedQuiverDGA k) :
    QuasiIso ((forgetToCochainComplex T.toDGA).map (diagAug T)) := by
  unfold diagAug
  rw [Functor.map_comp]
  have : QuasiIso ((forgetToCochainComplex T.toDGA).map
      (cellAug (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)))) :=
    quasiIso_cellAug _
  have : IsIso ((forgetToCochainComplex T.toDGA).map (rightModOfHomIdIso T).hom) := inferInstance
  exact (quasiIso_iff_comp_right _ _).mpr inferInstance

end GorensteinSymmetry.Part23
