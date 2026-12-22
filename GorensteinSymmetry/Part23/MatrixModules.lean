module

public import GorensteinSymmetry.Part23.DiagonalAugmentation

/-! # Matrix substitution and its adjunction -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

section DGMatrixSubstSection

variable {k : Type u} [Field k]

/-! #### 4A. `DGMatrixSubst`, `P_T`, and `P_T_dual` -/

/-- Copy indices at vertex `v` for a vertex multiplicity matrix `mult : T.V → T.V → ℕ`:
pairs `(i, c)` with `i : T.V` and `c : Fin (mult v i)`. -/
abbrev CopyIdx (T : FreeGradedQuiverDGA k) (mult : T.V → T.V → ℕ) (v : T.V) : Type :=
  Σ i : T.V, Fin (mult v i)

/-- A differential graded matrix substitution on a free graded quiver DGA `T`:
a vertex multiplicity table `mult v i` and homogeneous corner elements
`substGen g α β ∈ e_{α.1} T e_{β.1}` of degree `T.deg g` satisfying the matrix differential
equation `d(substGen g α β) = evalMatrixAlg (T.dGen g)_{α, β}`. -/
structure DGMatrixSubst (T : FreeGradedQuiverDGA k) where
  mult : T.V → T.V → ℕ
  substGen : ∀ g : T.G,
    CopyIdx T mult (T.src g) → CopyIdx T mult (T.tgt g) → PathAlg k T.toFreeGradedQuiver
  substGen_corner : ∀ g α β, substGen g α β ∈ PathAlg.corner α.1 β.1
  substGen_deg : ∀ g α β, substGen g α β ∈ PathAlg.grading (T.deg g)
  substGen_d : ∀ g α β,
    PathAlg.gradedLeibnizExtend T.dGen (substGen g α β) =
      evalMatrixAlg (CopyIdx T mult) (fun {_} α ↦ PathAlg.e α.1) substGen
        (T.src g) (T.tgt g) α β (T.dGen g)

namespace DGMatrixSubst

variable {T : FreeGradedQuiverDGA k}

/-- View `S : DGMatrixSubst T` as a `MatrixRep T T.toDGA`. -/
@[reducible] def toMatrixRep (S : DGMatrixSubst T) : MatrixRep T T.toDGA where
  Idx := CopyIdx T S.mult
  fintypeIdx _ := inferInstance
  decEqIdx _ := inferInstance
  idem {_} α := T.vertexIdem α.1
  matGen := S.substGen
  matGen_idem_left g α β := PathAlg.e_mul_of_mem_corner (S.substGen_corner g α β)
  matGen_idem_right g α β := PathAlg.mul_e_of_mem_corner (S.substGen_corner g α β)
  matGen_mem g α β := S.substGen_deg g α β
  matGen_d g α β := S.substGen_d g α β

/-- The `(T, T)`-bimodule `P_T` attached to a DG matrix substitution `S`, finitely generated
projective on the left: `P_T e_v = ⨁_{α : CopyIdx v} T e_{α.1}` with right `T`-action via `S`. -/
def P_T (S : DGMatrixSubst T) : DifferentialGraded.Bimodule T.toDGA T.toDGA :=
  repBimodule S.toMatrixRep

/-- Basis element of `S.P_T` at `(v, α)` with entry `e_{α.1}`. -/
def basisElemP_T (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    RepCarrier S.toMatrixRep :=
  fun w β ↦
    if h : w = v then
      if (h ▸ β : CopyIdx T S.mult v) = α then
        ⟨(T.vertexIdem β.1).val, (T.vertexIdem β.1).idem⟩
      else 0
    else 0

lemma basisElemP_T_apply_self (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    (S.basisElemP_T v α v α).1 = (T.vertexIdem α.1).val := by
  simp [basisElemP_T]

lemma basisElemP_T_apply_ne (S : DGMatrixSubst T) {v w : T.V} {α : CopyIdx T S.mult v}
    {β : CopyIdx T S.mult w} (hne : (⟨w, β⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, α⟩) :
    S.basisElemP_T v α w β = 0 := by
  dsimp only [basisElemP_T]
  split_ifs with h hα
  · subst h; subst hα; exact absurd rfl hne
  · rfl
  · rfl

lemma basisElemP_T_mem_zero (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    S.basisElemP_T v α ∈ S.P_T.rightModule.grading 0 := by
  intro w β
  dsimp only [basisElemP_T]
  split_ifs
  · exact (T.vertexIdem β.1).mem_zero
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

lemma basisElemP_T_d (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    S.P_T.rightModule.d (S.basisElemP_T v α) = 0 := by
  funext w; funext β; apply Subtype.ext
  change T.toDGA.d (S.basisElemP_T v α w β).1 = 0
  dsimp only [basisElemP_T]
  split_ifs
  · exact (T.vertexIdem β.1).d_eq_zero
  · exact map_zero T.toDGA.d
  · exact map_zero T.toDGA.d

/-- The right-ideal submodule `e_i T ⊆ T` used as a summand of the dual bimodule `P_T^∨`. -/
def rightIdemSubmodule (T : FreeGradedQuiverDGA k) (i : T.V) : Submodule k T.toDGA.A where
  carrier := { t : T.toDGA.A | (T.vertexIdem i).val * t = t }
  add_mem' {x y} hx hy := by show (T.vertexIdem i).val * (x + y) = x + y; rw [mul_add, hx, hy]
  zero_mem' := mul_zero _
  smul_mem' c {x} hx := by show (T.vertexIdem i).val * (c • x) = c • x; rw [mul_smul_comm, hx]

/-- Underlying `k`-module of the left-dual bimodule `P_T^∨`:
`e_v P_T^∨ = ⨁_{α : CopyIdx v} e_{α.1} T`. -/
abbrev DualCarrier (S : DGMatrixSubst T) : Type u :=
  (v : T.V) → (α : CopyIdx T S.mult v) → rightIdemSubmodule T α.1

/-- Degree-`n` submodule of `DualCarrier S`. -/
def dualGrading (S : DGMatrixSubst T) (n : ℤ) : Submodule k (DualCarrier S) where
  carrier := { y | ∀ v α, (y v α).1 ∈ T.toDGA.grading n }
  add_mem' {_ _} hx hy v α := Submodule.add_mem _ (hx v α) (hy v α)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c {_} hx v α := Submodule.smul_mem _ c (hx v α)

/-- `DirectSum.Decomposition` of `DualCarrier S` by `dualGrading S`. -/
@[instance_reducible]
def dualDecomposition (S : DGMatrixSubst T) : DirectSum.Decomposition (dualGrading S) :=
  Grading.finitePi (fun v ↦ Grading.pointwise (fun α : CopyIdx T S.mult v ↦
      fun n ↦ (T.toDGA.grading n).comap (rightIdemSubmodule T α.1).subtype))
    (fun v ↦ Grading.finitePi _ fun α ↦ by
      let e := T.vertexIdem α.1
      refine Grading.summand T.toDGA.grading (rightIdemSubmodule T α.1) (LinearMap.mulLeft k e.val)
        ?_ (fun _ hx ↦ hx) ?_
      · intro x
        change e.val * (e.val * x) = e.val * x
        rw [← mul_assoc, e.idem]
      · intro n x hx
        simpa using SetLike.mul_mem_graded e.mem_zero hx)

lemma dual_d_mem_idem {i : T.V} (t : rightIdemSubmodule T i) :
    (T.vertexIdem i).val * T.toDGA.d t.1 = T.toDGA.d t.1 := by
  have h1 : ∀ a : T.toDGA.A, (T.vertexIdem i).val * T.toDGA.d a =
      T.toDGA.d ((T.vertexIdem i).val * a) := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn T.toDGA.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    | @homogeneous n a =>
      have hl := T.toDGA.leibniz 0 n (T.vertexIdem i).val a.1 (T.vertexIdem i).mem_zero a.2
      rw [(T.vertexIdem i).d_eq_zero, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
        one_smul] at hl
      exact hl.symm
  rw [h1, t.2]

/-- Right `T.toDGA.Aᵐᵒᵖ`-module structure on `DualCarrier S`. -/
@[instance_reducible]
def dualRightModule (S : DGMatrixSubst T) : Module T.toDGA.Aᵐᵒᵖ (DualCarrier S) where
  smul x y v α :=
    ⟨(y v α).1 * x.unop, by
      show (T.vertexIdem α.1).val * ((y v α).1 * x.unop) = (y v α).1 * x.unop
      rw [← mul_assoc, (y v α).2]⟩
  one_smul y := funext fun v ↦ funext fun α ↦ Subtype.ext (mul_one _)
  mul_smul x z y := funext fun v ↦ funext fun α ↦ Subtype.ext (mul_assoc _ _ _).symm
  smul_zero x := funext fun v ↦ funext fun α ↦ Subtype.ext (zero_mul _)
  smul_add x y₁ y₂ := funext fun v ↦ funext fun α ↦ Subtype.ext (add_mul _ _ _)
  add_smul x z y := funext fun v ↦ funext fun α ↦ Subtype.ext (mul_add _ _ _)
  zero_smul y := funext fun v ↦ funext fun α ↦ Subtype.ext (mul_zero _)

/-- Right dg `T`-module underlying `P_T^∨`: direct sum of `e_{α.1} T`. -/
def dualRightMod (S : DGMatrixSubst T) : DifferentialGradedModule.{u, u, u} T.toDGA where
  M := DualCarrier S
  addCommGroup := inferInstance
  module := inferInstance
  rmodule := S.dualRightModule
  isScalarTower := @IsScalarTower.mk k T.toDGA.Aᵐᵒᵖ (DualCarrier S) _ S.dualRightModule.toSMul _
    fun c _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (mul_smul_comm c _ _)
  grading := dualGrading S
  decomposition := dualDecomposition S
  smul_mem _ _ _ _ hy hx v α := SetLike.mul_mem_graded (hy v α) hx
  d :=
    { toFun := fun y v α ↦ ⟨T.toDGA.d (y v α).1, dual_d_mem_idem (y v α)⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (map_add T.toDGA.d _ _)
      map_smul' := fun c _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (map_smul T.toDGA.d c _) }
  d_mem n y hy v α := T.toDGA.d_mem n (y v α).1 (hy v α)
  d_comp_d := LinearMap.ext fun y ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <|
    LinearMap.congr_fun T.toDGA.d_comp_d (y v α).1
  leibniz p q y x hy hx := funext fun v ↦ funext fun α ↦ Subtype.ext <|
    T.toDGA.leibniz p q (y v α).1 x (hy v α) hx

/-- Left `T`-action on `DualCarrier S` via the matrix representation `S.toMatrixRep`. -/
def dualLeftAction (S : DGMatrixSubst T) (x : T.toDGA.A) (y : DualCarrier S) : DualCarrier S :=
  fun u α ↦
    let xP : PathAlg k T.toFreeGradedQuiver := x
    ⟨∑ v : T.V, ∑ β : CopyIdx T S.mult v,
        S.toMatrixRep.evalEntry u v α β xP * (y v β).1,
     by
      show (T.vertexIdem α.1).val * (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
          S.toMatrixRep.evalEntry u v α β xP * (y v β).1) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← mul_assoc]
      exact congrArg (· * (y v β).1) (S.toMatrixRep.evalEntry_idem_left u v α β xP)⟩

private lemma evalEntry_one_eq (S : DGMatrixSubst T) (u v : T.V)
    (α : CopyIdx T S.mult u) (β : CopyIdx T S.mult v) :
    S.toMatrixRep.evalEntry u v α β 1 =
      if h : u = v then if (h ▸ α : CopyIdx T S.mult v) = β then (T.vertexIdem β.1).val else 0 else 0 := by
  have h1 : (1 : PathAlg k T.toFreeGradedQuiver) = ∑ w : T.V, PathAlg.e w := PathAlg.sum_e.symm
  rw [h1, map_sum, Finset.sum_eq_single u]
  · rcases eq_or_ne u v with rfl | h
    · simp only [↓reduceDIte, MatrixRep.evalEntry_e]
      split_ifs with hα
      · subst hα; rfl
      · rfl
    · simp only [h, PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, ↓reduceDIte]
  · intro w _ hw
    rw [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord]
    simp [hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Left `T.toDGA.A`-module structure on `DualCarrier S`. -/
@[instance_reducible]
def dualLeftModule (S : DGMatrixSubst T) : Module T.toDGA.A (DualCarrier S) where
  smul := S.dualLeftAction
  one_smul y := funext fun u ↦ funext fun α ↦ Subtype.ext <| by
    show (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
        S.toMatrixRep.evalEntry u v α β 1 * (y v β).1) = (y u α).1
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single α]
      · rw [S.evalEntry_one_eq]; simp only [↓reduceDIte, ↓reduceIte]; exact (y u α).2
      · intro β _ hβ
        rw [S.evalEntry_one_eq]; simp [Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [S.evalEntry_one_eq]; simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_smul x z y := funext fun u ↦ funext fun α ↦ Subtype.ext <| by
    let xP : PathAlg k T.toFreeGradedQuiver := x
    let zP : PathAlg k T.toFreeGradedQuiver := z
    show (∑ w : T.V, ∑ γ : CopyIdx T S.mult w,
        S.toMatrixRep.evalEntry u w α γ (xP * zP) * (y w γ).1) =
      ∑ v : T.V, ∑ β : CopyIdx T S.mult v,
        S.toMatrixRep.evalEntry u v α β xP *
          (∑ w : T.V, ∑ γ : CopyIdx T S.mult w, S.toMatrixRep.evalEntry v w β γ zP * (y w γ).1)
    simp_rw [S.toMatrixRep.evalEntry_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    trans (∑ w : T.V, ∑ v : T.V, ∑ γ : CopyIdx T S.mult w, ∑ β : CopyIdx T S.mult v,
        S.toMatrixRep.evalEntry u v α β xP * (S.toMatrixRep.evalEntry v w β γ zP * (y w γ).1))
    · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      trans (∑ w : T.V, ∑ β : CopyIdx T S.mult v, ∑ γ : CopyIdx T S.mult w,
          S.toMatrixRep.evalEntry u v α β xP * (S.toMatrixRep.evalEntry v w β γ zP * (y w γ).1))
      · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
  smul_zero x := funext fun u ↦ funext fun α ↦ Subtype.ext <| by
    show (∑ v : T.V, ∑ β : CopyIdx T S.mult v, _ * (0 : T.toDGA.A)) = 0
    simp
  smul_add x y₁ y₂ := funext fun u ↦ funext fun α ↦ Subtype.ext <| by
    show (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
        S.toMatrixRep.evalEntry u v α β x * ((y₁ v β).1 + (y₂ v β).1)) =
      (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β x * (y₁ v β).1) +
      (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β x * (y₂ v β).1)
    simp_rw [mul_add, Finset.sum_add_distrib]
  add_smul x z y := funext fun u ↦ funext fun α ↦ Subtype.ext <| by
    let xP : PathAlg k T.toFreeGradedQuiver := x
    let zP : PathAlg k T.toFreeGradedQuiver := z
    show (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
        S.toMatrixRep.evalEntry u v α β (xP + zP) * (y v β).1) =
      (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β xP * (y v β).1) +
      (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β zP * (y v β).1)
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
  zero_smul y := funext fun u ↦ funext fun α ↦ Subtype.ext <| by
    show (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β 0 * (y v β).1) = 0
    simp

/-- The left-dual `(T, T)`-bimodule `P_T^∨`, finitely generated projective on the right:
`e_v P_T^∨ = ⨁_{α : CopyIdx v} e_{α.1} T`, with left `T`-action via `S`. -/
def P_T_dual (S : DGMatrixSubst T) : DifferentialGraded.Bimodule T.toDGA T.toDGA :=
  mkBimoduleOfLeftModule S.dualRightMod S.dualLeftModule
    (@IsScalarTower.mk k T.toDGA.A (DualCarrier S) _ S.dualLeftModule.toSMul _
      fun c x y ↦ funext fun u ↦ funext fun α ↦ Subtype.ext <| by
        let xP : PathAlg k T.toFreeGradedQuiver := x
        show (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
            S.toMatrixRep.evalEntry u v α β (c • xP) * (y v β).1) =
          c • ∑ v : T.V, ∑ β : CopyIdx T S.mult v,
            S.toMatrixRep.evalEntry u v α β xP * (y v β).1
        simp_rw [map_smul, smul_mul_assoc, Finset.smul_sum])
    (fun r n x y hx hy u α ↦
      Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun β _ ↦
        SetLike.mul_mem_graded (S.toMatrixRep.evalEntry_mem u v α β hx) (hy v β))
    (fun r n x y hx hy ↦ funext fun u ↦ funext fun α ↦ Subtype.ext <| by
      let xP : PathAlg k T.toFreeGradedQuiver := x
      show T.toDGA.d (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
          S.toMatrixRep.evalEntry u v α β xP * (y v β).1) =
        (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
          S.toMatrixRep.evalEntry u v α β (PathAlg.gradedLeibnizExtend T.dGen xP) * (y v β).1) +
        (r.negOnePow : ℤ) • (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
          S.toMatrixRep.evalEntry u v α β xP * T.toDGA.d (y v β).1)
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [T.toDGA.leibniz r n (S.toMatrixRep.evalEntry u v α β xP) (y v β).1
        (S.toMatrixRep.evalEntry_mem u v α β hx) (hy v β), S.toMatrixRep.evalEntry_d])
    (fun x y z ↦ funext fun u ↦ funext fun α ↦ Subtype.ext <| by
      let xP : PathAlg k T.toFreeGradedQuiver := x
      show (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
          S.toMatrixRep.evalEntry u v α β xP * ((y v β).1 * z)) =
        (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
          S.toMatrixRep.evalEntry u v α β xP * (y v β).1) * z
      simp_rw [Finset.sum_mul, mul_assoc])

/-- Basis element of `S.P_T_dual` at `(v, α)` with entry `e_{α.1}`. -/
def basisElemDual (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    DualCarrier S :=
  fun w β ↦
    if h : w = v then
      if (h ▸ β : CopyIdx T S.mult v) = α then
        ⟨(T.vertexIdem β.1).val, (T.vertexIdem β.1).idem⟩
      else 0
    else 0

lemma basisElemDual_apply_self (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    (S.basisElemDual v α v α).1 = (T.vertexIdem α.1).val := by
  simp [basisElemDual]

lemma basisElemDual_apply_ne (S : DGMatrixSubst T) {v w : T.V} {α : CopyIdx T S.mult v}
    {β : CopyIdx T S.mult w} (hne : (⟨w, β⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, α⟩) :
    S.basisElemDual v α w β = 0 := by
  dsimp only [basisElemDual]
  split_ifs with h hα
  · subst h; subst hα; exact absurd rfl hne
  · rfl
  · rfl

lemma basisElemDual_mem_zero (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    S.basisElemDual v α ∈ S.P_T_dual.rightModule.grading 0 := by
  intro w β
  dsimp only [basisElemDual]
  split_ifs
  · exact (T.vertexIdem β.1).mem_zero
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

lemma basisElemDual_d (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v) :
    S.P_T_dual.rightModule.d (S.basisElemDual v α) = 0 := by
  funext w; funext β; apply Subtype.ext
  change T.toDGA.d (S.basisElemDual v α w β).1 = 0
  dsimp only [basisElemDual]
  split_ifs
  · exact (T.vertexIdem β.1).d_eq_zero
  · exact map_zero T.toDGA.d
  · exact map_zero T.toDGA.d

lemma dualLeftAction_basisElemDual (S : DGMatrixSubst T) (x : T.toDGA.A)
    (v : T.V) (β : CopyIdx T S.mult v) :
    S.dualLeftAction x (S.basisElemDual v β) =
      ∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        S.dualRightModule.smul (MulOpposite.op (S.toMatrixRep.evalEntry u v α β x))
          (S.basisElemDual u α) := by
  let xP : PathAlg k T.toFreeGradedQuiver := x
  funext w; funext γ; apply Subtype.ext
  rw [Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum]
  simp_rw [Finset.sum_apply, Submodule.coe_sum]
  show (∑ v' : T.V, ∑ β' : CopyIdx T S.mult v',
      S.toMatrixRep.evalEntry w v' γ β' xP * (S.basisElemDual v β v' β').1) =
    (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
      (S.basisElemDual u α w γ).1 * S.toMatrixRep.evalEntry u v α β xP)
  rw [Finset.sum_eq_single v, Finset.sum_eq_single β, basisElemDual_apply_self,
    S.toMatrixRep.evalEntry_idem_right]
  · rw [Finset.sum_eq_single w, Finset.sum_eq_single γ, basisElemDual_apply_self,
      S.toMatrixRep.evalEntry_idem_left]
    · intro α _ hα
      have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨w, α⟩ := fun h ↦ hα (by cases h; rfl)
      rw [S.basisElemDual_apply_ne hne]; exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨u, α⟩ := fun h ↦ hu (congrArg Sigma.fst h).symm
      rw [S.basisElemDual_apply_ne hne]; exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro β' _ hβ'
    have hne : (⟨v, β'⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, β⟩ := fun h ↦ hβ' (by cases h; rfl)
    rw [S.basisElemDual_apply_ne hne]; exact mul_zero _
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro v' _ hv'
    refine Finset.sum_eq_zero fun β' _ ↦ ?_
    have hne : (⟨v', β'⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, β⟩ := fun h ↦ hv' (congrArg Sigma.fst h)
    rw [S.basisElemDual_apply_ne hne]; exact mul_zero _
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dualCarrier_eq_sum_basisElemDual (S : DGMatrixSubst T) (y : DualCarrier S) :
    y = ∑ v : T.V, ∑ α : CopyIdx T S.mult v,
      S.dualRightModule.smul (MulOpposite.op (y v α).1) (S.basisElemDual v α) := by
  funext w; funext γ; apply Subtype.ext
  rw [Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum]
  simp_rw [Finset.sum_apply, Submodule.coe_sum]
  show (y w γ).1 = ∑ v : T.V, ∑ α : CopyIdx T S.mult v, (S.basisElemDual v α w γ).1 * (y v α).1
  rw [Finset.sum_eq_single w, Finset.sum_eq_single γ, basisElemDual_apply_self, (y w γ).2]
  · intro α _ hα
    have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨w, α⟩ := fun h ↦ hα (by cases h; rfl)
    rw [S.basisElemDual_apply_ne hne]; exact zero_mul _
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro v _ hv
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, α⟩ := fun h ↦ hv (congrArg Sigma.fst h).symm
    rw [S.basisElemDual_apply_ne hne]; exact zero_mul _
  · intro h; exact absurd (Finset.mem_univ _) h

/-! #### 4B. Explicit matrix substitution functor `matrixSubstFunctor S`, `tensorP_TIso S`,
and cohomology action on every `H^n` -/

/-- Vertex-idempotent summand `M · e_i ⊆ M` of a right dg `T`-module `M`. -/
def modVertexSubmodule (M : DifferentialGradedModule.{u, u, u} T.toDGA) (i : T.V) :
    Submodule k M.M where
  carrier := { m : M.M | MulOpposite.op (T.vertexIdem i).val • m = m }
  add_mem' {x y} hx hy := by show MulOpposite.op (T.vertexIdem i).val • (x + y) = x + y; rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  smul_mem' c {x} hx := by show MulOpposite.op (T.vertexIdem i).val • (c • x) = c • x; rw [smul_comm, hx]

lemma modVertex_d_mem {M : DifferentialGradedModule.{u, u, u} T.toDGA} {i : T.V}
    (m : modVertexSubmodule M i) :
    MulOpposite.op (T.vertexIdem i).val • M.d m.1 = M.d m.1 := by
  have h1 : ∀ a : M.M, MulOpposite.op (T.vertexIdem i).val • M.d a =
      M.d (MulOpposite.op (T.vertexIdem i).val • a) := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | @homogeneous p a =>
      have hl := M.leibniz p 0 a.1 (T.vertexIdem i).val a.2 (T.vertexIdem i).mem_zero
      rw [(T.vertexIdem i).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at hl
      exact hl.symm
  rw [h1, m.2]

/-- Carrier of the explicit matrix-substituted dg `T`-module `matrixSubstMod S M`:
`(v, α) ↦ M · e_{α.1}`. -/
abbrev MatrixSubstCarrier (S : DGMatrixSubst T) (M : DifferentialGradedModule.{u, u, u} T.toDGA) :
    Type u :=
  (v : T.V) → (α : CopyIdx T S.mult v) → modVertexSubmodule M α.1

/-- Degree-`n` submodule of `MatrixSubstCarrier S M`. -/
def matrixSubstGrading (S : DGMatrixSubst T) (M : DifferentialGradedModule.{u, u, u} T.toDGA)
    (n : ℤ) : Submodule k (MatrixSubstCarrier S M) where
  carrier := { f | ∀ v α, (f v α).1 ∈ M.grading n }
  add_mem' {_ _} hx hy v α := Submodule.add_mem _ (hx v α) (hy v α)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c {_} hx v α := Submodule.smul_mem _ c (hx v α)

/-- `DirectSum.Decomposition` of `MatrixSubstCarrier S M` by `matrixSubstGrading S M`. -/
@[instance_reducible]
def matrixSubstDecomposition (S : DGMatrixSubst T)
    (M : DifferentialGradedModule.{u, u, u} T.toDGA) :
    DirectSum.Decomposition (matrixSubstGrading S M) :=
  Grading.finitePi (fun v ↦ Grading.pointwise (fun α : CopyIdx T S.mult v ↦
      fun n ↦ (M.grading n).comap (modVertexSubmodule M α.1).subtype))
    (fun v ↦ Grading.finitePi _ fun α ↦ by
      let e := T.vertexIdem α.1
      refine Grading.summand M.grading (modVertexSubmodule M α.1)
        (DistribSMul.toLinearMap k M.M (MulOpposite.op e.val)) ?_ (fun _ hx ↦ hx) ?_
      · intro x
        change MulOpposite.op e.val • (MulOpposite.op e.val • x) = MulOpposite.op e.val • x
        rw [← mul_smul, ← MulOpposite.op_mul, e.idem]
      · intro n x hx
        simpa using M.smul_mem n 0 x e.val hx e.mem_zero)

private lemma op_sum_smul {M : DifferentialGradedModule.{u, u, u} T.toDGA} {ι : Type*}
    (s : Finset ι) (a : ι → T.toDGA.A) (m : M.M) :
    MulOpposite.op (∑ i ∈ s, a i) • m = ∑ i ∈ s, MulOpposite.op (a i) • m := by
  have hop : MulOpposite.op (∑ i ∈ s, a i) = ∑ i ∈ s, MulOpposite.op (a i) :=
    map_sum MulOpposite.opAddEquiv a s
  rw [hop, Finset.sum_smul]

/-- Right `T.toDGA.Aᵐᵒᵖ`-module structure on `MatrixSubstCarrier S M`. -/
@[instance_reducible]
def matrixSubstRightModule (S : DGMatrixSubst T) (M : DifferentialGradedModule.{u, u, u} T.toDGA) :
    Module T.toDGA.Aᵐᵒᵖ (MatrixSubstCarrier S M) where
  smul x f v β :=
    let xP : PathAlg k T.toFreeGradedQuiver := x.unop
    ⟨∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1,
     by
      show MulOpposite.op (T.vertexIdem β.1).val •
        (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
          MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1) = _
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← mul_smul, ← MulOpposite.op_mul, S.toMatrixRep.evalEntry_idem_right]⟩
  one_smul f := funext fun v ↦ funext fun β ↦ Subtype.ext <| by
    show (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β 1) • (f u α).1) = (f v β).1
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single β]
      · rw [S.evalEntry_one_eq]; simp only [↓reduceDIte, ↓reduceIte]; exact (f v β).2
      · intro α _ hα
        rw [S.evalEntry_one_eq]; simp [hα]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [S.evalEntry_one_eq]; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_smul y x f := funext fun w ↦ funext fun γ ↦ Subtype.ext <| by
    let xP : PathAlg k T.toFreeGradedQuiver := x.unop
    let yP : PathAlg k T.toFreeGradedQuiver := y.unop
    show (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u w α γ (xP * yP)) • (f u α).1) =
      ∑ v : T.V, ∑ β : CopyIdx T S.mult v,
        MulOpposite.op (S.toMatrixRep.evalEntry v w β γ yP) •
          (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
            MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1)
    simp_rw [S.toMatrixRep.evalEntry_mul, op_sum_smul, MulOpposite.op_mul, mul_smul,
      Finset.smul_sum]
    trans (∑ u : T.V, ∑ v : T.V, ∑ α : CopyIdx T S.mult u, ∑ β : CopyIdx T S.mult v,
        MulOpposite.op (S.toMatrixRep.evalEntry v w β γ yP) •
          (MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1))
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      trans (∑ u : T.V, ∑ β : CopyIdx T S.mult v, ∑ α : CopyIdx T S.mult u,
          MulOpposite.op (S.toMatrixRep.evalEntry v w β γ yP) •
            (MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1))
      · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
  smul_zero x := funext fun v ↦ funext fun β ↦ Subtype.ext <| by
    show (∑ u : T.V, ∑ α : CopyIdx T S.mult u, _ • (0 : M.M)) = 0
    simp
  smul_add x f₁ f₂ := funext fun v ↦ funext fun β ↦ Subtype.ext <| by
    show (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β x.unop) • ((f₁ u α).1 + (f₂ u α).1)) =
      (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β x.unop) • (f₁ u α).1) +
      (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β x.unop) • (f₂ u α).1)
    simp_rw [smul_add, Finset.sum_add_distrib]
  add_smul x y f := funext fun v ↦ funext fun β ↦ Subtype.ext <| by
    let xP : PathAlg k T.toFreeGradedQuiver := x.unop
    let yP : PathAlg k T.toFreeGradedQuiver := y.unop
    show (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β (xP + yP)) • (f u α).1) =
      (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1) +
      (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β yP) • (f u α).1)
    simp_rw [map_add, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
  zero_smul f := funext fun v ↦ funext fun β ↦ Subtype.ext <| by
    show (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β 0) • (f u α).1) = 0
    simp

/-- Explicit matrix-substituted right dg `T`-module `matrixSubstMod S M`, canonically isomorphic
to `M ⊗_T P_T`. -/
def matrixSubstMod (S : DGMatrixSubst T) (M : DifferentialGradedModule.{u, u, u} T.toDGA) :
    DifferentialGradedModule.{u, u, u} T.toDGA where
  M := MatrixSubstCarrier S M
  addCommGroup := inferInstance
  module := inferInstance
  rmodule := S.matrixSubstRightModule M
  isScalarTower := @IsScalarTower.mk k T.toDGA.Aᵐᵒᵖ (MatrixSubstCarrier S M) _
    (S.matrixSubstRightModule M).toSMul _
    fun c x f ↦ funext fun v ↦ funext fun β ↦ Subtype.ext <| by
      let xP : PathAlg k T.toFreeGradedQuiver := x.unop
      show (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
          MulOpposite.op (S.toMatrixRep.evalEntry u v α β (c • xP)) • (f u α).1) =
        c • ∑ u : T.V, ∑ α : CopyIdx T S.mult u,
          MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1
      simp_rw [map_smul, MulOpposite.op_smul, smul_assoc, Finset.smul_sum]
  grading := matrixSubstGrading S M
  decomposition := matrixSubstDecomposition S M
  smul_mem p q f x hf hx v β :=
    Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun α _ ↦
      M.smul_mem p q (f u α).1 _ (hf u α) (S.toMatrixRep.evalEntry_mem u v α β hx)
  d :=
    { toFun := fun f v α ↦ ⟨M.d (f v α).1, modVertex_d_mem (f v α)⟩
      map_add' := fun f₁ f₂ ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (map_add M.d _ _)
      map_smul' := fun c f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (map_smul M.d c _) }
  d_mem n f hf v α := M.d_mem n (f v α).1 (hf v α)
  d_comp_d := LinearMap.ext fun f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <|
    LinearMap.congr_fun M.d_comp_d (f v α).1
  leibniz p q f x hf hx := funext fun v ↦ funext fun β ↦ Subtype.ext <| by
    let xP : PathAlg k T.toFreeGradedQuiver := x
    show M.d (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f u α).1) =
      (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • M.d (f u α).1) +
      (p.negOnePow : ℤ) • (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β (PathAlg.gradedLeibnizExtend T.dGen xP)) • (f u α).1)
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [M.leibniz p q (f u α).1 (S.toMatrixRep.evalEntry u v α β xP) (hf u α)
      (S.toMatrixRep.evalEntry_mem u v α β hx), S.toMatrixRep.evalEntry_d]

/-- Map on `S.matrixSubstMod` induced by `φ : M ⟶ M'`. -/
def matrixSubstMap (S : DGMatrixSubst T)
    {M M' : DifferentialGradedModule.{u, u, u} T.toDGA} (φ : M ⟶ M') :
    S.matrixSubstMod M ⟶ S.matrixSubstMod M' where
  toFun :=
    let mapC : MatrixSubstCarrier S M →ₗ[k] MatrixSubstCarrier S M' :=
      { toFun := fun f v α ↦
          ⟨φ.toFun (f v α).1, by
            show MulOpposite.op (T.vertexIdem α.1).val • φ.toFun (f v α).1 = φ.toFun (f v α).1
            rw [← φ.map_smul, (f v α).2]⟩
        map_add' := fun f₁ f₂ ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (map_add φ.toFun _ _)
        map_smul' := fun c f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (map_smul φ.toFun c _) }
    mapC
  map_smul f x := by
    let f' : MatrixSubstCarrier S M := f
    let xP : PathAlg k T.toFreeGradedQuiver := x
    funext v; funext β; apply Subtype.ext
    show φ.toFun (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (f' u α).1) =
      ∑ u : T.V, ∑ α : CopyIdx T S.mult u,
        MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • φ.toFun (f' u α).1
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ φ.map_smul _ _
  map_grading n f hf := by
    let f' : MatrixSubstCarrier S M := f
    have hf' : ∀ v α, (f' v α).1 ∈ M.grading n := hf
    intro v α
    exact φ.map_grading n (f' v α).1 (hf' v α)
  map_d := LinearMap.ext fun f ↦ by
    let f' : MatrixSubstCarrier S M := f
    funext v; funext α; apply Subtype.ext
    exact LinearMap.congr_fun φ.map_d (f' v α).1

/-- The matrix substitution functor `matrixSubstFunctor S : DifferentialGradedModule T ⥤ DifferentialGradedModule T`. -/
@[reducible] def matrixSubstFunctor (S : DGMatrixSubst T) :
    DifferentialGradedModule.{u, u, u} T.toDGA ⥤ DifferentialGradedModule.{u, u, u} T.toDGA where
  obj := S.matrixSubstMod
  map := S.matrixSubstMap
  map_id M := DifferentialGradedModule.Hom.ext <| LinearMap.ext fun f ↦ by
    let f' : MatrixSubstCarrier S M := f
    funext v; funext α; apply Subtype.ext; rfl
  map_comp φ ψ := DifferentialGradedModule.Hom.ext <| LinearMap.ext fun f ↦ by
    funext v; funext α; apply Subtype.ext; rfl

/-- Left action of `T` on `S.P_T` acts by left multiplication on each entry. -/
private lemma P_T_leftAct (S : DGMatrixSubst T) (n q : ℤ) (a : T.toDGA.grading n)
    (y : S.P_T.rightModule.grading q) :
    let yact : RepCarrier S.toMatrixRep :=
      (((S.P_T.leftAction.val.action n a).v q (q + n) (by omega) y).1)
    let yR : RepCarrier S.toMatrixRep := y.1
    yact = fun v α ↦ ⟨a.1 * (yR v α).1, by
      show a.1 * (yR v α).1 * (T.vertexIdem α.1).val = _
      rw [mul_assoc, (yR v α).2]⟩ := by
  unfold P_T repBimodule
  exact mkBimoduleOfLeftModule_leftAct (rightModOfRep S.toMatrixRep) _ _ _ _ _ n q a y

/-- Component isomorphism `(tensorCompFunctor S.P_T).obj M ≅ S.matrixSubstMod M`. -/
def tensorP_TIsoComp (S : DGMatrixSubst T)
    (M : DifferentialGradedModule.{u, u, u} T.toDGA) :
    (tensorCompFunctor S.P_T).obj M ≅ S.matrixSubstMod M := by
  let toRep : S.P_T.rightModule.M → RepCarrier S.toMatrixRep := fun x ↦ x
  let fC : M.M →ₗ[k] S.P_T.rightModule.M →ₗ[k] MatrixSubstCarrier S M :=
    LinearMap.mk₂ k
      (fun m p v α ↦
        ⟨MulOpposite.op (toRep p v α).1 • m, by
          show MulOpposite.op (T.vertexIdem α.1).val • (MulOpposite.op (toRep p v α).1 • m) = _
          rw [← mul_smul, ← MulOpposite.op_mul, (toRep p v α).2]⟩)
      (fun m₁ m₂ p ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (smul_add _ m₁ m₂))
      (fun c m p ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (smul_comm _ c m))
      (fun m p₁ p₂ ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <| by
        show MulOpposite.op ((toRep p₁ v α).1 + (toRep p₂ v α).1) • m =
          MulOpposite.op (toRep p₁ v α).1 • m + MulOpposite.op (toRep p₂ v α).1 • m
        rw [MulOpposite.op_add, add_smul])
      (fun c m p ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <| by
        show MulOpposite.op (c • (toRep p v α).1) • m = c • (MulOpposite.op (toRep p v α).1 • m)
        rw [MulOpposite.op_smul, smul_assoc])
  let fLin : M.M →ₗ[k] S.P_T.rightModule.M →ₗ[k] (S.matrixSubstMod M).M := fC
  let blm : BalancedBilinearMap M S.P_T (S.matrixSubstMod M) :=
    { toLinearMap := fLin
      map_grading := fun p q m y v α ↦ M.smul_mem p q m.1 (toRep y.1 v α).1 m.2 (y.2 v α)
      map_d := fun p m y ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <| by
        show M.d (MulOpposite.op (toRep y v α).1 • m.1) =
          MulOpposite.op (toRep y v α).1 • M.d m.1 +
          (p.negOnePow : ℤ) • (MulOpposite.op (T.toDGA.d (toRep y v α).1) • m.1)
        induction y using DirectSum.Decomposition.inductionOn S.P_T.rightModule.grading with
        | zero =>
          have hz : (toRep 0 v α).1 = 0 := rfl
          rw [hz, MulOpposite.op_zero, zero_smul, map_zero, zero_smul, map_zero,
            MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
        | add y₁ y₂ h₁ h₂ =>
          have hadd : (toRep (y₁ + y₂) v α).1 = (toRep y₁ v α).1 + (toRep y₂ v α).1 := rfl
          rw [hadd, MulOpposite.op_add, add_smul, map_add, h₁, h₂, add_smul, map_add,
            MulOpposite.op_add, add_smul, smul_add]; abel
        | @homogeneous q y =>
          exact M.leibniz p q m.1 (toRep y.1 v α).1 m.2 (y.2 v α)
      balance := fun p q n m y a ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <| by
        let yact : RepCarrier S.toMatrixRep :=
          toRep ((((S.P_T.leftAction.val.action n a).v q (q + n) (by omega) y).1))
        have hact : (yact v α).1 = a.1 * (toRep y.1 v α).1 :=
          congrArg (fun (f : RepCarrier S.toMatrixRep) ↦ (f v α).1) (S.P_T_leftAct n q a y)
        show MulOpposite.op (toRep y.1 v α).1 • (MulOpposite.op a.1 • m.1) =
          MulOpposite.op (yact v α).1 • m.1
        rw [hact, ← mul_smul, ← MulOpposite.op_mul]
      map_right := fun m y x ↦ funext fun v ↦ funext fun β ↦ Subtype.ext <| by
        let xP : PathAlg k T.toFreeGradedQuiver := x
        show MulOpposite.op (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
            (toRep y u α).1 * S.toMatrixRep.evalEntry u v α β xP) • m =
          ∑ u : T.V, ∑ α : CopyIdx T S.mult u,
            MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) •
              (MulOpposite.op (toRep y u α).1 • m)
        simp_rw [op_sum_smul, MulOpposite.op_mul, mul_smul] }
  let pure : M.M →ₗ[k] RepCarrier S.toMatrixRep →ₗ[k] ((tensorCompFunctor S.P_T).obj M).M :=
    ((tensorDGFunctor S.P_T).pure M).toLinearMap
  let invC : MatrixSubstCarrier S M →ₗ[k] ((tensorCompFunctor S.P_T).obj M).M :=
    { toFun := fun f ↦ ∑ v : T.V, ∑ α : CopyIdx T S.mult v, pure (f v α).1 (S.basisElemP_T v α)
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [Pi.add_apply, Submodule.coe_add, map_add, LinearMap.add_apply,
          Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp_rw [RingHom.id_apply, Pi.smul_apply, Submodule.coe_smul, map_smul,
          LinearMap.smul_apply, Finset.smul_sum] }
  let invLin : (S.matrixSubstMod M).M →ₗ[k] ((tensorCompFunctor S.P_T).obj M).M := invC
  have hpure_bal : ∀ (m : M.M) (a : T.toDGA.A) (v : T.V) (α : CopyIdx T S.mult v),
      pure (MulOpposite.op a • m) (S.basisElemP_T v α) =
        pure m (fun w β ↦ ⟨a * (S.basisElemP_T v α w β).1, by
          show a * (S.basisElemP_T v α w β).1 * (T.vertexIdem β.1).val = _
          rw [mul_assoc, (S.basisElemP_T v α w β).2]⟩) := fun m a v α ↦ by
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add m₁ m₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | @homogeneous p m =>
      induction a using DirectSum.Decomposition.inductionOn T.toDGA.grading with
      | zero =>
        rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply]
        have hz : ((fun w β ↦ ⟨(0 : T.toDGA.A) * (S.basisElemP_T v α w β).1, by
              show (0 : T.toDGA.A) * (S.basisElemP_T v α w β).1 * (T.vertexIdem β.1).val = _
              rw [mul_assoc, (S.basisElemP_T v α w β).2]⟩) : RepCarrier S.toMatrixRep) = 0 := by
          funext w; funext β; apply Subtype.ext; exact zero_mul _
        rw [hz, map_zero]
      | add a₁ a₂ h₁ h₂ =>
        rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, h₁, h₂, ← map_add]
        congr 1; funext w; funext β; apply Subtype.ext; exact (add_mul a₁ a₂ _).symm
      | @homogeneous n a =>
        have hb := ((tensorDGFunctor S.P_T).pure M).balance p 0 n m
          ⟨S.basisElemP_T v α, S.basisElemP_T_mem_zero v α⟩ a
        have hact := S.P_T_leftAct n 0 a ⟨S.basisElemP_T v α, S.basisElemP_T_mem_zero v α⟩
        exact hb.trans (congrArg (pure m.1) hact)
  refine dgModuleIsoFromBalanced S.P_T M (S.matrixSubstMod M) blm invLin ?_ ?_
  · intro m p
    let pR : RepCarrier S.toMatrixRep := toRep p
    show (∑ v : T.V, ∑ α : CopyIdx T S.mult v,
        pure (MulOpposite.op (pR v α).1 • m) (S.basisElemP_T v α)) = pure m pR
    simp_rw [hpure_bal, ← map_sum]
    congr 1
    funext w; funext γ; apply Subtype.ext
    rw [Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum, Finset.sum_eq_single w]
    · rw [Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum, Finset.sum_eq_single γ]
      · exact (congrArg ((pR w γ).1 * ·) (basisElemP_T_apply_self S w γ)).trans (pR w γ).2
      · intro α _ hα
        have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨w, α⟩ := fun h ↦ hα (by cases h; rfl)
        show (pR w α).1 * (S.basisElemP_T w α w γ).1 = 0
        rw [S.basisElemP_T_apply_ne hne]; exact mul_zero _
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      rw [Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, α⟩ := fun h ↦ hv (congrArg Sigma.fst h).symm
      show (pR v α).1 * (S.basisElemP_T v α w γ).1 = 0
      rw [S.basisElemP_T_apply_ne hne]; exact mul_zero _
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro f
    let f' : MatrixSubstCarrier S M := f
    let homLin : ((tensorCompFunctor S.P_T).obj M).M →ₗ[k] MatrixSubstCarrier S M :=
      ((tensorDGFunctor S.P_T).universal M (S.matrixSubstMod M) blm).choose.toFun
    have hhom_pure : ∀ (m : M.M) (p : RepCarrier S.toMatrixRep),
        homLin (pure m p) = fun w γ ↦ ⟨MulOpposite.op (p w γ).1 • m, by
          show MulOpposite.op (T.vertexIdem γ.1).val • (MulOpposite.op (p w γ).1 • m) = _
          rw [← mul_smul, ← MulOpposite.op_mul, (p w γ).2]⟩ := fun m p ↦
      ((tensorDGFunctor S.P_T).universal M (S.matrixSubstMod M) blm).choose_spec.1 m p
    funext w; funext γ; apply Subtype.ext
    show (homLin (∑ v : T.V, ∑ α : CopyIdx T S.mult v, pure (f' v α).1 (S.basisElemP_T v α)) w γ).1 =
      (f' w γ).1
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum, Finset.sum_eq_single w]
    · rw [map_sum, Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum, Finset.sum_eq_single γ]
      · rw [hhom_pure]; dsimp only; rw [basisElemP_T_apply_self, (f' w γ).2]
      · intro α _ hα
        have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨w, α⟩ := fun h ↦ hα (by cases h; rfl)
        rw [hhom_pure]; dsimp only; rw [S.basisElemP_T_apply_ne hne]; exact zero_smul _ _
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      rw [map_sum, Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, α⟩ := fun h ↦ hv (congrArg Sigma.fst h).symm
      rw [hhom_pure]; dsimp only; rw [S.basisElemP_T_apply_ne hne]; exact zero_smul _ _
    · intro h; exact absurd (Finset.mem_univ _) h

lemma tensorP_TIsoComp_hom_pure (S : DGMatrixSubst T)
    (M : DifferentialGradedModule.{u, u, u} T.toDGA) (m : M.M) (p : S.P_T.rightModule.M)
    (v : T.V) (α : CopyIdx T S.mult v) :
    let pR : RepCarrier S.toMatrixRep := p
    let f : MatrixSubstCarrier S M :=
      (S.tensorP_TIsoComp M).hom.toFun (((tensorDGFunctor S.P_T).pure M).toLinearMap m p)
    (f v α).1 = MulOpposite.op (pR v α).1 • m := by
  unfold tensorP_TIsoComp
  exact congrArg (fun (f : MatrixSubstCarrier S M) ↦ (f v α).1)
    (dgModuleIsoFromBalanced_hom_pure S.P_T M (S.matrixSubstMod M) _ _ _ _ m p)

/-- Canonical natural isomorphism `tensorCompFunctor S.P_T ≅ S.matrixSubstFunctor`:
`M ⊗_T P_T ≅ matrixSubstMod S M`. -/
def tensorP_TIso (S : DGMatrixSubst T) :
    tensorCompFunctor S.P_T ≅ S.matrixSubstFunctor :=
  NatIso.ofComponents S.tensorP_TIsoComp fun {M M'} φ ↦ by
    refine tensorObj_hom_ext S.P_T M _ _ fun m p ↦ ?_
    have hmp : ((tensorCompFunctor S.P_T).map φ).toFun (((tensorDGFunctor S.P_T).pure M).toLinearMap m p) =
        ((tensorDGFunctor S.P_T).pure M').toLinearMap (φ.toFun m) p :=
      tensorCompFunctor_map_pure' S.P_T φ m p
    change (S.tensorP_TIsoComp M').hom.toFun
        (((tensorCompFunctor S.P_T).map φ).toFun (((tensorDGFunctor S.P_T).pure M).toLinearMap m p)) =
      (S.matrixSubstMap φ).toFun
        ((S.tensorP_TIsoComp M).hom.toFun (((tensorDGFunctor S.P_T).pure M).toLinearMap m p))
    rw [hmp]
    funext v; funext α; apply Subtype.ext
    rw [S.tensorP_TIsoComp_hom_pure M' (φ.toFun m) p v α]
    show MulOpposite.op _ • φ.toFun m = φ.toFun _
    rw [S.tensorP_TIsoComp_hom_pure M m p v α, φ.map_smul]

/-- For every `S : DGMatrixSubst T`, `S.matrixSubstFunctor` preserves quasi-isomorphisms
(each vertex summand `M · e_i` is a cochain retract of `M`, and finite products preserve
quasi-isomorphisms). -/
theorem quasiIso_matrixSubstFunctor_map (S : DGMatrixSubst T)
    {M M' : DifferentialGradedModule.{u, u, u} T.toDGA} (φ : M ⟶ M')
    (hφ : QuasiIso ((forgetToCochainComplex T.toDGA).map φ)) :
    QuasiIso ((forgetToCochainComplex T.toDGA).map (S.matrixSubstFunctor.map φ)) := by
  refine ⟨fun n ↦ ?_⟩
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap]
  have hcomp_iso : IsIso ((gradedCohomologyFunctor T.toDGA n).map (S.matrixSubstFunctor.map φ)) := by
    have hM_iso : IsIso ((gradedCohomologyFunctor T.toDGA n).map φ) := by
      have h1 : IsIso ((forgetToCochainComplex T.toDGA ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) n).map φ) :=
        (_root_.quasiIsoAt_iff_isIso_homologyMap _ n).mp (hφ.quasiIsoAt n)
      have hnat := (gradedCohomologyFunctorIso T.toDGA n).hom.naturality φ
      have h2 : IsIso ((gradedCohomologyFunctorIso T.toDGA n).hom.app M ≫
          (gradedCohomologyFunctor T.toDGA n).map φ) := by
        rw [← hnat]; exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_left ((gradedCohomologyFunctorIso T.toDGA n).hom.app M) _
    have hbij : Function.Bijective (gradedCohomologyMap φ n) :=
      (ConcreteCategory.isIso_iff_bijective ((gradedCohomologyFunctor T.toDGA n).map φ)).mp hM_iso
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (gradedCohomologyMap (S.matrixSubstMap φ) n)
    constructor
    · intro z₁ z₂ hz
      induction z₁ using Submodule.Quotient.induction_on with
      | H c₁ =>
        induction z₂ using Submodule.Quotient.induction_on with
        | H c₂ =>
          rw [gradedCohomologyMap_mk, gradedCohomologyMap_mk, Submodule.Quotient.eq] at hz
          rw [Submodule.Quotient.eq, DifferentialGradedModule.mem_gradedCoboundaries]
          rw [DifferentialGradedModule.mem_gradedCoboundaries] at hz
          obtain ⟨b, hb⟩ := hz
          let c₁C : MatrixSubstCarrier S M := c₁.1.1
          let c₂C : MatrixSubstCarrier S M := c₂.1.1
          let bC : MatrixSubstCarrier S M' := b.1
          have hc₁d : (S.matrixSubstMod M).d c₁.1.1 = 0 := congrArg Subtype.val c₁.2
          have hc₂d : (S.matrixSubstMod M).d c₂.1.1 = 0 := congrArg Subtype.val c₂.2
          have hex : ∀ (v : T.V) (α : CopyIdx T S.mult v),
              ∃ a : M.grading (n - 1),
                MulOpposite.op (T.vertexIdem α.1).val • a.1 = a.1 ∧
                M.d a.1 = (c₁C v α).1 - (c₂C v α).1 := fun v α ↦ by
            have hcoc : (⟨(c₁C v α).1 - (c₂C v α).1, Submodule.sub_mem _ (c₁.1.2 v α) (c₂.1.2 v α)⟩ :
                M.grading n) ∈ M.gradedCocycles n := by
              apply Subtype.ext
              exact congrArg (fun (f : MatrixSubstCarrier S M) ↦ (f v α).1)
                (show (S.matrixSubstMod M).d (c₁.1.1 - c₂.1.1) = 0 by rw [map_sub, hc₁d, hc₂d, sub_self])
            have hcob : gradedCohomologyMap φ n (Submodule.Quotient.mk ⟨_, hcoc⟩) = 0 := by
              rw [gradedCohomologyMap_mk, Submodule.Quotient.mk_eq_zero,
                DifferentialGradedModule.mem_gradedCoboundaries]
              refine ⟨⟨(bC v α).1, b.2 v α⟩, ?_⟩
              have hbv : M'.d (bC v α).1 = φ.toFun (c₁C v α).1 - φ.toFun (c₂C v α).1 :=
                congrArg (fun (f : MatrixSubstCarrier S M') ↦ (f v α).1) hb
              exact hbv.trans (map_sub φ.toFun (c₁C v α).1 (c₂C v α).1).symm
            have h0 : (Submodule.Quotient.mk ⟨_, hcoc⟩ : M.gradedCohomology n) = 0 :=
              hbij.1 (hcob.trans (map_zero _).symm)
            rw [Submodule.Quotient.mk_eq_zero, DifferentialGradedModule.mem_gradedCoboundaries] at h0
            obtain ⟨a, ha⟩ := h0
            refine ⟨⟨MulOpposite.op (T.vertexIdem α.1).val • a.1, by
                simpa using M.smul_mem (n - 1) 0 a.1 (T.vertexIdem α.1).val a.2 (T.vertexIdem α.1).mem_zero⟩,
              by rw [← mul_smul, ← MulOpposite.op_mul, (T.vertexIdem α.1).idem], ?_⟩
            have hl := M.leibniz (n - 1) 0 a.1 (T.vertexIdem α.1).val a.2 (T.vertexIdem α.1).mem_zero
            rw [(T.vertexIdem α.1).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero,
              ha] at hl
            exact hl.trans (by rw [smul_sub, (c₁C v α).2, (c₂C v α).2])
          choose a ha_id ha_d using hex
          refine ⟨⟨fun v α ↦ ⟨(a v α).1, ha_id v α⟩, fun v α ↦ (a v α).2⟩, ?_⟩
          funext v; funext α; apply Subtype.ext
          exact ha_d v α
    · intro z'
      induction z' using Submodule.Quotient.induction_on with
      | H c' =>
        let c'C : MatrixSubstCarrier S M' := c'.1.1
        have hc'd : (S.matrixSubstMod M').d c'.1.1 = 0 := congrArg Subtype.val c'.2
        have hex : ∀ (v : T.V) (α : CopyIdx T S.mult v),
            ∃ (c : M.gradedCocycles n) (b : M'.grading (n - 1)),
              MulOpposite.op (T.vertexIdem α.1).val • c.1.1 = c.1.1 ∧
              MulOpposite.op (T.vertexIdem α.1).val • b.1 = b.1 ∧
              M'.d b.1 = φ.toFun c.1.1 - (c'C v α).1 := fun v α ↦ by
          have hcoc' : (⟨(c'C v α).1, c'.1.2 v α⟩ : M'.grading n) ∈ M'.gradedCocycles n := by
            apply Subtype.ext
            exact congrArg (fun (f : MatrixSubstCarrier S M') ↦ (f v α).1) hc'd
          obtain ⟨q, hq⟩ := hbij.2 (Submodule.Quotient.mk ⟨_, hcoc'⟩)
          induction q using Submodule.Quotient.induction_on with
          | H c₀ =>
            rw [gradedCohomologyMap_mk, Submodule.Quotient.eq,
              DifferentialGradedModule.mem_gradedCoboundaries] at hq
            obtain ⟨b₀, hb₀⟩ := hq
            have hb₀' : M'.d b₀.1 = φ.toFun c₀.1.1 - (c'C v α).1 := hb₀
            have hc₀d : M.d c₀.1.1 = 0 := congrArg Subtype.val c₀.2
            let c₁ : M.M := MulOpposite.op (T.vertexIdem α.1).val • c₀.1.1
            have hc₁_gr : c₁ ∈ M.grading n := by
              simpa using M.smul_mem n 0 c₀.1.1 (T.vertexIdem α.1).val c₀.1.2 (T.vertexIdem α.1).mem_zero
            have hc₁_coc : (⟨c₁, hc₁_gr⟩ : M.grading n) ∈ M.gradedCocycles n := by
              apply Subtype.ext
              have hl := M.leibniz n 0 c₀.1.1 (T.vertexIdem α.1).val c₀.1.2 (T.vertexIdem α.1).mem_zero
              rw [hc₀d, (T.vertexIdem α.1).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero,
                smul_zero, add_zero] at hl
              exact hl
            let b₁ : M'.M := MulOpposite.op (T.vertexIdem α.1).val • b₀.1
            have hb₁_gr : b₁ ∈ M'.grading (n - 1) := by
              simpa using M'.smul_mem (n - 1) 0 b₀.1 (T.vertexIdem α.1).val b₀.2 (T.vertexIdem α.1).mem_zero
            refine ⟨⟨⟨c₁, hc₁_gr⟩, hc₁_coc⟩, ⟨b₁, hb₁_gr⟩,
              by show MulOpposite.op (T.vertexIdem α.1).val • c₁ = c₁
                 rw [← mul_smul, ← MulOpposite.op_mul, (T.vertexIdem α.1).idem],
              by show MulOpposite.op (T.vertexIdem α.1).val • b₁ = b₁
                 rw [← mul_smul, ← MulOpposite.op_mul, (T.vertexIdem α.1).idem], ?_⟩
            have hl := M'.leibniz (n - 1) 0 b₀.1 (T.vertexIdem α.1).val b₀.2 (T.vertexIdem α.1).mem_zero
            rw [(T.vertexIdem α.1).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero,
              hb₀', smul_sub, ← φ.map_smul, (c'C v α).2] at hl
            exact hl
        choose c b hc_id hb_id hdiff using hex
        refine ⟨Submodule.Quotient.mk
          ⟨⟨fun v α ↦ ⟨(c v α).1.1, hc_id v α⟩, fun v α ↦ (c v α).1.2⟩,
            Subtype.ext <| funext fun v ↦ funext fun α ↦ Subtype.ext <| by
              show M.d (c v α).1.1 = 0
              exact congrArg Subtype.val (c v α).2⟩, ?_⟩
        rw [gradedCohomologyMap_mk, Submodule.Quotient.eq,
          DifferentialGradedModule.mem_gradedCoboundaries]
        refine ⟨⟨fun v α ↦ ⟨(b v α).1, hb_id v α⟩, fun v α ↦ (b v α).2⟩, ?_⟩
        funext v; funext α; apply Subtype.ext
        exact hdiff v α
  have hnat := (gradedCohomologyFunctorIso T.toDGA n).hom.naturality (S.matrixSubstFunctor.map φ)
  have h2 : IsIso (HomologicalComplex.homologyMap
        ((forgetToCochainComplex T.toDGA).map (S.matrixSubstFunctor.map φ)) n ≫
      (gradedCohomologyFunctorIso T.toDGA n).hom.app (S.matrixSubstFunctor.obj M')) := by
    change IsIso ((forgetToCochainComplex T.toDGA ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) n).map
          (S.matrixSubstFunctor.map φ) ≫
      (gradedCohomologyFunctorIso T.toDGA n).hom.app (S.matrixSubstFunctor.obj M'))
    rw [hnat]; infer_instance
  exact IsIso.of_isIso_comp_right
    (HomologicalComplex.homologyMap ((forgetToCochainComplex T.toDGA).map (S.matrixSubstFunctor.map φ)) n)
    ((gradedCohomologyFunctorIso T.toDGA n).hom.app (S.matrixSubstFunctor.obj M'))

/-- Tensoring with `S.P_T` preserves quasi-isomorphisms (`TensorPreservesQuasiIso S.P_T`). -/
theorem tensorPreservesQuasiIso_P_T (S : DGMatrixSubst T) :
    TensorPreservesQuasiIso S.P_T := by
  intro M M' φ hφ
  have h1 : QuasiIso ((forgetToCochainComplex T.toDGA).map (S.matrixSubstFunctor.map φ)) :=
    S.quasiIso_matrixSubstFunctor_map φ hφ
  have hnat := congrArg (forgetToCochainComplex T.toDGA).map ((S.tensorP_TIso).hom.naturality φ)
  simp only [Functor.map_comp] at hnat
  have h2 : QuasiIso ((forgetToCochainComplex T.toDGA).map ((S.tensorP_TIso).hom.app M) ≫
      (forgetToCochainComplex T.toDGA).map (S.matrixSubstFunctor.map φ)) :=
    (quasiIso_iff_comp_left _ _).2 h1
  rw [← hnat] at h2
  exact (quasiIso_iff_comp_right _
    ((forgetToCochainComplex T.toDGA).map ((S.tensorP_TIso).hom.app M'))).1 h2

/-- **Cohomology action of `derivedTensorFunctor S.P_T` in every degree `n : ℤ`:**
`H^n(M ⊗_T^L P_T) ≅ H^n(matrixSubstMod S M)`, where `matrixSubstMod S M` is the explicit
matrix-substituted module with vertex spaces `(v, α) ↦ M · e_{α.1}` and right action by `S`. -/
def cohomology_derivedTensor_P_T_iso (S : DGMatrixSubst T)
    (M : DifferentialGradedModule.{u, u, u} T.toDGA) (n : ℤ) :
    (cohomologyFunctor T.toDGA n).obj
        ((derivedTensorFunctor S.P_T).obj ((toDerivedCategory T.toDGA).obj M)) ≅
      (S.matrixSubstMod M).gradedCohomology n :=
  let e1 : (derivedTensorFunctor S.P_T).obj ((toDerivedCategory T.toDGA).obj M) ≅
      (toDerivedCategory T.toDGA).obj ((tensorCompFunctor S.P_T).obj M) :=
    ((derivedTensorIsoOfPreservesQuasiIso S.P_T S.tensorPreservesQuasiIso_P_T).app
      ((toHomotopyCategory T.toDGA).obj M)) ≪≫
    ((quasiIsomorphisms' T.toDGA).Q.mapIso ((tensorCompFunctor_quotient S.P_T).symm.app M))
  let e2 : (toDerivedCategory T.toDGA).obj ((tensorCompFunctor S.P_T).obj M) ≅
      (toDerivedCategory T.toDGA).obj (S.matrixSubstMod M) :=
    (toDerivedCategory T.toDGA).mapIso (S.tensorP_TIso.app M)
  ((cohomologyFunctor T.toDGA n).mapIso (e1 ≪≫ e2)) ≪≫
    ((cohomologyFunctorIso T.toDGA n).app (S.matrixSubstMod M))

/-- The idempotent endomorphism `x ↦ x · e_i` on the degree-`n` cohomology `H^n(M)`. -/
def cohomologyVertexIdem (M : DifferentialGradedModule.{u, u, u} T.toDGA) (n : ℤ) (i : T.V) :
    (M.gradedCocycles n ⧸ M.gradedCoboundaries n) →ₗ[k]
      (M.gradedCocycles n ⧸ M.gradedCoboundaries n) :=
  Submodule.liftQ _
    { toFun := fun c ↦
        Submodule.Quotient.mk ⟨⟨MulOpposite.op (T.vertexIdem i).val • c.1.1, by
          simpa using M.smul_mem n 0 c.1.1 (T.vertexIdem i).val c.1.2 (T.vertexIdem i).mem_zero⟩, by
          apply Subtype.ext
          have hcd : M.d c.1.1 = 0 := congrArg Subtype.val c.2
          have hl := M.leibniz n 0 c.1.1 (T.vertexIdem i).val c.1.2 (T.vertexIdem i).mem_zero
          rw [hcd, (T.vertexIdem i).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero,
            smul_zero, add_zero] at hl
          exact hl⟩
      map_add' := fun c₁ c₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; apply Subtype.ext; exact smul_add _ _ _
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; apply Subtype.ext; exact smul_comm _ _ _ }
    (fun c hc ↦ by
      rw [DifferentialGradedModule.mem_gradedCoboundaries] at hc
      obtain ⟨b, hb⟩ := hc
      change (Submodule.Quotient.mk _ : M.gradedCocycles n ⧸ M.gradedCoboundaries n) = 0
      rw [Submodule.Quotient.mk_eq_zero, DifferentialGradedModule.mem_gradedCoboundaries]
      refine ⟨⟨MulOpposite.op (T.vertexIdem i).val • b.1, by
        simpa using M.smul_mem (n - 1) 0 b.1 (T.vertexIdem i).val b.2 (T.vertexIdem i).mem_zero⟩, ?_⟩
      have hl := M.leibniz (n - 1) 0 b.1 (T.vertexIdem i).val b.2 (T.vertexIdem i).mem_zero
      rw [(T.vertexIdem i).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hb] at hl
      exact hl)

/-- Vertex-`i` subspace `H^n(M) · e_i ⊆ H^n(M)` as a `k`-submodule. -/
def cohomologyVertexSubmodule (M : DifferentialGradedModule.{u, u, u} T.toDGA) (n : ℤ) (i : T.V) :
    Submodule k (M.gradedCocycles n ⧸ M.gradedCoboundaries n) :=
  LinearMap.ker (cohomologyVertexIdem M n i - LinearMap.id)

/-- Linear equivalence identifying `H^n(matrixSubstMod S M)` with the direct sum of vertex spaces
`Π v (α : CopyIdx T S.mult v), H^n(M) · e_{α.1}`, showing explicitly that `H^n(M ⊗_T^L P_T)`
carries the ordinary matrix substitution on `H^n(M)`. -/
def matrixSubstGradedCohomologyEquiv (S : DGMatrixSubst T)
    (M : DifferentialGradedModule.{u, u, u} T.toDGA) (n : ℤ) :
    ((S.matrixSubstMod M).gradedCocycles n ⧸ (S.matrixSubstMod M).gradedCoboundaries n) ≃ₗ[k]
      ((v : T.V) → (α : CopyIdx T S.mult v) → cohomologyVertexSubmodule M n α.1) := by
  let fwd : ((S.matrixSubstMod M).gradedCocycles n ⧸ (S.matrixSubstMod M).gradedCoboundaries n) →ₗ[k]
      ((v : T.V) → (α : CopyIdx T S.mult v) → cohomologyVertexSubmodule M n α.1) :=
    Submodule.liftQ _
      { toFun := fun c v α ↦
          let cC : MatrixSubstCarrier S M := c.1.1
          ⟨Submodule.Quotient.mk ⟨⟨(cC v α).1, c.1.2 v α⟩,
            Subtype.ext (congrArg (fun (f : MatrixSubstCarrier S M) ↦ (f v α).1) (congrArg Subtype.val c.2))⟩,
           by
            rw [cohomologyVertexSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
              sub_eq_zero]
            show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
            congr 1; apply Subtype.ext; apply Subtype.ext; exact (cC v α).2⟩
        map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      (fun c hc ↦ by
        rw [DifferentialGradedModule.mem_gradedCoboundaries] at hc
        obtain ⟨b, hb⟩ := hc
        let bC : MatrixSubstCarrier S M := b.1
        funext v; funext α; apply Subtype.ext
        show (Submodule.Quotient.mk _ : M.gradedCocycles n ⧸ M.gradedCoboundaries n) = 0
        rw [Submodule.Quotient.mk_eq_zero, DifferentialGradedModule.mem_gradedCoboundaries]
        refine ⟨⟨(bC v α).1, b.2 v α⟩, ?_⟩
        exact congrArg (fun (f : MatrixSubstCarrier S M) ↦ (f v α).1) hb)
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H c =>
      let cC : MatrixSubstCarrier S M := c.1.1
      rw [Submodule.Quotient.mk_eq_zero, DifferentialGradedModule.mem_gradedCoboundaries]
      have hex : ∀ (v : T.V) (α : CopyIdx T S.mult v),
          ∃ b : M.grading (n - 1),
            MulOpposite.op (T.vertexIdem α.1).val • b.1 = b.1 ∧ M.d b.1 = (cC v α).1 := fun v α ↦ by
        have h0 : (Submodule.Quotient.mk ⟨⟨(cC v α).1, c.1.2 v α⟩,
            Subtype.ext (congrArg (fun (f : MatrixSubstCarrier S M) ↦ (f v α).1)
              (congrArg Subtype.val c.2))⟩ : M.gradedCocycles n ⧸ M.gradedCoboundaries n) = 0 :=
          congrArg (fun (g : (v : T.V) → (α : CopyIdx T S.mult v) → cohomologyVertexSubmodule M n α.1) ↦
            (g v α).1) hz
        rw [Submodule.Quotient.mk_eq_zero, DifferentialGradedModule.mem_gradedCoboundaries] at h0
        obtain ⟨b₀, hb₀⟩ := h0
        refine ⟨⟨MulOpposite.op (T.vertexIdem α.1).val • b₀.1, by
            simpa using M.smul_mem (n - 1) 0 b₀.1 (T.vertexIdem α.1).val b₀.2 (T.vertexIdem α.1).mem_zero⟩,
          by rw [← mul_smul, ← MulOpposite.op_mul, (T.vertexIdem α.1).idem], ?_⟩
        have hl := M.leibniz (n - 1) 0 b₀.1 (T.vertexIdem α.1).val b₀.2 (T.vertexIdem α.1).mem_zero
        rw [(T.vertexIdem α.1).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hb₀] at hl
        exact hl.trans (cC v α).2
      choose b hb_id hb_d using hex
      refine ⟨⟨fun v α ↦ ⟨(b v α).1, hb_id v α⟩, fun v α ↦ (b v α).2⟩, ?_⟩
      funext v; funext α; apply Subtype.ext
      exact hb_d v α
  · intro g
    have hex : ∀ (v : T.V) (α : CopyIdx T S.mult v),
        ∃ c : M.gradedCocycles n,
          MulOpposite.op (T.vertexIdem α.1).val • c.1.1 = c.1.1 ∧
          Submodule.Quotient.mk c = (g v α).1 := fun v α ↦ by
      obtain ⟨c₀, hc₀⟩ := Submodule.Quotient.mk_surjective _ (g v α).1
      have hc₀d : M.d c₀.1.1 = 0 := congrArg Subtype.val c₀.2
      refine ⟨⟨⟨MulOpposite.op (T.vertexIdem α.1).val • c₀.1.1, by
          simpa using M.smul_mem n 0 c₀.1.1 (T.vertexIdem α.1).val c₀.1.2 (T.vertexIdem α.1).mem_zero⟩,
          Subtype.ext <| by
            have hl := M.leibniz n 0 c₀.1.1 (T.vertexIdem α.1).val c₀.1.2 (T.vertexIdem α.1).mem_zero
            rw [hc₀d, (T.vertexIdem α.1).d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero,
              smul_zero, add_zero] at hl
            exact hl⟩,
        by rw [← mul_smul, ← MulOpposite.op_mul, (T.vertexIdem α.1).idem], ?_⟩
      have hgmem : (g v α).1 ∈ LinearMap.ker (cohomologyVertexIdem M n α.1 - LinearMap.id) := (g v α).2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, ← hc₀] at hgmem
      exact hgmem.trans hc₀
    choose c hc_id hc_eq using hex
    refine ⟨Submodule.Quotient.mk
      ⟨⟨fun v α ↦ ⟨(c v α).1.1, hc_id v α⟩, fun v α ↦ (c v α).1.2⟩,
        Subtype.ext <| funext fun v ↦ funext fun α ↦ Subtype.ext <| by
          show M.d (c v α).1.1 = 0
          exact congrArg Subtype.val (c v α).2⟩, ?_⟩
    funext v; funext α; apply Subtype.ext
    exact hc_eq v α

/-! #### 4C. Derived adjunction `derivedTensorFunctor S.P_T_dual ⊣ derivedTensorFunctor S.P_T` -/

/-- Left action of `T` on `S.P_T_dual` acts by `S.dualLeftAction`. -/
lemma P_T_dual_leftAct (S : DGMatrixSubst T) (n q : ℤ) (x : T.toDGA.grading n)
    (y : S.P_T_dual.rightModule.grading q) :
    let yact : DualCarrier S :=
      (((S.P_T_dual.leftAction.val.action n x).v q (q + n) (by omega) y).1)
    yact = S.dualLeftAction x.1 y.1 := by
  unfold P_T_dual
  exact mkBimoduleOfLeftModule_leftAct S.dualRightMod S.dualLeftModule _ _ _ _ n q x y

/-- Balanced bilinear map defining the counit `matrixSubstMod S N ⊗_T P_T^∨ → N`. -/
def dualCounitBlm (S : DGMatrixSubst T) (N : DifferentialGradedModule.{u, u, u} T.toDGA) :
    BalancedBilinearMap (S.matrixSubstMod N) S.P_T_dual N :=
  let toDual : S.P_T_dual.rightModule.M → DualCarrier S := fun x ↦ x
  let toMS : (S.matrixSubstMod N).M → MatrixSubstCarrier S N := fun x ↦ x
  let fLin : (S.matrixSubstMod N).M →ₗ[k] S.P_T_dual.rightModule.M →ₗ[k] N.M :=
    LinearMap.mk₂ k
      (fun f y ↦ ∑ v : T.V, ∑ α : CopyIdx T S.mult v, MulOpposite.op (toDual y v α).1 • (toMS f v α).1)
      (fun f₁ f₂ y ↦ by
        have hadd : ∀ v α, (toMS (f₁ + f₂) v α).1 = (toMS f₁ v α).1 + (toMS f₂ v α).1 := fun _ _ ↦ rfl
        simp_rw [hadd, smul_add, Finset.sum_add_distrib])
      (fun c f y ↦ by
        have hsm : ∀ v α, (toMS (c • f) v α).1 = c • (toMS f v α).1 := fun _ _ ↦ rfl
        simp_rw [hsm, smul_comm _ c, Finset.smul_sum])
      (fun f y₁ y₂ ↦ by
        have hadd : ∀ v α, (toDual (y₁ + y₂) v α).1 = (toDual y₁ v α).1 + (toDual y₂ v α).1 :=
          fun _ _ ↦ rfl
        simp_rw [hadd, MulOpposite.op_add, add_smul, Finset.sum_add_distrib])
      (fun c f y ↦ by
        have hsm : ∀ v α, (toDual (c • y) v α).1 = c • (toDual y v α).1 := fun _ _ ↦ rfl
        simp_rw [hsm, MulOpposite.op_smul, smul_assoc, Finset.smul_sum])
  { toLinearMap := fLin
    map_grading := fun p q f y ↦
      Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun α _ ↦
        N.smul_mem p q (toMS f.1 v α).1 (toDual y.1 v α).1 (f.2 v α) (y.2 v α)
    map_d := fun p f y ↦ by
      show N.d (∑ v : T.V, ∑ α : CopyIdx T S.mult v, MulOpposite.op (toDual y v α).1 • (toMS f.1 v α).1) =
        (∑ v : T.V, ∑ α : CopyIdx T S.mult v, MulOpposite.op (toDual y v α).1 • N.d (toMS f.1 v α).1) +
        (p.negOnePow : ℤ) • (∑ v : T.V, ∑ α : CopyIdx T S.mult v,
          MulOpposite.op (T.toDGA.d (toDual y v α).1) • (toMS f.1 v α).1)
      induction y using DirectSum.Decomposition.inductionOn S.P_T_dual.rightModule.grading with
      | zero =>
        have h0 : ∀ v α, (toDual (0 : S.P_T_dual.rightModule.M) v α).1 = 0 := fun _ _ ↦ rfl
        simp only [h0, map_zero, MulOpposite.op_zero, zero_smul, Finset.sum_const_zero,
          smul_zero, add_zero]
      | add y₁ y₂ h₁ h₂ =>
        have hadd : ∀ v α, (toDual (y₁ + y₂) v α).1 = (toDual y₁ v α).1 + (toDual y₂ v α).1 :=
          fun _ _ ↦ rfl
        simp_rw [hadd, map_add, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
        rw [map_add, smul_add, h₁, h₂]; abel
      | @homogeneous q y =>
        rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦
          N.leibniz p q (toMS f.1 v α).1 (toDual y.1 v α).1 (f.2 v α) (y.2 v α)
    balance := fun p q n f y x ↦ by
      let xP : PathAlg k T.toFreeGradedQuiver := x.1
      let yact : DualCarrier S :=
        toDual ((((S.P_T_dual.leftAction.val.action n x).v q (q + n) (by omega) y).1))
      have hact : ∀ u α, (yact u α).1 =
          ∑ v : T.V, ∑ β : CopyIdx T S.mult v,
            S.toMatrixRep.evalEntry u v α β xP * (toDual y.1 v β).1 := fun u α ↦ by
        have h := S.P_T_dual_leftAct n q x y
        exact congrArg (fun (g : DualCarrier S) ↦ (g u α).1) h
      show (∑ v : T.V, ∑ β : CopyIdx T S.mult v,
          MulOpposite.op (toDual y.1 v β).1 •
            (∑ u : T.V, ∑ α : CopyIdx T S.mult u,
              MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (toMS f.1 u α).1)) =
        ∑ u : T.V, ∑ α : CopyIdx T S.mult u, MulOpposite.op (yact u α).1 • (toMS f.1 u α).1
      simp_rw [hact, op_sum_smul, MulOpposite.op_mul, mul_smul, Finset.smul_sum]
      trans (∑ v : T.V, ∑ u : T.V, ∑ β : CopyIdx T S.mult v, ∑ α : CopyIdx T S.mult u,
          MulOpposite.op (toDual y.1 v β).1 •
            (MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (toMS f.1 u α).1))
      · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        trans (∑ v : T.V, ∑ α : CopyIdx T S.mult u, ∑ β : CopyIdx T S.mult v,
            MulOpposite.op (toDual y.1 v β).1 •
              (MulOpposite.op (S.toMatrixRep.evalEntry u v α β xP) • (toMS f.1 u α).1))
        · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
    map_right := fun f y x ↦ by
      show (∑ v : T.V, ∑ α : CopyIdx T S.mult v,
          MulOpposite.op ((toDual y v α).1 * x) • (toMS f v α).1) =
        MulOpposite.op x • (∑ v : T.V, ∑ α : CopyIdx T S.mult v,
          MulOpposite.op (toDual y v α).1 • (toMS f v α).1)
      simp_rw [MulOpposite.op_mul, mul_smul, Finset.smul_sum] }

/-- Ordinary dg-module adjunction `(- ⊗_T P_T^∨) ⊣ matrixSubstFunctor S`. -/
def tensorDualAdjMatrixSubst (S : DGMatrixSubst T) :
    tensorCompFunctor S.P_T_dual ⊣ S.matrixSubstFunctor := by
  let unitComp (M : DifferentialGradedModule.{u, u, u} T.toDGA) :
      M ⟶ S.matrixSubstMod ((tensorCompFunctor S.P_T_dual).obj M) :=
    let pure : M.M →ₗ[k] DualCarrier S →ₗ[k] ((tensorCompFunctor S.P_T_dual).obj M).M :=
      ((tensorDGFunctor S.P_T_dual).pure M).toLinearMap
    let unitC : M.M →ₗ[k] MatrixSubstCarrier S ((tensorCompFunctor S.P_T_dual).obj M) :=
      { toFun := fun m v α ↦
          ⟨pure m (S.basisElemDual v α), by
            show MulOpposite.op (T.vertexIdem α.1).val • pure m (S.basisElemDual v α) = _
            have hpr : pure m (S.dualRightModule.smul (MulOpposite.op (T.vertexIdem α.1).val) (S.basisElemDual v α)) =
                MulOpposite.op (T.vertexIdem α.1).val • pure m (S.basisElemDual v α) :=
              ((tensorDGFunctor S.P_T_dual).pure M).map_right m (S.basisElemDual v α) (T.vertexIdem α.1).val
            rw [← hpr]
            congr 1; funext w; funext β; apply Subtype.ext
            by_cases h : (⟨w, β⟩ : Σ u, CopyIdx T S.mult u) = ⟨v, α⟩
            · cases h
              show (S.basisElemDual v α v α).1 * (T.vertexIdem α.1).val = (S.basisElemDual v α v α).1
              rw [basisElemDual_apply_self, (T.vertexIdem α.1).idem]
            · show (S.basisElemDual v α w β).1 * (T.vertexIdem α.1).val = (S.basisElemDual v α w β).1
              rw [S.basisElemDual_apply_ne h]; exact zero_mul _⟩
        map_add' := fun m₁ m₂ ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <| by
          show pure (m₁ + m₂) (S.basisElemDual v α) =
            pure m₁ (S.basisElemDual v α) + pure m₂ (S.basisElemDual v α)
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun c m ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <| by
          show pure (c • m) (S.basisElemDual v α) = c • pure m (S.basisElemDual v α)
          rw [map_smul, LinearMap.smul_apply] }
    { toFun := unitC
      map_smul := fun m x ↦ funext fun v ↦ funext fun β ↦ Subtype.ext <| by
        show pure (MulOpposite.op x • m) (S.basisElemDual v β) =
          ∑ u : T.V, ∑ α : CopyIdx T S.mult u,
            MulOpposite.op (S.toMatrixRep.evalEntry u v α β x) • pure m (S.basisElemDual u α)
        have hbal : pure (MulOpposite.op x • m) (S.basisElemDual v β) =
            pure m (S.dualLeftAction x (S.basisElemDual v β)) := by
          induction m using DirectSum.Decomposition.inductionOn M.grading with
          | zero => simp
          | add m₁ m₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
          | @homogeneous p m =>
            induction x using DirectSum.Decomposition.inductionOn T.toDGA.grading with
            | zero =>
              rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply]
              have hz : S.dualLeftAction 0 (S.basisElemDual v β) = 0 :=
                S.dualLeftModule.zero_smul _
              rw [hz, map_zero]
            | add x₁ x₂ h₁ h₂ =>
              rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, h₁, h₂, ← map_add]
              congr 1; exact (S.dualLeftModule.add_smul x₁ x₂ _).symm
            | @homogeneous n x =>
              have hb := ((tensorDGFunctor S.P_T_dual).pure M).balance p 0 n m
                ⟨S.basisElemDual v β, S.basisElemDual_mem_zero v β⟩ x
              have hact := S.P_T_dual_leftAct n 0 x
                ⟨S.basisElemDual v β, S.basisElemDual_mem_zero v β⟩
              exact hb.trans (congrArg (pure m.1) hact)
        rw [hbal, S.dualLeftAction_basisElemDual, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        exact ((tensorDGFunctor S.P_T_dual).pure M).map_right m (S.basisElemDual u α) _
      map_grading := fun n m hm ↦ by
        intro v α
        have h := ((tensorDGFunctor S.P_T_dual).pure M).map_grading n 0 ⟨m, hm⟩
          ⟨S.basisElemDual v α, S.basisElemDual_mem_zero v α⟩
        rw [add_zero] at h
        exact h
      map_d := LinearMap.ext fun m ↦ funext fun v ↦ funext fun α ↦ Subtype.ext <| by
        show pure (M.d m) (S.basisElemDual v α) =
          ((tensorCompFunctor S.P_T_dual).obj M).d (pure m (S.basisElemDual v α))
        induction m using DirectSum.Decomposition.inductionOn M.grading with
        | zero => simp
        | add m₁ m₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | @homogeneous p m =>
          have hd := ((tensorDGFunctor S.P_T_dual).pure M).map_d p m (S.basisElemDual v α)
          have hdb : S.P_T_dual.rightModule.d (S.basisElemDual v α) = 0 := S.basisElemDual_d v α
          rw [hdb, map_zero, smul_zero, add_zero] at hd
          exact hd.symm }
  let counitComp (N : DifferentialGradedModule.{u, u, u} T.toDGA) :
      (tensorCompFunctor S.P_T_dual).obj (S.matrixSubstMod N) ⟶ N :=
    ((tensorDGFunctor S.P_T_dual).universal (S.matrixSubstMod N) N (S.dualCounitBlm N)).choose
  have hcounit_pure : ∀ (N : DifferentialGradedModule.{u, u, u} T.toDGA)
      (f : MatrixSubstCarrier S N) (y : DualCarrier S),
      (counitComp N).toFun (((tensorDGFunctor S.P_T_dual).pure (S.matrixSubstMod N)).toLinearMap f y) =
        ∑ v : T.V, ∑ α : CopyIdx T S.mult v, MulOpposite.op (y v α).1 • (f v α).1 :=
    fun N f y ↦ ((tensorDGFunctor S.P_T_dual).universal (S.matrixSubstMod N) N (S.dualCounitBlm N)).choose_spec.1 f y
  refine
    { unit :=
        { app := unitComp
          naturality := fun {M M'} φ ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun m ↦
            funext fun v ↦ funext fun α ↦ Subtype.ext <| by
              show (((tensorDGFunctor S.P_T_dual).pure M').toLinearMap (φ.toFun m) (S.basisElemDual v α)) =
                ((tensorCompFunctor S.P_T_dual).map φ).toFun
                  (((tensorDGFunctor S.P_T_dual).pure M).toLinearMap m (S.basisElemDual v α))
              exact (tensorCompFunctor_map_pure' S.P_T_dual φ m (S.basisElemDual v α)).symm }
      counit :=
        { app := counitComp
          naturality := fun {N N'} ψ ↦ by
            refine tensorObj_hom_ext S.P_T_dual (S.matrixSubstMod N) _ _ fun f y ↦ ?_
            have hL := hcounit_pure N' ((S.matrixSubstMap ψ).toFun f) y
            have hR := hcounit_pure N f y
            change (counitComp N').toFun (((tensorCompFunctor S.P_T_dual).map (S.matrixSubstMap ψ)).toFun
                (((tensorDGFunctor S.P_T_dual).pure (S.matrixSubstMod N)).toLinearMap f y)) =
              ψ.toFun ((counitComp N).toFun
                (((tensorDGFunctor S.P_T_dual).pure (S.matrixSubstMod N)).toLinearMap f y))
            rw [tensorCompFunctor_map_pure']
            refine hL.trans ?_
            rw [hR, map_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun α _ ↦ (ψ.map_smul _ _).symm }
      left_triangle_components := fun M ↦ by
        refine tensorObj_hom_ext S.P_T_dual M _ _ fun m y ↦ ?_
        let pure : M.M →ₗ[k] DualCarrier S →ₗ[k] ((tensorCompFunctor S.P_T_dual).obj M).M :=
          ((tensorDGFunctor S.P_T_dual).pure M).toLinearMap
        let yD : DualCarrier S := y
        change (counitComp ((tensorCompFunctor S.P_T_dual).obj M)).toFun
            (((tensorCompFunctor S.P_T_dual).map (unitComp M)).toFun
              (((tensorDGFunctor S.P_T_dual).pure M).toLinearMap m yD)) = pure m yD
        rw [tensorCompFunctor_map_pure']
        refine (hcounit_pure ((tensorCompFunctor S.P_T_dual).obj M) ((unitComp M).toFun m) yD).trans ?_
        show (∑ v : T.V, ∑ α : CopyIdx T S.mult v,
            MulOpposite.op (yD v α).1 • pure m (S.basisElemDual v α)) = pure m yD
        have hstep : ∀ v (α : CopyIdx T S.mult v),
            MulOpposite.op (yD v α).1 • pure m (S.basisElemDual v α) =
              pure m (S.dualRightModule.smul (MulOpposite.op (yD v α).1) (S.basisElemDual v α)) :=
          fun v α ↦ (((tensorDGFunctor S.P_T_dual).pure M).map_right m (S.basisElemDual v α) (yD v α).1).symm
        simp_rw [hstep, ← map_sum]
        exact congrArg (pure m) (S.dualCarrier_eq_sum_basisElemDual yD).symm
      right_triangle_components := fun N ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun f ↦
        funext fun w ↦ funext fun γ ↦ Subtype.ext <| by
          let f' : MatrixSubstCarrier S N := f
          change (counitComp N).toFun
              (((tensorDGFunctor S.P_T_dual).pure (S.matrixSubstMod N)).toLinearMap f' (S.basisElemDual w γ)) =
            (f' w γ).1
          rw [hcounit_pure, Finset.sum_eq_single w, Finset.sum_eq_single γ,
            basisElemDual_apply_self, (f' w γ).2]
          · intro α _ hα
            have hne : (⟨w, α⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨w, γ⟩ := fun h ↦ hα (by cases h; rfl)
            rw [S.basisElemDual_apply_ne hne]; exact zero_smul _ _
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro v _ hv
            refine Finset.sum_eq_zero fun α _ ↦ ?_
            have hne : (⟨v, α⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨w, γ⟩ := fun h ↦ hv (congrArg Sigma.fst h)
            rw [S.basisElemDual_apply_ne hne]; exact zero_smul _ _
          · intro h; exact absurd (Finset.mem_univ _) h }

lemma tensorDualAdjMatrixSubst_counit_pure (S : DGMatrixSubst T)
    (N : DifferentialGradedModule.{u, u, u} T.toDGA)
    (f : MatrixSubstCarrier S N) (y : DualCarrier S) :
    (S.tensorDualAdjMatrixSubst.counit.app N).toFun
        (((tensorDGFunctor S.P_T_dual).pure (S.matrixSubstMod N)).toLinearMap f y) =
      ∑ v : T.V, ∑ α : CopyIdx T S.mult v, MulOpposite.op (y v α).1 • (f v α).1 := by
  dsimp only [tensorDualAdjMatrixSubst]
  exact ((tensorDGFunctor S.P_T_dual).universal (S.matrixSubstMod N) N (S.dualCounitBlm N)).choose_spec.1 f y

/-- Ordinary dg-module adjunction `(- ⊗_T P_T^∨) ⊣ (- ⊗_T P_T)`. -/
def tensorDualAdjP_T (S : DGMatrixSubst T) :
    tensorCompFunctor S.P_T_dual ⊣ tensorCompFunctor S.P_T :=
  S.tensorDualAdjMatrixSubst.ofNatIsoRight S.tensorP_TIso.symm

/-- Homotopy-category adjunction `tensorHomotopyFunctor S.P_T_dual ⊣ tensorHomotopyFunctor S.P_T`,
obtained by descending `S.tensorDualAdjP_T` along `toHomotopyCategory T.toDGA`. -/
def homotopyAdj (S : DGMatrixSubst T) :
    tensorHomotopyFunctor S.P_T_dual ⊣ tensorHomotopyFunctor S.P_T := by
  let Q := toHomotopyCategory T.toDGA
  let G := tensorCompFunctor S.P_T_dual
  let F := tensorCompFunctor S.P_T
  let G' := tensorHomotopyFunctor S.P_T_dual
  let F' := tensorHomotopyFunctor S.P_T
  let eG : G ⋙ Q ≅ Q ⋙ G' := tensorCompFunctor_quotient S.P_T_dual
  let eF : F ⋙ Q ≅ Q ⋙ F' := tensorCompFunctor_quotient S.P_T
  let ηAux : Q ⋙ 𝟭 (HomotopyCategory T.toDGA) ⟶ Q ⋙ (G' ⋙ F') :=
    Functor.whiskerRight S.tensorDualAdjP_T.unit Q ≫
      (Functor.associator G F Q).hom ≫
      Functor.whiskerLeft G eF.hom ≫
      (Functor.associator G Q F').inv ≫
      Functor.whiskerRight eG.hom F' ≫
      (Functor.associator Q G' F').hom
  let εAux : Q ⋙ (F' ⋙ G') ⟶ Q ⋙ 𝟭 (HomotopyCategory T.toDGA) :=
    (Functor.associator Q F' G').inv ≫
      Functor.whiskerRight eF.inv G' ≫
      (Functor.associator F Q G').hom ≫
      Functor.whiskerLeft F eG.inv ≫
      (Functor.associator F G Q).inv ≫
      Functor.whiskerRight S.tensorDualAdjP_T.counit Q
  let η : 𝟭 (HomotopyCategory T.toDGA) ⟶ G' ⋙ F' :=
    CategoryTheory.Quotient.natTransLift (homotopyRel T.toDGA) ηAux
  let ε : F' ⋙ G' ⟶ 𝟭 (HomotopyCategory T.toDGA) :=
    CategoryTheory.Quotient.natTransLift (homotopyRel T.toDGA) εAux
  refine
    { unit := η
      counit := ε
      left_triangle_components := fun X ↦ by
        obtain ⟨M, rfl⟩ : ∃ M, Q.obj M = X := ⟨X.as, rfl⟩
        have hη : η.app (Q.obj M) =
            Q.map (S.tensorDualAdjP_T.unit.app M) ≫ eF.hom.app (G.obj M) ≫
              F'.map (eG.hom.app M) := by
          change ηAux.app M = _
          simp only [ηAux, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
            Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.id_obj,
            Category.id_comp, Category.comp_id]
          exact congrArg (Q.map (S.tensorDualAdjP_T.unit.app M) ≫ ·) (Category.id_comp _)
        have hε : ∀ N, ε.app (Q.obj N) =
            G'.map (eF.inv.app N) ≫ eG.inv.app (F.obj N) ≫
              Q.map (S.tensorDualAdjP_T.counit.app N) := fun N ↦ by
          change εAux.app N = _
          simp [εAux]
        change G'.map (η.app (Q.obj M)) ≫ ε.app (G'.obj (Q.obj M)) = 𝟙 _
        rw [hη]
        have hnatε := ε.naturality (eG.hom.app M)
        have hε_eq : ε.app (G'.obj (Q.obj M)) =
            G'.map (F'.map (eG.inv.app M)) ≫ ε.app (Q.obj (G.obj M)) ≫ eG.hom.app M := by
          have := congrArg (fun f ↦ G'.map (F'.map (eG.inv.app M)) ≫ f) hnatε
          dsimp only [Functor.comp_map, Functor.id_map] at this
          rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
            F'.map_id, G'.map_id, Category.id_comp] at this
          exact this
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hε_eq,
          ← Category.assoc (G'.map (F'.map (eG.hom.app M))), ← Functor.map_comp,
          ← Functor.map_comp, Iso.hom_inv_id_app, F'.map_id, G'.map_id,
          Category.id_comp, hε (G.obj M)]
        simp only [Category.assoc]
        rw [← G'.map_comp_assoc (eF.hom.app (G.obj M)),
          Iso.hom_inv_id_app, G'.map_id, Category.id_comp]
        have hnatG : G'.map (Q.map (S.tensorDualAdjP_T.unit.app M)) ≫ eG.inv.app (F.obj (G.obj M)) =
            eG.inv.app M ≫ Q.map (G.map (S.tensorDualAdjP_T.unit.app M)) :=
          eG.inv.naturality (S.tensorDualAdjP_T.unit.app M)
        rw [reassoc_of% hnatG, ← Q.map_comp_assoc, S.tensorDualAdjP_T.left_triangle_components M,
          Q.map_id, Category.id_comp, Iso.inv_hom_id_app]; rfl
      right_triangle_components := fun X ↦ by
        obtain ⟨N, rfl⟩ : ∃ N, Q.obj N = X := ⟨X.as, rfl⟩
        have hη : ∀ M, η.app (Q.obj M) =
            Q.map (S.tensorDualAdjP_T.unit.app M) ≫ eF.hom.app (G.obj M) ≫
              F'.map (eG.hom.app M) := fun M ↦ by
          change ηAux.app M = _
          simp only [ηAux, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
            Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.id_obj,
            Category.id_comp, Category.comp_id]
          exact congrArg (Q.map (S.tensorDualAdjP_T.unit.app M) ≫ ·) (Category.id_comp _)
        have hε : ε.app (Q.obj N) =
            G'.map (eF.inv.app N) ≫ eG.inv.app (F.obj N) ≫
              Q.map (S.tensorDualAdjP_T.counit.app N) := by
          change εAux.app N = _
          simp [εAux]
        change η.app (F'.obj (Q.obj N)) ≫ F'.map (ε.app (Q.obj N)) = 𝟙 _
        rw [hε]
        have hnatη := η.naturality (eF.inv.app N)
        have hη_eq : η.app (F'.obj (Q.obj N)) =
            eF.inv.app N ≫ η.app (Q.obj (F.obj N)) ≫ F'.map (G'.map (eF.hom.app N)) := by
          have := congrArg (fun f ↦ f ≫ F'.map (G'.map (eF.hom.app N))) hnatη
          dsimp only [Functor.comp_map, Functor.id_map] at this
          simp only [Category.assoc, ← F'.map_comp, ← G'.map_comp, Iso.inv_hom_id_app,
            G'.map_id, F'.map_id] at this
          exact (Category.comp_id _).symm.trans this.symm
        rw [hη_eq, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          ← Category.assoc (F'.map (G'.map (eF.hom.app N))), ← Functor.map_comp,
          ← Functor.map_comp, Iso.hom_inv_id_app, G'.map_id, F'.map_id,
          Category.id_comp, hη (F.obj N)]
        have hnatF : eF.hom.app (G.obj (F.obj N)) ≫ F'.map (eG.hom.app (F.obj N)) ≫
            F'.map (eG.inv.app (F.obj N)) = eF.hom.app (G.obj (F.obj N)) := by
          simp [← F'.map_comp]
        rw [Category.assoc, Category.assoc, reassoc_of% hnatF]
        have hnatF2 : eF.hom.app (G.obj (F.obj N)) ≫ F'.map (Q.map (S.tensorDualAdjP_T.counit.app N)) =
            Q.map (F.map (S.tensorDualAdjP_T.counit.app N)) ≫ eF.hom.app N :=
          (eF.hom.naturality (S.tensorDualAdjP_T.counit.app N)).symm
        rw [hnatF2, ← Q.map_comp_assoc, S.tensorDualAdjP_T.right_triangle_components N]
        rw [show Q.map (𝟙 (F.obj N)) = 𝟙 (Q.obj (F.obj N)) from Q.map_id (F.obj N)]
        exact (congrArg (eF.inv.app N ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id_app eF N) }

/-- Explicit formula for the counit of `S.homotopyAdj` at `(toHomotopyCategory T.toDGA).obj N`. -/
lemma homotopyAdj_counit_app (S : DGMatrixSubst T) (N : DifferentialGradedModule.{u, u, u} T.toDGA) :
    S.homotopyAdj.counit.app ((toHomotopyCategory T.toDGA).obj N) =
      (tensorHomotopyFunctor S.P_T_dual).map ((tensorCompFunctor_quotient S.P_T).inv.app N) ≫
        (tensorCompFunctor_quotient S.P_T_dual).inv.app ((tensorCompFunctor S.P_T).obj N) ≫
        (toHomotopyCategory T.toDGA).map (S.tensorDualAdjP_T.counit.app N) := by
  change (((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (tensorCompFunctor_quotient S.P_T).inv (tensorHomotopyFunctor S.P_T_dual) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (tensorCompFunctor S.P_T) (tensorCompFunctor_quotient S.P_T_dual).inv ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight S.tensorDualAdjP_T.counit (toHomotopyCategory T.toDGA)).app N) = _
  simp

/-- **Derived adjunction `derivedTensorFunctor S.P_T_dual ⊣ derivedTensorFunctor S.P_T`** on `D(T)`. -/
def derivedAdj (S : DGMatrixSubst T) :
    derivedTensorFunctor S.P_T_dual ⊣ derivedTensorFunctor S.P_T := by
  let W := quasiIsomorphisms' T.toDGA
  let L := W.Q
  let α : L ⋙ derivedTensorFunctor S.P_T_dual ⟶ tensorHomotopyFunctor S.P_T_dual ⋙ L :=
    derivedTensorFunctorCounit S.P_T_dual
  let eF : L ⋙ derivedTensorFunctor S.P_T ≅ tensorHomotopyFunctor S.P_T ⋙ L :=
    derivedTensorIsoOfPreservesQuasiIso S.P_T S.tensorPreservesQuasiIso_P_T
  let β : tensorHomotopyFunctor S.P_T ⋙ L ⟶ L ⋙ derivedTensorFunctor S.P_T := eF.inv
  haveI : (derivedTensorFunctor S.P_T).IsRightDerivedFunctor β W :=
    Functor.isRightDerivedFunctor_of_inverts W (derivedTensorFunctor S.P_T) eF
  haveI : (derivedTensorFunctor S.P_T_dual ⋙ derivedTensorFunctor S.P_T).IsLeftDerivedFunctor
      ((Functor.associator L (derivedTensorFunctor S.P_T_dual) (derivedTensorFunctor S.P_T)).inv ≫
        Functor.whiskerRight α (derivedTensorFunctor S.P_T)) W :=
    Functor.isLeftDerivedFunctor_comp_of_resolutions W α (derivedTensorFunctor S.P_T)
      (exists_resolution_map_bijective T.toDGA)
  haveI : (derivedTensorFunctor S.P_T_dual).IsLeftAdjoint :=
    (derivedTensorFunctor_adj_derivedHomFunctor S.P_T_dual).isLeftAdjoint
  exact S.homotopyAdj.derived W W α β

end DGMatrixSubst

end DGMatrixSubstSection

end GorensteinSymmetry.Part23
