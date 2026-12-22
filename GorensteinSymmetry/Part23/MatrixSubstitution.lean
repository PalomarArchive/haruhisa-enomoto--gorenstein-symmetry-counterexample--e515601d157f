module

public import GorensteinSymmetry.Part23.DiagonalComparison

/-! # The counit and the reduced diagonal criterion -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

variable {k : Type u} [Field k]

/-- To prove that a homogeneous cell lies in a submodule it suffices to
check homogeneous pure tensors of the prescribed total degree. -/
lemma gradedCell_mem {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (V : Submodule k (CellCarrier T R_L R_R))
    (n : ℤ) (z : CellCarrier T R_L R_R) (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n)
    (h₀ : ∀ v α β, ∀ {i j : ℤ} {a : B_L.A} {b : B_R.A},
      a ∈ B_L.grading i → b ∈ B_R.grading j → i + j = n - 0 →
      cell0 (R_L := R_L) (R_R := R_R) v α β a b ∈ V)
    (h₁ : ∀ g α β, ∀ {i j : ℤ} {a : B_L.A} {b : B_R.A},
      a ∈ B_L.grading i → b ∈ B_R.grading j → i + j = n - (T.deg g - 1) →
      cell1 (R_L := R_L) (R_R := R_R) g α β a b ∈ V) :
    z ∈ V := by
  have hid (x : CellCarrier T R_L R_R) :
      cellLift R_L R_R (cell0Pair R_L R_R) (cell1Pair R_L R_R) x = x := by
    induction x using cellCarrier_induction with
    | h0 => exact map_zero _
    | hadd x y hx hy => rw [map_add, hx, hy]
    | hc0 => rw [cellLift_cell0, cell0Pair_apply, cell0_idem_left, cell0_idem_right]
    | hc1 => rw [cellLift_cell1, cell1Pair_apply, cell1_idem_left, cell1_idem_right]
  rw [← hid z]
  exact cellLift_mem R_L R_R _ _ V n z hz h₀ h₁

namespace DGMatrixSubst

variable {T : FreeGradedQuiverDGA k}

/-! #### Resolution of `P_T` and exact counit comparison on shifts of `T` -/

/-- Explicit cell resolution of `S.P_T` as a `(T, T)`-bimodule: `CellBimodule T S.toMatrixRep (ofHom id)`. -/
abbrev leftDiagRes (S : DGMatrixSubst T) : DifferentialGraded.Bimodule T.toDGA T.toDGA :=
  CellBimodule T (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA))
    (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA))

/-- Augmentation `S.leftDiagRes.rightModule ⟶ S.P_T.rightModule`. -/
def leftDiagAug (S : DGMatrixSubst T) : S.leftDiagRes.rightModule ⟶ S.P_T.rightModule :=
  cellAug (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA))

theorem quasiIso_leftDiagAug (S : DGMatrixSubst T) :
    QuasiIso ((forgetToCochainComplex T.toDGA).map S.leftDiagAug) :=
  quasiIso_cellAug (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA))

/-- Canonical isomorphism `S.matrixSubstMod (regularModule T.toDGA) ≅ S.P_T.rightModule`. -/
def matrixSubstRegularIso (S : DGMatrixSubst T) :
    S.matrixSubstMod (regularModule T.toDGA) ≅ S.P_T.rightModule := by
  let fwd : S.matrixSubstMod (regularModule T.toDGA) ⟶ S.P_T.rightModule :=
    { toFun :=
        { toFun := fun f v α ↦ ⟨(f v α).1, (f v α).2⟩
          map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
          map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      map_smul := fun f x ↦ funext fun v ↦ funext fun β ↦ Subtype.ext rfl
      map_grading := fun _ _ hf ↦ hf
      map_d := LinearMap.ext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  exact dgModuleIsoOfBijective fwd
    (fun f v α ↦ ⟨(f v α).1, (f v α).2⟩)
    (fun f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext rfl)
    (fun f ↦ funext fun v ↦ funext fun α ↦ Subtype.ext rfl)

lemma dualLeftAction_smul_left (S : DGMatrixSubst T) (c : k) (x : T.toDGA.A)
    (y : DualCarrier S) : S.dualLeftAction (c • x) y = c • S.dualLeftAction x y := by
  funext u; funext α; apply Subtype.ext
  let xP : PathAlg k T.toFreeGradedQuiver := x
  show (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β (c • xP) * (y v β).1) =
    c • ∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β xP * (y v β).1
  simp_rw [map_smul, smul_mul_assoc, Finset.smul_sum]

lemma dualLeftAction_smul_right (S : DGMatrixSubst T) (c : k) (x : T.toDGA.A)
    (y : DualCarrier S) : S.dualLeftAction x (c • y) = c • S.dualLeftAction x y := by
  funext u; funext α; apply Subtype.ext
  let xP : PathAlg k T.toFreeGradedQuiver := x
  show (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β xP * (c • (y v β).1)) =
    c • ∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β xP * (y v β).1
  simp_rw [mul_smul_comm, Finset.smul_sum]

lemma dualLeftAction_comm_right (S : DGMatrixSubst T) (x t : T.toDGA.A)
    (y : DualCarrier S) :
    S.dualLeftAction x (S.dualRightModule.smul (MulOpposite.op t) y) =
      S.dualRightModule.smul (MulOpposite.op t) (S.dualLeftAction x y) := by
  funext u; funext α; apply Subtype.ext
  let xP : PathAlg k T.toFreeGradedQuiver := x
  show (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β xP * ((y v β).1 * t)) =
    (∑ v : T.V, ∑ β : CopyIdx T S.mult v, S.toMatrixRep.evalEntry u v α β xP * (y v β).1) * t
  simp_rw [Finset.sum_mul, mul_assoc]

lemma cell1_zsmul_right {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (n : ℤ) (b : B_R.A) :
    cell1 (R_L := R_L) (R_R := R_R) g α β a (n • b) = n • cell1 g α β a b := by
  rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k]
  exact cell1_smul_right g α β a (n : k) b

lemma basisElemDual_val_ne (S : DGMatrixSubst T) {v w : T.V} {α : CopyIdx T S.mult v}
    {β : CopyIdx T S.mult w} (hne : (⟨w, β⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, α⟩) :
    (S.basisElemDual v α w β).1 = 0 :=
  congrArg Subtype.val (S.basisElemDual_apply_ne hne)

lemma dualLeftAction_zero_left (S : DGMatrixSubst T) (y : DualCarrier S) :
    S.dualLeftAction 0 y = 0 :=
  S.dualLeftModule.zero_smul y

lemma dualLeftAction_zero_right (S : DGMatrixSubst T) (x : T.toDGA.A) :
    S.dualLeftAction x 0 = 0 :=
  S.dualLeftModule.smul_zero x

lemma dualLeftAction_add_left (S : DGMatrixSubst T) (x₁ x₂ : T.toDGA.A) (y : DualCarrier S) :
    S.dualLeftAction (x₁ + x₂) y = S.dualLeftAction x₁ y + S.dualLeftAction x₂ y :=
  S.dualLeftModule.add_smul x₁ x₂ y

lemma dualLeftAction_add_right (S : DGMatrixSubst T) (x : T.toDGA.A) (y₁ y₂ : DualCarrier S) :
    S.dualLeftAction x (y₁ + y₂) = S.dualLeftAction x y₁ + S.dualLeftAction x y₂ :=
  S.dualLeftModule.smul_add x y₁ y₂

lemma dualLeftAction_mul (S : DGMatrixSubst T) (x₁ x₂ : T.toDGA.A) (y : DualCarrier S) :
    S.dualLeftAction (x₁ * x₂) y = S.dualLeftAction x₁ (S.dualLeftAction x₂ y) :=
  S.dualLeftModule.mul_smul x₁ x₂ y

lemma dualLeftAction_mem (S : DGMatrixSubst T) (r n : ℤ) (x : T.toDGA.A) (y : DualCarrier S)
    (hx : x ∈ T.toDGA.grading r) (hy : y ∈ S.dualRightMod.grading n) :
    S.dualLeftAction x y ∈ S.dualRightMod.grading (r + n) :=
  fun u α ↦ Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun β _ ↦
    SetLike.mul_mem_graded (S.toMatrixRep.evalEntry_mem u v α β hx) (hy v β)

lemma dualLeftAction_leibniz (S : DGMatrixSubst T) (r n : ℤ) (x : T.toDGA.A) (y : DualCarrier S)
    (hx : x ∈ T.toDGA.grading r) (hy : y ∈ S.dualRightMod.grading n) :
    S.dualRightMod.d (S.dualLeftAction x y) =
      S.dualLeftAction (T.toDGA.d x) y + (r.negOnePow : ℤ) • S.dualLeftAction x (S.dualRightMod.d y) := by
  funext u; funext α; apply Subtype.ext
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
    (S.toMatrixRep.evalEntry_mem u v α β hx) (hy v β), S.toMatrixRep.evalEntry_d]

lemma dualLeftAction_leibniz_any (S : DGMatrixSubst T) (s : ℤ) (t : T.toDGA.A)
    (ht : t ∈ T.toDGA.grading s) (y : S.dualRightMod.M) :
    S.dualRightMod.d (S.dualLeftAction t y) =
      S.dualLeftAction (T.toDGA.d t) y + (s.negOnePow : ℤ) • S.dualLeftAction t (S.dualRightMod.d y) := by
  let dD : DualCarrier S →ₗ[k] DualCarrier S := S.dualRightMod.d
  let toD : S.dualRightMod.M → DualCarrier S := fun u ↦ u
  change dD (S.dualLeftAction t (toD y)) =
    S.dualLeftAction (T.toDGA.d t) (toD y) + (s.negOnePow : ℤ) • S.dualLeftAction t (dD (toD y))
  induction y using DirectSum.Decomposition.inductionOn S.dualRightMod.grading with
  | zero =>
    have h0 : toD (0 : S.dualRightMod.M) = (0 : DualCarrier S) := rfl
    rw [h0, map_zero dD, S.dualLeftAction_zero_right, S.dualLeftAction_zero_right, map_zero dD,
      smul_zero, add_zero]
  | add y₁ y₂ h₁ h₂ =>
    have hadd : toD (y₁ + y₂) = toD y₁ + toD y₂ := rfl
    rw [hadd, map_add dD, S.dualLeftAction_add_right, S.dualLeftAction_add_right,
      S.dualLeftAction_add_right, map_add dD, smul_add, h₁, h₂]
    abel
  | @homogeneous q y₀ =>
    exact S.dualLeftAction_leibniz s q t y₀.1 ht y₀.2

/-- Apply the dual action to the right coefficient and sum over all
copies at the target vertex. -/
def dualCellPair (S : DGMatrixSubst T) (v : T.V) {M : Type u} [AddCommGroup M] [Module k M]
    (f : CopyIdx T S.mult v → T.toDGA.A →ₗ[k] T.toDGA.A →ₗ[k] M) :
    T.toDGA.A →ₗ[k] T.toDGA.A →ₗ[k] DualCarrier S →ₗ[k] M :=
  LinearMap.mk₂ k (fun a t ↦
    { toFun := fun y ↦ ∑ β, f β a ((S.dualLeftAction t y) v β).1
      map_add' := fun x y ↦ by
        simp only [dualLeftAction_add_right, Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [dualLeftAction_smul_right, Pi.smul_apply, Submodule.coe_smul,
          RingHom.id_apply, map_smul, Finset.smul_sum] })
    (fun a b t ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, Finset.sum_add_distrib])
    (fun c a t ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Finset.smul_sum])
    (fun a t s ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, dualLeftAction_add_left,
        Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib])
    (fun c a t ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, dualLeftAction_smul_left,
        Pi.smul_apply, Submodule.coe_smul, map_smul, Finset.smul_sum])

lemma dualCellPair_apply (S : DGMatrixSubst T) (v : T.V) {M : Type u} [AddCommGroup M] [Module k M]
    (f : CopyIdx T S.mult v → T.toDGA.A →ₗ[k] T.toDGA.A →ₗ[k] M)
    (a t : T.toDGA.A) (y : DualCarrier S) :
    S.dualCellPair v f a t y = ∑ β, f β a ((S.dualLeftAction t y) v β).1 := rfl

lemma dualLeftAction_vertex_self (S : DGMatrixSubst T) (v : T.V) (β : CopyIdx T S.mult v)
    (y : DualCarrier S) :
    ((S.dualLeftAction (T.vertexIdem v).val y) v β).1 = (y v β).1 := by
  show (∑ w : T.V, ∑ γ : CopyIdx T S.mult w,
      S.toMatrixRep.evalEntry v w β γ (PathAlg.e v) * (y w γ).1) = _
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single β]
    · simp only [MatrixRep.evalEntry_e, ↓reduceIte]; exact (y v β).2
    · intro γ _ hγ; simp [Ne.symm hγ]
    · simp
  · intro w _ hw
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    simp [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, hw.symm]
  · simp

lemma dualLeftAction_vertex (S : DGMatrixSubst T) (v : T.V) (β : CopyIdx T S.mult v)
    (t : T.toDGA.A) (y : DualCarrier S) :
    ((S.dualLeftAction ((T.vertexIdem v).val * t) y) v β).1 = ((S.dualLeftAction t y) v β).1 := by
  rw [S.dualLeftAction_mul, S.dualLeftAction_vertex_self]

/-- Pairing the left resolution with the dual substitution module. -/
def leftDiagTensorDualRaw (S : DGMatrixSubst T) :
    CellCarrier T (S.toMatrixRep.map (idHom T.toDGA)) (MatrixRep.ofHom T (idHom T.toDGA)) →ₗ[k]
    DualCarrier S →ₗ[k] CellCarrier T (S.toMatrixRep.map (idHom T.toDGA)) (S.toMatrixRep.map (idHom T.toDGA)) :=
  let S₀ := S.toMatrixRep.map (idHom T.toDGA)
  cellLift S₀ (MatrixRep.ofHom T (idHom T.toDGA))
    (fun v α _ ↦ S.dualCellPair v (cell0Pair S₀ S₀ v α))
    (fun g α _ ↦ S.dualCellPair (T.tgt g) (cell1Pair S₀ S₀ g α))

lemma leftDiagTensorDualRaw_cell0 (S : DGMatrixSubst T) (v : T.V) (α : CopyIdx T S.mult v)
    (a t : T.toDGA.A) (y : DualCarrier S) :
    let idT := DifferentialGradedAlgebra.idHom T.toDGA
    let S₀ := S.toMatrixRep.map idT
    let D₀ := MatrixRep.ofHom T idT
    S.leftDiagTensorDualRaw (cell0 (R_L := S₀) (R_R := D₀) v α PUnit.unit a t) y =
      ∑ β : CopyIdx T S.mult v,
        cell0 (R_L := S₀) (R_R := S₀) v α β a ((S.dualLeftAction t y) v β).1 := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let S₀ := S.toMatrixRep.map idT
  let D₀ := MatrixRep.ofHom T idT
  dsimp only [leftDiagTensorDualRaw]
  rw [cellLift_cell0, dualCellPair_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [cell0Pair_apply, cell0_idem_left]
  exact congrArg (cell0 (R_L := S₀) (R_R := S₀) v α β a) (S.dualLeftAction_vertex v β t y)

lemma leftDiagTensorDualRaw_cell1 (S : DGMatrixSubst T) (g : T.G)
    (α : CopyIdx T S.mult (T.src g)) (a t : T.toDGA.A) (y : DualCarrier S) :
    let idT := DifferentialGradedAlgebra.idHom T.toDGA
    let S₀ := S.toMatrixRep.map idT
    let D₀ := MatrixRep.ofHom T idT
    S.leftDiagTensorDualRaw (cell1 (R_L := S₀) (R_R := D₀) g α PUnit.unit a t) y =
      ∑ β : CopyIdx T S.mult (T.tgt g),
        cell1 (R_L := S₀) (R_R := S₀) g α β a ((S.dualLeftAction t y) (T.tgt g) β).1 := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let S₀ := S.toMatrixRep.map idT
  let D₀ := MatrixRep.ofHom T idT
  dsimp only [leftDiagTensorDualRaw]
  rw [cellLift_cell1, dualCellPair_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [cell1Pair_apply, cell1_idem_left]
  exact congrArg (cell1 (R_L := S₀) (R_R := S₀) g α β a) (S.dualLeftAction_vertex (T.tgt g) β t y)

/-- Balanced bilinear map underlying `leftDiagTensorDualIso`. -/
def leftDiagTensorDualBlm (S : DGMatrixSubst T) :
    BalancedBilinearMap S.leftDiagRes.rightModule S.P_T_dual
      (S.ΓDiagBimodule (DifferentialGradedAlgebra.idHom T.toDGA)
        (DifferentialGradedAlgebra.idHom T.toDGA)).rightModule := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let S₀ := S.toMatrixRep.map idT
  let D₀ := MatrixRep.ofHom T idT
  let M := S.leftDiagRes.rightModule
  let W := (S.ΓDiagBimodule idT idT).rightModule
  let toDual : S.P_T_dual.rightModule.M → DualCarrier S := fun y ↦ y
  let rawMap (z : CellCarrier T S₀ D₀) (y : DualCarrier S) := S.leftDiagTensorDualRaw z y
  have hraw_cell0 : ∀ v α a t y,
      rawMap (cell0 (R_L := S₀) (R_R := D₀) v α PUnit.unit a t) y =
        ∑ β : CopyIdx T S.mult v,
          cell0 (R_L := S₀) (R_R := S₀) v α β a ((S.dualLeftAction t y) v β).1 :=
    S.leftDiagTensorDualRaw_cell0
  have hraw_cell1 : ∀ g α a t y,
      rawMap (cell1 (R_L := S₀) (R_R := D₀) g α PUnit.unit a t) y =
        ∑ β : CopyIdx T S.mult (T.tgt g),
          cell1 (R_L := S₀) (R_R := S₀) g α β a ((S.dualLeftAction t y) (T.tgt g) β).1 :=
    S.leftDiagTensorDualRaw_cell1
  have hraw_add_left z w y : rawMap (z + w) y = rawMap z y + rawMap w y :=
    map_add (S.leftDiagTensorDualRaw.flip y) _ _
  have hraw_smul_left (c : k) z y : rawMap (c • z) y = c • rawMap z y :=
    map_smul (S.leftDiagTensorDualRaw.flip y) c z
  have hraw_rightSMul (y' : DualCarrier S) (b : T.toDGA.A) z :
      rawMap (MulOpposite.op b • z) y' = rawMap z (S.dualLeftAction b y') := by
    induction z using cellCarrier_induction with
    | h0 => simp [rawMap]
    | hadd z₁ z₂ h₁ h₂ => rw [smul_add, hraw_add_left, hraw_add_left, h₁, h₂]
    | hc0 v₁ α₁ β₁ a₁ t₁ =>
      cases β₁; rw [cellRightSMul_cell0, hraw_cell0, hraw_cell0]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [S.dualLeftAction_mul]
    | hc1 g₁ α₁ β₁ a₁ t₁ =>
      cases β₁; rw [cellRightSMul_cell1, hraw_cell1, hraw_cell1]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [S.dualLeftAction_mul]
  have hraw_leftSMul : ∀ a z y, rawMap (cellLeftSMul a z) y = cellLeftSMul a (rawMap z y) := fun a z y ↦ by
    induction z using cellCarrier_induction with
    | h0 => simp [rawMap]
    | hadd z₁ z₂ h₁ h₂ => rw [cellLeftSMul_add, hraw_add_left, h₁, h₂, ← cellLeftSMul_add, ← hraw_add_left]
    | hc0 v α β a' t =>
      cases β; rw [cellLeftSMul_cell0, hraw_cell0, hraw_cell0, cellLeftSMul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ (cellLeftSMul_cell0 _ _ _ _ _ _).symm
    | hc1 g α β a' t =>
      cases β; rw [cellLeftSMul_cell1, hraw_cell1, hraw_cell1, cellLeftSMul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ (cellLeftSMul_cell1 _ _ _ _ _ _).symm
  have hraw_cellDeriv : ∀ u v α (x : PathAlg k T.toFreeGradedQuiver) y,
      rawMap (cellDeriv S₀ D₀ u v α PUnit.unit x) y =
        ∑ β : CopyIdx T S.mult v,
          MulOpposite.op ((y v β).1) • cellDeriv S₀ S₀ u v α β x := by
    intro u v α x y
    have hpath : ∀ {u' v'} (p : GPath T.toFreeGradedQuiver u' v') (α' : CopyIdx T S.mult u'),
        rawMap (cellDerivPath S₀ D₀ p α' PUnit.unit) y =
          ∑ β : CopyIdx T S.mult v',
            MulOpposite.op ((y v' β).1) • cellDerivPath S₀ S₀ p α' β := by
      intro u' v' p
      induction p with
      | nil w => intro α'; simp [cellDerivPath, rawMap, leftDiagTensorDualRaw]
      | @cons v'' g q ih =>
        intro α'
        simp only [cellDerivPath, Finset.univ_unique, Finset.sum_singleton,
          show (default : D₀.Idx (T.tgt g)) = PUnit.unit from rfl, hraw_add_left]
        have hraw_zsmul : ∀ (n : ℤ) z, rawMap (n • z) y = n • rawMap z y := fun n z ↦ by
          rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, hraw_smul_left]
        have hraw_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → CellCarrier T S₀ D₀),
            rawMap (∑ i ∈ s, f i) y = ∑ i ∈ s, rawMap (f i) y := fun s f ↦ by
          induction s using Finset.induction_on with
          | empty => simp [rawMap]
          | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, hraw_add_left, ihs]
        rw [hraw_cell1, hraw_zsmul, hraw_sum]
        simp_rw [hraw_leftSMul, ih]
        have h1 : (∑ γ : CopyIdx T S.mult (T.tgt g),
            cell1 (R_L := S₀) (R_R := S₀) g α' γ (S₀.idem α').val
              ((S.dualLeftAction (D₀.evalPath q PUnit.unit PUnit.unit) y) (T.tgt g) γ).1) =
            ∑ β : CopyIdx T S.mult v'', ∑ γ : CopyIdx T S.mult (T.tgt g),
              MulOpposite.op (y v'' β).1 •
                cell1 (R_L := S₀) (R_R := S₀) g α' γ (S₀.idem α').val (S₀.evalPath q γ β) := by
          have hev : ∀ γ, ((S.dualLeftAction (D₀.evalPath q PUnit.unit PUnit.unit) y) (T.tgt g) γ).1 =
              ∑ β : CopyIdx T S.mult v'', S₀.evalPath q γ β * (y v'' β).1 := fun γ ↦ by
            have hq : D₀.evalPath q PUnit.unit PUnit.unit = PathAlg.ofPath q := by
              have hq1 : D₀.evalPath q PUnit.unit PUnit.unit =
                  D₀.evalEntry (T.tgt g) v'' PUnit.unit PUnit.unit (PathAlg.ofPath q) := by
                simp [MatrixRep.evalEntry, evalMatrixAlg, PathAlg.ofPath]; rfl
              rw [hq1]
              exact ofHom_evalEntry_of_mem_corner idT (PathAlg.ofPath_mem_corner q)
            rw [hq]
            show (∑ w : T.V, ∑ β : CopyIdx T S.mult w,
              S.toMatrixRep.evalEntry (T.tgt g) w γ β (PathAlg.ofPath q) * (y w β).1) = _
            rw [Finset.sum_eq_single v'']
            · refine Finset.sum_congr rfl fun β _ ↦ ?_
              simp [MatrixRep.evalEntry, evalMatrixAlg, PathAlg.ofPath]; rfl
            · intro w _ hw
              refine Finset.sum_eq_zero fun β _ ↦ ?_
              have h0 : S.toMatrixRep.evalEntry (T.tgt g) w γ β (PathAlg.ofPath q) = 0 := by
                simp [MatrixRep.evalEntry, evalMatrixAlg, PathAlg.ofPath, hw.symm]
              rw [h0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hev, cell1_sum_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [cellRightSMul_cell1]
        rw [h1]
        have h2 : (∑ γ : CopyIdx T S.mult (T.tgt g),
            cellLeftSMul (S₀.matGen g α' γ)
              (∑ β : CopyIdx T S.mult v'', MulOpposite.op (y v'' β).1 • cellDerivPath S₀ S₀ q γ β)) =
            ∑ β : CopyIdx T S.mult v'', MulOpposite.op (y v'' β).1 •
              (∑ γ : CopyIdx T S.mult (T.tgt g), cellLeftSMul (S₀.matGen g α' γ) (cellDerivPath S₀ S₀ q γ β)) := by
          simp_rw [cellLeftSMul_sum, cellLeftSMul_comm_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ (Finset.smul_sum).symm
        rw [h2, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [smul_add, smul_comm (MulOpposite.op (y v'' β).1)]
        congr 1
        exact Finset.smul_sum.symm
    induction x using PathAlg.induction_word with
    | zero => simp [rawMap]
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add, hraw_add_left, h₁, h₂, smul_add, Finset.sum_add_distrib]
    | smul c x hx =>
      simp only [map_smul, hraw_smul_left, hx, smul_comm _ c, Finset.smul_sum]
    | ofWord w =>
      rcases w with ⟨u', v', p⟩
      simp only [cellDeriv, PathAlg.liftWord_ofWord]
      split_ifs with hu hv
      · subst hu; subst hv; exact hpath p α
      · simp [rawMap]
      · simp [rawMap]
  let fLin : M.M →ₗ[k] S.P_T_dual.rightModule.M →ₗ[k] W.M := S.leftDiagTensorDualRaw
  exact
    { toLinearMap := fLin
      map_grading := fun p q z y ↦ by
        intro i
        let zC : CellCarrier T S₀ D₀ := z.1
        let V := ((cellPiece T S₀ S₀ i).grading (p + q)).comap
          ((LinearMap.proj i).comp (S.leftDiagTensorDualRaw.flip (toDual y.1)))
        change zC ∈ V
        apply gradedCell_mem S₀ D₀ V p zC z.2
        · intro v α β r s a t ha ht hrs
          cases β
          change (rawMap (cell0 v α PUnit.unit a t) (toDual y.1)) i ∈ (cellPiece T S₀ S₀ i).grading (p + q)
          rw [hraw_cell0, Finset.sum_apply]
          refine Submodule.sum_mem _ fun γ _ ↦ ?_
          exact cell0_mem S₀ S₀ _ _ _ ha (S.dualLeftAction_mem s q t (toDual y.1) ht y.2 v γ) (by omega) i
        · intro g α β r s a t ha ht hrs
          cases β
          change (rawMap (cell1 g α PUnit.unit a t) (toDual y.1)) i ∈ (cellPiece T S₀ S₀ i).grading (p + q)
          rw [hraw_cell1, Finset.sum_apply]
          refine Submodule.sum_mem _ fun γ _ ↦ ?_
          exact cell1_mem S₀ S₀ g _ _ ha (S.dualLeftAction_mem s q t (toDual y.1) ht y.2 (T.tgt g) γ) (by omega) i
      map_d := fun p z y ↦ by
        let z' : CellCarrier T S₀ D₀ := z.1
        let y' : DualCarrier S := toDual y
        show cellTotalD S₀ S₀ (rawMap z' y') =
          rawMap (cellTotalD S₀ D₀ z') y' + (p.negOnePow : ℤ) • rawMap z' (S.dualRightMod.d y')
        let dy' : DualCarrier S := S.dualRightMod.d y'
        let L := S.leftDiagTensorDualRaw.flip y'
        let V := LinearMap.ker ((cellTotalD S₀ S₀).comp L -
          (L.comp (cellTotalD S₀ D₀) + (p.negOnePow : ℤ) • S.leftDiagTensorDualRaw.flip dy'))
        suffices h : z' ∈ V from sub_eq_zero.mp h
        apply gradedCell_mem S₀ D₀ V p z' z.2
        · intro v α β r s a t ha ht hrs
          cases β
          apply sub_eq_zero.mpr
          show cellTotalD S₀ S₀ (rawMap (cell0 v α PUnit.unit a t) y') =
            rawMap (cellTotalD S₀ D₀ (cell0 v α PUnit.unit a t)) y' +
            (p.negOnePow : ℤ) • rawMap (cell0 v α PUnit.unit a t) dy'
          have hprs : p = r + s := by omega
          simp only [hraw_cell0, cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0,
            add_zero, cellDiagD_cell0 S₀ D₀ v α PUnit.unit ha t, hraw_add_left, map_sum]
          rw [show rawMap ((r.negOnePow : ℤ) • cell0 v α PUnit.unit a (T.toDGA.d t)) y' =
              (r.negOnePow : ℤ) • rawMap (cell0 v α PUnit.unit a (T.toDGA.d t)) y' by
            rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, hraw_smul_left],
            hraw_cell0, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [cellDiagD_cell0 S₀ S₀ v α γ ha]
          have hleib : T.toDGA.d ((S.dualLeftAction t y') v γ).1 =
              ((S.dualLeftAction (T.toDGA.d t) y') v γ).1 +
              (s.negOnePow : ℤ) • ((S.dualLeftAction t dy') v γ).1 :=
            congrArg (fun (g : DualCarrier S) ↦ (g v γ).1)
              (S.dualLeftAction_leibniz_any s t ht y')
          rw [hleib, cell0_add_right, cell0_zsmul_right, smul_add, smul_smul,
            ← Units.val_mul, ← Int.negOnePow_add, ← hprs, add_assoc]
        · intro g α β r s a t ha ht hrs
          cases β
          apply sub_eq_zero.mpr
          show cellTotalD S₀ S₀ (rawMap (cell1 g α PUnit.unit a t) y') =
            rawMap (cellTotalD S₀ D₀ (cell1 g α PUnit.unit a t)) y' +
            (p.negOnePow : ℤ) • rawMap (cell1 g α PUnit.unit a t) dy'
          have hprs : p = r + (T.deg g - 1) + s := by omega
          have hraw_sum {ι : Type} (s : Finset ι) (f : ι → CellCarrier T S₀ D₀) (y : DualCarrier S) :
              rawMap (∑ i ∈ s, f i) y = ∑ i ∈ s, rawMap (f i) y := map_sum (S.leftDiagTensorDualRaw.flip y) f s
          have hraw_zsmul (n : ℤ) z : rawMap (n • z) y' = n • rawMap z y' := map_zsmul L _ _
          have hraw_sub z w : rawMap (z - w) y' = rawMap z y' - rawMap w y' := map_sub L z w
          simp only [hraw_cell1, cellTotalD, LinearMap.add_apply,
            cellDiagD_cell1 S₀ D₀ g α PUnit.unit ha t,
            cellTwist_cell1 S₀ D₀ g α PUnit.unit ha t,
            cellPhi_cell1 S₀ D₀ g α PUnit.unit ha t,
            hraw_add_left, hraw_zsmul, hraw_sub, hraw_sum, hraw_cell0,
            hraw_leftSMul, hraw_rightSMul, hraw_cellDeriv,
            Finset.univ_unique, Finset.sum_singleton,
            show (default : D₀.Idx (T.src g)) = PUnit.unit from rfl,
            map_sum]
          have hL_sum : (∑ γ : CopyIdx T S.mult (T.tgt g),
              ((cellDiagD S₀ S₀ (cell1 g α γ a ((S.dualLeftAction t y') (T.tgt g) γ).1) +
                cellTwist S₀ S₀ (cell1 g α γ a ((S.dualLeftAction t y') (T.tgt g) γ).1)) +
                cellPhi S₀ S₀ (cell1 g α γ a ((S.dualLeftAction t y') (T.tgt g) γ).1))) =
              (∑ γ : CopyIdx T S.mult (T.tgt g),
                cell1 g α γ (T.toDGA.d a) ((S.dualLeftAction t y') (T.tgt g) γ).1) +
              ((r + (T.deg g - 1)).negOnePow : ℤ) • (∑ γ : CopyIdx T S.mult (T.tgt g),
                cell1 g α γ a ((S.dualLeftAction (T.toDGA.d t) y') (T.tgt g) γ).1) +
              (p.negOnePow : ℤ) • (∑ γ : CopyIdx T S.mult (T.tgt g),
                cell1 g α γ a ((S.dualLeftAction t dy') (T.tgt g) γ).1) -
              (r.negOnePow : ℤ) • (∑ γ : CopyIdx T S.mult (T.tgt g),
                cellLeftSMul (a * (S₀.idem α).val)
                  (MulOpposite.op (((S.dualLeftAction t y') (T.tgt g) γ).1) •
                    cellDeriv S₀ S₀ (T.src g) (T.tgt g) α γ (T.dGen g))) +
              (r.negOnePow : ℤ) •
                ((∑ γ : CopyIdx T S.mult (T.tgt g), ∑ α' : CopyIdx T S.mult (T.tgt g),
                    cell0 (T.tgt g) α' γ (a * S₀.matGen g α α') ((S.dualLeftAction t y') (T.tgt g) γ).1) -
                 (∑ γ : CopyIdx T S.mult (T.tgt g), ∑ β' : CopyIdx T S.mult (T.src g),
                    cell0 (T.src g) α β' a (S₀.matGen g β' γ * ((S.dualLeftAction t y') (T.tgt g) γ).1))) := by
            have hleib : ∀ γ, T.toDGA.d ((S.dualLeftAction t y') (T.tgt g) γ).1 =
                ((S.dualLeftAction (T.toDGA.d t) y') (T.tgt g) γ).1 +
                (s.negOnePow : ℤ) • ((S.dualLeftAction t dy') (T.tgt g) γ).1 := fun γ ↦
              congrArg (fun (g' : DualCarrier S) ↦ (g' (T.tgt g) γ).1)
                (S.dualLeftAction_leibniz_any s t ht y')
            simp only [cellDiagD_cell1 S₀ S₀ g α _ ha, cellTwist_cell1 S₀ S₀ g α _ ha,
              cellPhi_cell1 S₀ S₀ g α _ ha, hleib, cell1_add_right, cell1_zsmul_right,
              smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, ← hprs,
              show ∀ γ, (S₀.idem γ).val * ((S.dualLeftAction t y') (T.tgt g) γ).1 =
                ((S.dualLeftAction t y') (T.tgt g) γ).1 from fun γ ↦ ((S.dualLeftAction t y') (T.tgt g) γ).2,
              neg_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              ← Finset.smul_sum, smul_sub]
            abel
          rw [hL_sum]
          have htw_eq : (∑ γ : CopyIdx T S.mult (T.tgt g),
              cellLeftSMul (a * (S₀.idem α).val)
                (MulOpposite.op ((S.dualLeftAction ((D₀.idem (v := T.tgt g) PUnit.unit).val * t) y') (T.tgt g) γ).1 •
                  cellDeriv S₀ S₀ (T.src g) (T.tgt g) α γ (T.dGen g))) =
              ∑ γ : CopyIdx T S.mult (T.tgt g),
                cellLeftSMul (a * (S₀.idem α).val)
                  (MulOpposite.op ((S.dualLeftAction t y') (T.tgt g) γ).1 •
                    cellDeriv S₀ S₀ (T.src g) (T.tgt g) α γ (T.dGen g)) := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            have het := S.dualLeftAction_vertex (T.tgt g) γ t y'
            exact congrArg (fun x ↦ cellLeftSMul (a * (S₀.idem α).val)
              (MulOpposite.op x • cellDeriv S₀ S₀ (T.src g) (T.tgt g) α γ (T.dGen g))) het
          have hphi2 : (∑ β' : CopyIdx T S.mult (T.src g),
              cell0 (R_L := S₀) (R_R := S₀) (T.src g) α β' a
                ((S.dualLeftAction (D₀.matGen g PUnit.unit PUnit.unit * t) y') (T.src g) β').1) =
              ∑ γ : CopyIdx T S.mult (T.tgt g), ∑ β' : CopyIdx T S.mult (T.src g),
                cell0 (R_L := S₀) (R_R := S₀) (T.src g) α β' a
                  (S₀.matGen g β' γ * ((S.dualLeftAction t y') (T.tgt g) γ).1) := by
            let genA : T.toDGA.A := PathAlg.gen g
            have hact : ∀ β' : CopyIdx T S.mult (T.src g),
                ((S.dualLeftAction (genA * t) y') (T.src g) β').1 =
                  ∑ γ : CopyIdx T S.mult (T.tgt g),
                    S₀.matGen g β' γ * ((S.dualLeftAction t y') (T.tgt g) γ).1 := fun β' ↦ by
              rw [S.dualLeftAction_mul]
              show (∑ w : T.V, ∑ γ : CopyIdx T S.mult w,
                  S.toMatrixRep.evalEntry (T.src g) w β' γ (PathAlg.gen g) *
                    ((S.dualLeftAction t y') w γ).1) = _
              rw [Finset.sum_eq_single (T.tgt g)]
              · refine Finset.sum_congr rfl fun γ _ ↦ ?_
                rw [MatrixRep.evalEntry_gen]; rfl
              · intro w _ hw
                refine Finset.sum_eq_zero fun γ _ ↦ ?_
                have h0 : S.toMatrixRep.evalEntry (T.src g) w β' γ (PathAlg.gen g) = 0 := by
                  simp [PathAlg.gen, PathWord.genWord, MatrixRep.evalEntry_ofWord, hw.symm]
                rw [h0, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [show D₀.matGen g PUnit.unit PUnit.unit = genA from rfl, hact,
              cell0_sum_right]
            exact Finset.sum_comm
          rw [cellLeftSMul_sum, htw_eq, hphi2,
            show (∑ α' : CopyIdx T S.mult (T.tgt g), ∑ γ : CopyIdx T S.mult (T.tgt g),
                cell0 (R_L := S₀) (R_R := S₀) (T.tgt g) α' γ (a * S₀.matGen g α α')
                  ((S.dualLeftAction t y') (T.tgt g) γ).1) =
              ∑ γ : CopyIdx T S.mult (T.tgt g), ∑ α' : CopyIdx T S.mult (T.tgt g),
                cell0 (R_L := S₀) (R_R := S₀) (T.tgt g) α' γ (a * S₀.matGen g α α')
                  ((S.dualLeftAction t y') (T.tgt g) γ).1 from Finset.sum_comm]
          simp only [neg_smul, smul_sub]
          abel
      balance := fun p q n z y x ↦ by
        let z' : CellCarrier T S₀ D₀ := z.1
        let y' : DualCarrier S := toDual y.1
        let yact : DualCarrier S :=
          toDual ((((S.P_T_dual.leftAction.val.action n x).v q (q + n) (by omega) y).1))
        have hact : yact = S.dualLeftAction x.1 y' := S.P_T_dual_leftAct n q x y
        show rawMap (MulOpposite.op x.1 • z') y' = rawMap z' yact
        rw [hact, hraw_rightSMul]
      map_right := fun z y t' ↦ by
        let z' : CellCarrier T S₀ D₀ := z
        let y' : DualCarrier S := toDual y
        show rawMap z' (S.dualRightModule.smul (MulOpposite.op t') y') = MulOpposite.op t' • rawMap z' y'
        induction z' using cellCarrier_induction with
        | h0 => simp [rawMap]
        | hadd z₁ z₂ h₁ h₂ => rw [hraw_add_left, h₁, h₂, ← smul_add, ← hraw_add_left]
        | hc0 v α β a t =>
          cases β; rw [hraw_cell0, hraw_cell0, Finset.smul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [S.dualLeftAction_comm_right, cellRightSMul_cell0]; rfl
        | hc1 g α β a t =>
          cases β; rw [hraw_cell1, hraw_cell1, Finset.smul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [S.dualLeftAction_comm_right, cellRightSMul_cell1]; rfl }

/-- The dual column supported at β, with coefficient t. -/
def dualColumn (S : DGMatrixSubst T) (v : T.V) (β : CopyIdx T S.mult v) : T.toDGA.A →ₗ[k] DualCarrier S :=
  { toFun := fun t ↦ S.dualRightModule.smul (MulOpposite.op t) (S.basisElemDual v β)
    map_add' := fun t s ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (mul_add _ t s)
    map_smul' := fun c t ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (mul_smul_comm c _ t) }

lemma dualColumn_self (S : DGMatrixSubst T) (v : T.V) (β : CopyIdx T S.mult v) (t : T.toDGA.A) :
    (S.dualColumn v β t v β).1 = (T.vertexIdem β.1).val * t :=
  congrArg (· * t) (S.basisElemDual_apply_self v β)

lemma dualColumn_ne (S : DGMatrixSubst T) {v w : T.V} {β : CopyIdx T S.mult v} {γ : CopyIdx T S.mult w}
    (h : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, β⟩) (t : T.toDGA.A) :
    (S.dualColumn v β t w γ).1 = 0 :=
  (congrArg (· * t) (S.basisElemDual_val_ne h)).trans (zero_mul _)

lemma dualColumn_idem (S : DGMatrixSubst T) (v : T.V) (β : CopyIdx T S.mult v) (t : T.toDGA.A) :
    S.dualColumn v β ((T.vertexIdem β.1).val * t) = S.dualColumn v β t := by
  funext w γ; apply Subtype.ext
  by_cases h : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) = ⟨v, β⟩
  · cases h; rw [dualColumn_self, dualColumn_self, ← mul_assoc, (T.vertexIdem β.1).idem]
  · rw [S.dualColumn_ne h, S.dualColumn_ne h]

lemma sum_dualColumn (S : DGMatrixSubst T) (v : T.V) (y : DualCarrier S) :
    (∑ γ : CopyIdx T S.mult v, S.dualColumn v γ (y v γ).1) =
      S.dualLeftAction (T.vertexIdem v).val y := by
  funext u β; apply Subtype.ext
  rw [Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum]
  by_cases hu : u = v
  · subst u
    rw [S.dualLeftAction_vertex_self, Finset.sum_eq_single β]
    · rw [dualColumn_self]; exact (y v β).2
    · intro γ _ hγ; exact S.dualColumn_ne (by intro e; cases e; exact hγ rfl) _
    · simp
  · rw [Finset.sum_eq_zero fun γ _ ↦ S.dualColumn_ne (fun e ↦ hu (congrArg Sigma.fst e)) _]
    symm
    show (∑ w : T.V, ∑ γ : CopyIdx T S.mult w,
      S.toMatrixRep.evalEntry u w β γ (PathAlg.e v) * (y w γ).1) = 0
    simp [PathAlg.e, PathWord.nilWord, MatrixRep.evalEntry_ofWord, Ne.symm hu]

/-- Canonical isomorphism `S.leftDiagRes ⊗_T P_T^∨ ≅ Γ Δ_{T, T}` as right dg `T`-modules. -/
def leftDiagTensorDualIso (S : DGMatrixSubst T) :
    (tensorCompFunctor S.P_T_dual).obj S.leftDiagRes.rightModule ≅
      (S.ΓDiagBimodule (DifferentialGradedAlgebra.idHom T.toDGA)
        (DifferentialGradedAlgebra.idHom T.toDGA)).rightModule := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let S₀ := S.toMatrixRep.map idT
  let D₀ := MatrixRep.ofHom T idT
  let M := S.leftDiagRes.rightModule
  let W := (S.ΓDiagBimodule idT idT).rightModule
  let blm := S.leftDiagTensorDualBlm
  let rawMap (z : CellCarrier T S₀ D₀) (y : DualCarrier S) := S.leftDiagTensorDualRaw z y
  have hraw_cell0 : ∀ v α a t y,
      rawMap (cell0 (R_L := S₀) (R_R := D₀) v α PUnit.unit a t) y =
        ∑ β : CopyIdx T S.mult v,
          cell0 (R_L := S₀) (R_R := S₀) v α β a ((S.dualLeftAction t y) v β).1 :=
    S.leftDiagTensorDualRaw_cell0
  have hraw_cell1 : ∀ g α a t y,
      rawMap (cell1 (R_L := S₀) (R_R := D₀) g α PUnit.unit a t) y =
        ∑ β : CopyIdx T S.mult (T.tgt g),
          cell1 (R_L := S₀) (R_R := S₀) g α β a ((S.dualLeftAction t y) (T.tgt g) β).1 :=
    S.leftDiagTensorDualRaw_cell1
  have hraw_add_left z w y : rawMap (z + w) y = rawMap z y + rawMap w y :=
    map_add (S.leftDiagTensorDualRaw.flip y) _ _
  let pure : CellCarrier T S₀ D₀ →ₗ[k] DualCarrier S →ₗ[k] ((tensorCompFunctor S.P_T_dual).obj M).M :=
    ((tensorDGFunctor S.P_T_dual).pure M).toLinearMap
  let invC : CellCarrier T S₀ S₀ →ₗ[k] ((tensorCompFunctor S.P_T_dual).obj M).M :=
    cellLift S₀ S₀
      (fun v α β ↦ pure.compl₁₂ ((cell0Pair S₀ D₀ v α PUnit.unit).flip (T.vertexIdem v).val)
        (S.dualColumn v β))
      (fun g α β ↦ pure.compl₁₂ ((cell1Pair S₀ D₀ g α PUnit.unit).flip (T.vertexIdem (T.tgt g)).val)
        (S.dualColumn (T.tgt g) β))
  have hinv_cell0 v α β a t :
      invC (cell0 v α β a t) =
        pure (cell0 v α PUnit.unit a (T.vertexIdem v).val) (S.dualColumn v β t) := by
    unfold invC
    rw [cellLift_cell0, LinearMap.compl₁₂_apply, LinearMap.flip_apply, cell0Pair_apply, cell0_idem_left]
    exact congrArg (pure _) (S.dualColumn_idem v β t)
  have hinv_cell1 g α β a t :
      invC (cell1 g α β a t) =
        pure (cell1 g α PUnit.unit a (T.vertexIdem (T.tgt g)).val) (S.dualColumn (T.tgt g) β t) := by
    unfold invC
    rw [cellLift_cell1, LinearMap.compl₁₂_apply, LinearMap.flip_apply, cell1Pair_apply, cell1_idem_left]
    exact congrArg (pure _) (S.dualColumn_idem (T.tgt g) β t)
  have hpure_bal : ∀ (z : CellCarrier T S₀ D₀) (x : T.toDGA.A) (y : DualCarrier S),
      pure (MulOpposite.op x • z) y = pure z (S.dualLeftAction x y) := fun z x y ↦ by
    let pureM : M.M →ₗ[k] S.P_T_dual.rightModule.M →ₗ[k] ((tensorCompFunctor S.P_T_dual).obj M).M :=
      ((tensorDGFunctor S.P_T_dual).pure M).toLinearMap
    let actM (x' : T.toDGA.A) (u : S.P_T_dual.rightModule.M) : S.P_T_dual.rightModule.M :=
      S.dualLeftAction x' u
    have hact_zero_l : ∀ u, actM 0 u = 0 := fun u ↦ S.dualLeftAction_zero_left u
    have hact_add_l : ∀ x₁ x₂ u, actM (x₁ + x₂) u = actM x₁ u + actM x₂ u :=
      fun x₁ x₂ u ↦ S.dualLeftAction_add_left x₁ x₂ u
    have hact_zero_r : ∀ x', actM x' 0 = 0 := fun x' ↦ S.dualLeftAction_zero_right x'
    have hact_add_r : ∀ x' u₁ u₂, actM x' (u₁ + u₂) = actM x' u₁ + actM x' u₂ :=
      fun x' u₁ u₂ ↦ S.dualLeftAction_add_right x' u₁ u₂
    let zM : M.M := z
    let yM : S.P_T_dual.rightModule.M := y
    change pureM (MulOpposite.op x • zM) yM = pureM zM (actM x yM)
    induction zM using DirectSum.Decomposition.inductionOn M.grading with
    | zero =>
      rw [smul_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    | add z₁ z₂ h₁ h₂ =>
      rw [smul_add, map_add, LinearMap.add_apply, h₁, h₂, map_add, LinearMap.add_apply]
    | @homogeneous p z =>
      induction x using DirectSum.Decomposition.inductionOn T.toDGA.grading with
      | zero =>
        rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply, hact_zero_l, map_zero]
      | add x₁ x₂ h₁ h₂ =>
        rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, h₁, h₂, hact_add_l, map_add]
      | @homogeneous n x =>
        induction yM using DirectSum.Decomposition.inductionOn S.P_T_dual.rightModule.grading with
        | zero =>
          rw [map_zero, hact_zero_r, map_zero]
        | add y₁ y₂ h₁ h₂ =>
          rw [map_add, h₁, h₂, hact_add_r, map_add]
        | @homogeneous q y =>
          have hb := ((tensorDGFunctor S.P_T_dual).pure M).balance p q n z y x
          have hact : ((((S.P_T_dual.leftAction.val.action n x).v q (q + n) (by omega) y).1)) =
              actM x.1 y.1 := S.P_T_dual_leftAct n q x y
          exact hb.trans (congrArg (pureM z.1) hact)
  refine dgModuleIsoFromBalanced S.P_T_dual M W blm invC ?_ ?_
  · intro z y
    let z' : CellCarrier T S₀ D₀ := z
    let y' : DualCarrier S := y
    show invC (rawMap z' y') = pure z' y'
    induction z' using cellCarrier_induction with
    | h0 => simp [rawMap]
    | hadd z₁ z₂ h₁ h₂ => rw [hraw_add_left, map_add, h₁, h₂, map_add, LinearMap.add_apply]
    | hc0 v α β a t =>
      cases β
      rw [hraw_cell0, map_sum]
      simp_rw [hinv_cell0, ← map_sum]
      rw [S.sum_dualColumn, ← S.dualLeftAction_mul, ← hpure_bal, cellRightSMul_cell0,
        ← mul_assoc, (T.vertexIdem v).idem]
      exact congrArg (fun z ↦ pure z y') (cell0_idem_right (R_L := S₀) (R_R := D₀) v α PUnit.unit a t)
    | hc1 g α β a t =>
      cases β
      rw [hraw_cell1, map_sum]
      simp_rw [hinv_cell1, ← map_sum]
      rw [S.sum_dualColumn, ← S.dualLeftAction_mul, ← hpure_bal, cellRightSMul_cell1,
        ← mul_assoc, (T.vertexIdem (T.tgt g)).idem]
      exact congrArg (fun z ↦ pure z y') (cell1_idem_right (R_L := S₀) (R_R := D₀) g α PUnit.unit a t)
  · intro w
    let w' : CellCarrier T S₀ S₀ := w
    let homC : ((tensorCompFunctor S.P_T_dual).obj M).M →ₗ[k] CellCarrier T S₀ S₀ :=
      ((tensorDGFunctor S.P_T_dual).universal M W blm).choose.toFun
    have hhom_pure : ∀ (z' : CellCarrier T S₀ D₀) (y' : DualCarrier S),
        homC (pure z' y') = rawMap z' y' := fun z' y' ↦
      ((tensorDGFunctor S.P_T_dual).universal M W blm).choose_spec.1 z' y'
    show homC (invC w') = w'
    induction w' using cellCarrier_induction with
    | h0 => rw [map_zero, map_zero]
    | hadd w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | hc0 v α β a t =>
      rw [hinv_cell0, hhom_pure, hraw_cell0, Finset.sum_eq_single β]
      · rw [S.dualLeftAction_vertex_self, S.dualColumn_self]
        exact cell0_idem_right (R_L := S₀) (R_R := S₀) v α β a t
      · intro γ _ hγ
        have hne : (⟨v, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, β⟩ := by
          intro e; cases e; exact hγ rfl
        rw [S.dualLeftAction_vertex_self, S.dualColumn_ne hne, cell0_zero_right]
      · simp
    | hc1 g α β a t =>
      rw [hinv_cell1, hhom_pure, hraw_cell1, Finset.sum_eq_single β]
      · rw [S.dualLeftAction_vertex_self, S.dualColumn_self]
        exact cell1_idem_right (R_L := S₀) (R_R := S₀) g α β a t
      · intro γ _ hγ
        have hne : (⟨(T.tgt g), γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨(T.tgt g), β⟩ := by
          intro e; cases e; exact hγ rfl
        rw [S.dualLeftAction_vertex_self, S.dualColumn_ne hne, cell1_zero_right]
      · simp

private lemma leftDiagTensorDualIso_hom_pure (S : DGMatrixSubst T)
    (z : CellCarrier T (S.toMatrixRep.map (DifferentialGradedAlgebra.idHom T.toDGA))
      (MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)))
    (y : DualCarrier S) :
    S.leftDiagTensorDualIso.hom.toFun
      (((tensorDGFunctor S.P_T_dual).pure S.leftDiagRes.rightModule).toLinearMap z y) =
      S.leftDiagTensorDualRaw z y := by
  unfold leftDiagTensorDualIso
  exact dgModuleIsoFromBalanced_hom_pure S.P_T_dual S.leftDiagRes.rightModule
    (S.ΓDiagBimodule (DifferentialGradedAlgebra.idHom T.toDGA)
      (DifferentialGradedAlgebra.idHom T.toDGA)).rightModule S.leftDiagTensorDualBlm _ _ _ z y

/-- Exact counit comparison square on `regularModule T.toDGA`:
`(S.leftDiagAug ≫ S.matrixSubstRegularIso.inv) ⊗_T P_T^∨ ≫ ε_T = leftDiagTensorDualIso ≫ diagComparisonRight id id ≫ diagAug T`. -/
lemma leftDiag_counit_eq (S : DGMatrixSubst T) :
    (tensorCompFunctor S.P_T_dual).map (S.leftDiagAug ≫ S.matrixSubstRegularIso.inv) ≫
        S.tensorDualAdjMatrixSubst.counit.app (regularModule T.toDGA) =
      S.leftDiagTensorDualIso.hom ≫
        S.diagComparisonRight (DifferentialGradedAlgebra.idHom T.toDGA)
          (DifferentialGradedAlgebra.idHom T.toDGA) ≫
        diagAug T := by
  let idT := DifferentialGradedAlgebra.idHom T.toDGA
  let S₀ := S.toMatrixRep.map idT
  let D₀ := MatrixRep.ofHom T idT
  let aug : CellCarrier T D₀ D₀ →ₗ[k] T.toDGA.A := (diagAug T).toFun
  let augL : CellCarrier T S₀ D₀ →ₗ[k] MatrixSubstCarrier S (regularModule T.toDGA) :=
    (S.leftDiagAug ≫ S.matrixSubstRegularIso.inv).toFun
  refine tensorObj_hom_ext S.P_T_dual S.leftDiagRes.rightModule _ _ fun z y ↦ ?_
  let z' : CellCarrier T S₀ D₀ := z
  let y' : DualCarrier S := y
  change (S.tensorDualAdjMatrixSubst.counit.app (regularModule T.toDGA)).toFun
      (((tensorCompFunctor S.P_T_dual).map (S.leftDiagAug ≫ S.matrixSubstRegularIso.inv)).toFun
        (((tensorDGFunctor S.P_T_dual).pure S.leftDiagRes.rightModule).toLinearMap z' y')) =
    aug ((S.diagComparisonRight idT idT).toFun
      (S.leftDiagTensorDualIso.hom.toFun
        (((tensorDGFunctor S.P_T_dual).pure S.leftDiagRes.rightModule).toLinearMap z' y')))
  rw [tensorCompFunctor_map_pure']
  refine (S.tensorDualAdjMatrixSubst_counit_pure (regularModule T.toDGA)
      ((S.leftDiagAug ≫ S.matrixSubstRegularIso.inv).toFun z') y').trans ?_
  rw [S.leftDiagTensorDualIso_hom_pure z' y']
  change (∑ w : T.V, ∑ γ : CopyIdx T S.mult w, (augL z' w γ).1 * (y' w γ).1) =
    aug (S.diagComparisonLin idT idT (S.leftDiagTensorDualRaw z' y'))
  have hdiag_cell0 : ∀ (v : T.V) (a b : T.toDGA.A),
      aug (cell0 (R_L := D₀) (R_R := D₀) v PUnit.unit PUnit.unit a b) =
        a * (T.vertexIdem v).val * b := fun v a b ↦ by
    change ∑ w : T.V, ((cellAug D₀).toFun (cell0 (R_L := D₀) (R_R := D₀) v PUnit.unit PUnit.unit a b) w PUnit.unit).1 = _
    have hterm : ∀ w : T.V,
        ((cellAug D₀).toFun (cell0 (R_L := D₀) (R_R := D₀) v PUnit.unit PUnit.unit a b) w PUnit.unit).1 =
          a * ((T.vertexIdem v).val * b * (T.vertexIdem w).val) := fun w ↦ by
      rw [cellAug_cell0 D₀ v PUnit.unit a b w PUnit.unit]
      congr 1
      exact MatrixRep.ofHom_evalEntry_eq_corner T idT v w b
    simp_rw [hterm, ← mul_assoc, ← Finset.mul_sum, show (∑ w : T.V, (T.vertexIdem w).val) = 1 from PathAlg.sum_e,
      mul_one]
  have hdiag_cell1 : ∀ (g : T.G) (a b : T.toDGA.A),
      aug (cell1 (R_L := D₀) (R_R := D₀) g PUnit.unit PUnit.unit a b) = 0 := fun g a b ↦ by
    change ∑ w : T.V, ((cellAug D₀).toFun (cell1 (R_L := D₀) (R_R := D₀) g PUnit.unit PUnit.unit a b) w PUnit.unit).1 = 0
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [cellAug_cell1 D₀ g PUnit.unit a b]; rfl
  have hdiag_leftSMul : ∀ (a : T.toDGA.A) (z₁ : CellCarrier T D₀ D₀),
      aug (cellLeftSMul a z₁) = a * aug z₁ := fun a z₁ ↦ by
    induction z₁ using cellCarrier_induction with
    | h0 =>
      rw [show cellLeftSMul a (0 : CellCarrier T D₀ D₀) = 0 from (cellCarrierLeftModule T D₀ D₀).smul_zero a,
        map_zero, mul_zero]
    | hadd z₁ z₂ h₁ h₂ => rw [cellLeftSMul_add, map_add, h₁, h₂, map_add, mul_add]
    | hc0 v' α' β' a' b' =>
      cases α'; cases β'; rw [cellLeftSMul_cell0, hdiag_cell0, hdiag_cell0, mul_assoc, mul_assoc, mul_assoc]
    | hc1 g' α' β' a' b' =>
      cases α'; cases β'; rw [cellLeftSMul_cell1, hdiag_cell1, hdiag_cell1, mul_zero]
  have hdiag_rightSMul : ∀ (b : T.toDGA.A) (z₁ : CellCarrier T D₀ D₀),
      aug (MulOpposite.op b • z₁) = MulOpposite.op b • aug z₁ := fun b z₁ ↦
    (diagAug T).map_smul z₁ b
  have hdiag_cellDeriv : ∀ (u v : T.V) (x : PathAlg k T.toFreeGradedQuiver),
      aug (cellDeriv D₀ D₀ u v PUnit.unit PUnit.unit x) = 0 := fun u v x ↦ by
    have hpath : ∀ {u' v'} (p : GPath T.toFreeGradedQuiver u' v'),
        aug (cellDerivPath D₀ D₀ p PUnit.unit PUnit.unit) = 0 := by
      intro u' v' p
      induction p with
      | nil _ => rw [cellDerivPath, map_zero]
      | cons g q ih =>
        simp only [cellDerivPath, Finset.univ_unique, Finset.sum_singleton,
          show (default : D₀.Idx (T.tgt g)) = PUnit.unit from rfl, map_add, map_zsmul, hdiag_cell1, zero_add]
        rw [hdiag_leftSMul, ih, mul_zero, smul_zero]
    induction x using PathAlg.induction_word with
    | zero => rw [map_zero, map_zero]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | smul c x hx => rw [map_smul, map_smul, hx, smul_zero]
    | ofWord w =>
      rcases w with ⟨u', v', p⟩
      simp only [cellDeriv, PathAlg.liftWord_ofWord]
      split_ifs with hu hv
      · subst hu; subst hv; exact hpath p
      · exact map_zero _
      · exact map_zero _
  have hraw_add_left : ∀ z₁ z₂, S.leftDiagTensorDualRaw (z₁ + z₂) y' =
      S.leftDiagTensorDualRaw z₁ y' + S.leftDiagTensorDualRaw z₂ y' :=
    map_add (S.leftDiagTensorDualRaw.flip y')
  induction z' using cellCarrier_induction with
  | h0 =>
    rw [map_zero augL, show S.leftDiagTensorDualRaw 0 y' = 0 by simp, map_zero, map_zero]
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
    change (0 : T.toDGA.A) * (y' w γ).1 = 0
    exact zero_mul _
  | hadd z₁ z₂ h₁ h₂ =>
    rw [map_add augL, hraw_add_left, map_add, map_add]
    have hL : (∑ w : T.V, ∑ γ : CopyIdx T S.mult w,
          ((augL z₁ + augL z₂) w γ).1 * (y' w γ).1) =
        (∑ w : T.V, ∑ γ : CopyIdx T S.mult w, (augL z₁ w γ).1 * (y' w γ).1) +
        (∑ w : T.V, ∑ γ : CopyIdx T S.mult w, (augL z₂ w γ).1 * (y' w γ).1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ add_mul _ _ _
    rw [hL, h₁, h₂]
  | hc0 v α β a t =>
    cases β
    let tP : PathAlg k T.toFreeGradedQuiver := t
    have hL_entry : ∀ w γ, (augL (cell0 (R_L := S₀) (R_R := D₀) v α PUnit.unit a t) w γ).1 =
        a * S.toMatrixRep.evalEntry v w α γ tP := fun w γ ↦
      cellAug_cell0 S₀ v α a t w γ
    simp_rw [hL_entry, mul_assoc, ← Finset.mul_sum]
    rw [S.leftDiagTensorDualRaw_cell0, map_sum, map_sum, Finset.sum_eq_single α]
    · simp only [diagComparisonLin_cell0, ↓reduceIte, hdiag_cell0, mul_assoc]
      rw [((S.dualLeftAction t y') v α).2]
      rfl
    · intro γ _ hγ
      simp only [diagComparisonLin_cell0, Ne.symm hγ, ↓reduceIte, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  | hc1 g α β a t =>
    cases β
    have hL0 : augL (cell1 (R_L := S₀) (R_R := D₀) g α PUnit.unit a t) = 0 := by
      funext w; funext γ; apply Subtype.ext
      exact congrArg (fun (f : RepCarrier S₀) ↦ (f w γ).1) (cellAug_cell1 S₀ g α a t)
    rw [hL0]
    have hL_sum : (∑ w : T.V, ∑ γ : CopyIdx T S.mult w,
        ((0 : MatrixSubstCarrier S (regularModule T.toDGA)) w γ).1 * (y' w γ).1) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
      change (0 : T.toDGA.A) * (y' w γ).1 = 0
      exact zero_mul _
    rw [hL_sum, S.leftDiagTensorDualRaw_cell1, map_sum, map_sum]
    symm
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    rw [diagComparisonLin_cell1, hdiag_leftSMul, hdiag_rightSMul, hdiag_cellDeriv, smul_zero, mul_zero]

/-! #### Shift compatibility of `tensorDualAdjP_T.counit`, `homotopyAdj.counit`, and `derivedAdj.counit` -/

/-- Canonical shift isomorphism `S.matrixSubstMod (shift M m) ≅ shift (S.matrixSubstMod M) m`
(the identity on underlying functions). -/
def matrixSubstShiftIso (S : DGMatrixSubst T)
    (M : DifferentialGradedModule.{u, u, u} T.toDGA) (m : ℤ) :
    S.matrixSubstMod (DifferentialGradedModule.shift M m) ≅
      DifferentialGradedModule.shift (S.matrixSubstMod M) m := by
  let fwd : S.matrixSubstMod (DifferentialGradedModule.shift M m) ⟶
      DifferentialGradedModule.shift (S.matrixSubstMod M) m :=
    { toFun :=
        { toFun := fun f v α ↦ ⟨(f v α).1, (f v α).2⟩
          map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
          map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      map_smul := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_grading := fun _ _ hf ↦ hf
      map_d := LinearMap.ext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  exact dgModuleIsoOfBijective fwd
    (fun f v α ↦ ⟨(f v α).1, (f v α).2⟩)
    (fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl)
    (fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl)

/-- Shift compatibility of `S.tensorDualAdjMatrixSubst.counit`. -/
lemma tensorDualAdjMatrixSubst_counit_shift (S : DGMatrixSubst T)
    (M : DifferentialGradedModule.{u, u, u} T.toDGA) (m : ℤ) :
    (tensorCompFunctor S.P_T_dual).map (S.matrixSubstShiftIso M m).inv ≫
        S.tensorDualAdjMatrixSubst.counit.app (DifferentialGradedModule.shift M m) =
      ((tensorCompFunctor S.P_T_dual).commShiftIso m).hom.app (S.matrixSubstMod M) ≫
        (DifferentialGradedModule.shiftFunctor T.toDGA m).map
          (S.tensorDualAdjMatrixSubst.counit.app M) := by
  refine tensorObj_hom_ext S.P_T_dual (DifferentialGradedModule.shift (S.matrixSubstMod M) m) _ _ fun f y ↦ ?_
  let f' : MatrixSubstCarrier S M := f
  let y' : DualCarrier S := y
  have hL : (S.tensorDualAdjMatrixSubst.counit.app (DifferentialGradedModule.shift M m)).toFun
        (((tensorCompFunctor S.P_T_dual).map (S.matrixSubstShiftIso M m).inv).toFun
          (((tensorDGFunctor S.P_T_dual).pure (DifferentialGradedModule.shift (S.matrixSubstMod M) m)).toLinearMap f' y')) =
      ∑ v : T.V, ∑ α : CopyIdx T S.mult v, MulOpposite.op (y' v α).1 • (f' v α).1 := by
    have hp := tensorCompFunctor_map_pure' S.P_T_dual (S.matrixSubstShiftIso M m).inv f' y'
    exact (congrArg (S.tensorDualAdjMatrixSubst.counit.app (DifferentialGradedModule.shift M m)).toFun hp).trans
      (S.tensorDualAdjMatrixSubst_counit_pure (DifferentialGradedModule.shift M m)
        ((S.matrixSubstShiftIso M m).inv.toFun f') y')
  have hR : ((DifferentialGradedModule.shiftFunctor T.toDGA m).map
          (S.tensorDualAdjMatrixSubst.counit.app M)).toFun
        ((((tensorCompFunctor S.P_T_dual).commShiftIso m).hom.app (S.matrixSubstMod M)).toFun
          (((tensorDGFunctor S.P_T_dual).pure (DifferentialGradedModule.shift (S.matrixSubstMod M) m)).toLinearMap f' y')) =
      ∑ v : T.V, ∑ α : CopyIdx T S.mult v, MulOpposite.op (y' v α).1 • (f' v α).1 := by
    rw [DifferentialGraded.Bimodule.commShiftIso_tensorCompFunctor_hom_app]
    have hp := DifferentialGraded.Bimodule.tensorShiftIso_inv_pure S.P_T_dual (S.matrixSubstMod M) m f' y'
    exact (congrArg (S.tensorDualAdjMatrixSubst.counit.app M).toFun hp).trans
      (S.tensorDualAdjMatrixSubst_counit_pure M f' y')
  exact hL.trans hR.symm

/-- `S.tensorDualAdjP_T.counit` commutes with the shift on `DifferentialGradedModule T.toDGA`. -/
lemma tensorDualAdjP_T_counit_commShift (S : DGMatrixSubst T) :
    NatTrans.CommShift S.tensorDualAdjP_T.counit ℤ := by
  refine ⟨fun m ↦ ?_⟩
  ext M
  have hc_app : ∀ N : DifferentialGradedModule.{u, u, u} T.toDGA,
      S.tensorDualAdjP_T.counit.app N =
        (tensorCompFunctor S.P_T_dual).map (S.tensorP_TIso.hom.app N) ≫
          S.tensorDualAdjMatrixSubst.counit.app N := fun N ↦ by
    change (S.tensorDualAdjMatrixSubst.ofNatIsoRight S.tensorP_TIso.symm).counit.app N = _
    simp [Adjunction.ofNatIsoRight]
  have hP_shift : (((tensorCompFunctor S.P_T).commShiftIso m).hom.app M) ≫
      (DifferentialGradedModule.shiftFunctor T.toDGA m).map (S.tensorP_TIso.hom.app M) =
      S.tensorP_TIso.hom.app (DifferentialGradedModule.shift M m) ≫ (S.matrixSubstShiftIso M m).hom := by
    refine tensorObj_hom_ext S.P_T (DifferentialGradedModule.shift M m) _ _ fun u p ↦ ?_
    change ((DifferentialGradedModule.shiftFunctor T.toDGA m).map (S.tensorP_TIso.hom.app M)).toFun
        ((((tensorCompFunctor S.P_T).commShiftIso m).hom.app M).toFun
          (((tensorDGFunctor S.P_T).pure (DifferentialGradedModule.shift M m)).toLinearMap u p)) =
      (S.matrixSubstShiftIso M m).hom.toFun
        ((S.tensorP_TIso.hom.app (DifferentialGradedModule.shift M m)).toFun
          (((tensorDGFunctor S.P_T).pure (DifferentialGradedModule.shift M m)).toLinearMap u p))
    rw [DifferentialGraded.Bimodule.commShiftIso_tensorCompFunctor_hom_app]
    have hstep := congrArg
      (fun z : ((tensorDGFunctor S.P_T).functor.obj M).M ↦ (S.tensorP_TIso.hom.app M).toFun z)
      (DifferentialGraded.Bimodule.tensorShiftIso_inv_pure S.P_T M m u p)
    refine hstep.trans ?_
    funext v; funext α; apply Subtype.ext
    have hL := S.tensorP_TIsoComp_hom_pure M u p v α
    have hR := S.tensorP_TIsoComp_hom_pure (DifferentialGradedModule.shift M m) u p v α
    exact hL.trans hR.symm
  have hsq : (tensorCompFunctor S.P_T_dual).map (((tensorCompFunctor S.P_T).commShiftIso m).hom.app M) ≫
      ((tensorCompFunctor S.P_T_dual).commShiftIso m).hom.app ((tensorCompFunctor S.P_T).obj M) ≫
      (DifferentialGradedModule.shiftFunctor T.toDGA m).map (S.tensorDualAdjP_T.counit.app M) =
      S.tensorDualAdjP_T.counit.app (DifferentialGradedModule.shift M m) := by
    rw [hc_app M, hc_app (DifferentialGradedModule.shift M m), Functor.map_comp]
    have hnat : (tensorCompFunctor S.P_T_dual).map
          ((DifferentialGradedModule.shiftFunctor T.toDGA m).map (S.tensorP_TIso.hom.app M)) ≫
        ((tensorCompFunctor S.P_T_dual).commShiftIso m).hom.app (S.matrixSubstMod M) =
        ((tensorCompFunctor S.P_T_dual).commShiftIso m).hom.app ((tensorCompFunctor S.P_T).obj M) ≫
        (DifferentialGradedModule.shiftFunctor T.toDGA m).map
          ((tensorCompFunctor S.P_T_dual).map (S.tensorP_TIso.hom.app M)) :=
      ((tensorCompFunctor S.P_T_dual).commShiftIso m).hom.naturality (S.tensorP_TIso.hom.app M)
    rw [← Category.assoc (((tensorCompFunctor S.P_T_dual).commShiftIso m).hom.app _),
      ← hnat, ← Category.assoc ((tensorCompFunctor S.P_T_dual).map _),
      ← Category.assoc ((tensorCompFunctor S.P_T_dual).map _),
      ← Functor.map_comp, hP_shift, Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    rw [← S.tensorDualAdjMatrixSubst_counit_shift M m, ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app, Category.assoc]
  change _ = S.tensorDualAdjP_T.counit.app (DifferentialGradedModule.shift M m) ≫ 𝟙 _
  rw [Category.comp_id]
  exact hsq

/-- `S.homotopyAdj.counit` commutes with the shift on `HomotopyCategory T.toDGA`. -/
lemma homotopyAdj_counit_commShift (S : DGMatrixSubst T) :
    NatTrans.CommShift S.homotopyAdj.counit ℤ := by
  have : NatTrans.CommShift S.tensorDualAdjP_T.counit ℤ := S.tensorDualAdjP_T_counit_commShift
  let Q := toHomotopyCategory T.toDGA
  let F := tensorCompFunctor S.P_T
  let G := tensorCompFunctor S.P_T_dual
  let F' := tensorHomotopyFunctor S.P_T
  let G' := tensorHomotopyFunctor S.P_T_dual
  let eF := tensorCompFunctor_quotient S.P_T
  let eG := tensorCompFunctor_quotient S.P_T_dual
  let εAux : Q ⋙ (F' ⋙ G') ⟶ Q ⋙ 𝟭 (HomotopyCategory T.toDGA) :=
    (Functor.associator Q F' G').inv ≫
      Functor.whiskerRight eF.inv G' ≫
      (Functor.associator F Q G').hom ≫
      Functor.whiskerLeft F eG.inv ≫
      (Functor.associator F G Q).inv ≫
      Functor.whiskerRight S.tensorDualAdjP_T.counit Q ≫
      Q.leftUnitor.hom ≫ Q.rightUnitor.inv
  have h1 : NatTrans.CommShift (Functor.associator Q F' G').inv ℤ := inferInstance
  have h2 : NatTrans.CommShift (Functor.whiskerRight eF.inv G') ℤ := inferInstance
  have h3 : NatTrans.CommShift (Functor.associator F Q G').hom ℤ := inferInstance
  have h4 : NatTrans.CommShift (Functor.whiskerLeft F eG.inv) ℤ := inferInstance
  have h5 : NatTrans.CommShift (Functor.associator F G Q).inv ℤ := inferInstance
  have h6 : NatTrans.CommShift (Functor.whiskerRight S.tensorDualAdjP_T.counit Q) ℤ := inferInstance
  have h7 : NatTrans.CommShift Q.leftUnitor.hom ℤ := inferInstance
  have h8 : NatTrans.CommShift Q.rightUnitor.inv ℤ := inferInstance
  have h78 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h7 h8
  have h678 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h6 h78
  have h5678 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h5 h678
  have h45678 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h4 h5678
  have h345678 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h3 h45678
  have h2345678 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h2 h345678
  have hεAux : NatTrans.CommShift εAux ℤ :=
    @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h1 h2345678
  have hwh : Functor.whiskerLeft (CategoryTheory.Quotient.functor (homotopyRel T.toDGA))
      S.homotopyAdj.counit = εAux := by
    ext M
    dsimp only [Functor.whiskerLeft_app]
    rw [S.homotopyAdj_counit_app M]
    change G'.map (eF.inv.app M) ≫ eG.inv.app (F.obj M) ≫ Q.map (S.tensorDualAdjP_T.counit.app M) = _
    simp only [εAux, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_inv_app, Category.comp_id]
    erw [Category.id_comp, Category.id_comp, Category.id_comp]
    rfl
  have : NatTrans.CommShift
      (Functor.whiskerLeft (CategoryTheory.Quotient.functor (homotopyRel T.toDGA))
        S.homotopyAdj.counit) ℤ := by
    rw [hwh]; exact hεAux
  exact NatTrans.commShift_of_whiskerLeft_quotientFunctor ℤ S.homotopyAdj.counit

/-- `S.derivedAdj.counit` commutes with the shift on `derivedCategory' T.toDGA`. -/
lemma derivedAdj_counit_commShift (S : DGMatrixSubst T) :
    NatTrans.CommShift S.derivedAdj.counit ℤ := by
  have : NatTrans.CommShift S.homotopyAdj.counit ℤ := S.homotopyAdj_counit_commShift
  let W := quasiIsomorphisms' T.toDGA
  let L := W.Q
  let F := tensorHomotopyFunctor S.P_T
  let G := tensorHomotopyFunctor S.P_T_dual
  let F' := derivedTensorFunctor S.P_T
  let G' := derivedTensorFunctor S.P_T_dual
  let eF : L ⋙ F' ≅ F ⋙ L := derivedTensorIsoOfPreservesQuasiIso S.P_T S.tensorPreservesQuasiIso_P_T
  let α : L ⋙ G' ⟶ G ⋙ L := derivedTensorFunctorCounit S.P_T_dual
  let lhsIso : L ⋙ (F' ⋙ G') ≅ (F ⋙ L) ⋙ G' :=
    (Functor.associator L F' G').symm ≪≫ Functor.isoWhiskerRight eF G'
  let rhsNT : (F ⋙ L) ⋙ G' ⟶ L ⋙ 𝟭 (derivedCategory' T.toDGA) :=
    (Functor.associator F L G').hom ≫
      Functor.whiskerLeft F α ≫
      (Functor.associator F G L).inv ≫
      Functor.whiskerRight S.homotopyAdj.counit L ≫
      L.leftUnitor.hom ≫ L.rightUnitor.inv
  have : NatTrans.CommShift eF.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (derivedTensorFunctorCounit S.P_T) ℤ)
  have hL1 : NatTrans.CommShift (Functor.associator L F' G').inv ℤ := inferInstance
  have hL2 : NatTrans.CommShift (Functor.whiskerRight eF.hom G') ℤ := inferInstance
  have hL : NatTrans.CommShift lhsIso.hom ℤ :=
    @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ hL1 hL2
  have hR1 : NatTrans.CommShift (Functor.associator F L G').hom ℤ := inferInstance
  have hR2 : NatTrans.CommShift (Functor.whiskerLeft F α) ℤ := inferInstance
  have hR3 : NatTrans.CommShift (Functor.associator F G L).inv ℤ := inferInstance
  have hR4 : NatTrans.CommShift (Functor.whiskerRight S.homotopyAdj.counit L) ℤ := inferInstance
  have hR5 : NatTrans.CommShift L.leftUnitor.hom ℤ := inferInstance
  have hR6 : NatTrans.CommShift L.rightUnitor.inv ℤ := inferInstance
  have hR56 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ hR5 hR6
  have hR456 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ hR4 hR56
  have hR3456 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ hR3 hR456
  have hR23456 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ hR2 hR3456
  have hR : NatTrans.CommShift rhsNT ℤ :=
    @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ hR1 hR23456
  have : NatTrans.CommShift (lhsIso.hom ≫ rhsNT) ℤ :=
    @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ hL hR
  have hfac : ∀ X : HomotopyCategory T.toDGA,
      G'.map (eF.inv.app X) ≫ S.derivedAdj.counit.app (L.obj X) =
        α.app (F.obj X) ≫ L.map (S.homotopyAdj.counit.app X) := fun X ↦ by
    have : F'.IsRightDerivedFunctor eF.inv W :=
      Functor.isRightDerivedFunctor_of_inverts W F' eF
    have : G'.IsLeftAdjoint :=
      (derivedTensorFunctor_adj_derivedHomFunctor S.P_T_dual).isLeftAdjoint
    exact S.homotopyAdj.derivedε_fac_app W α eF.inv X
  have hwh : Functor.whiskerLeft L S.derivedAdj.counit = lhsIso.hom ≫ rhsNT := by
    ext X
    dsimp only [Functor.whiskerLeft_app, NatTrans.comp_app, lhsIso, rhsNT, Iso.trans_hom,
      Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_inv_app, Functor.comp_obj, Functor.id_obj]
    simp only [Category.id_comp, Category.comp_id]
    have h1 := congrArg (fun f ↦ G'.map (eF.hom.app X) ≫ f) (hfac X)
    rw [← Category.assoc, ← G'.map_comp, Iso.hom_inv_id_app, G'.map_id, Category.id_comp] at h1
    rw [Category.id_comp]
    exact h1
  have heq : S.derivedAdj.counit =
      Localization.liftNatTrans L W (L ⋙ (F' ⋙ G')) (L ⋙ 𝟭 (derivedCategory' T.toDGA))
        (F' ⋙ G') (𝟭 (derivedCategory' T.toDGA)) (lhsIso.hom ≫ rhsNT) := by
    apply Localization.natTrans_ext L W
    intro X
    change (Functor.whiskerLeft L S.derivedAdj.counit).app X = _
    rw [hwh]
    simp [Localization.liftNatTrans_app]
  rw [heq]
  exact Localization.liftNatTrans_compLeft_commShift L W (F' ⋙ G') (𝟭 (derivedCategory' T.toDGA))
    ℤ (lhsIso.hom ≫ rhsNT)

/-! #### Main Theorem: Reduced-diagonal full-faithfulness criterion (Part 2) -/

/-- If `Γ Δ_T → Δ_T` is a quasi-isomorphism, then `S.derivedAdj.counit` is invertible at
the regular generator `T`. -/
theorem isIso_derivedAdj_counit_regular (S : DGMatrixSubst T)
    {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (hred : QuasiIso ((forgetToCochainComplex _).map (S.diagComparisonRight π π))) :
    IsIso (S.derivedAdj.counit.app ((toDerivedCategory' T.toDGA).obj (regularModule T.toDGA))) := by
  let Q := toHomotopyCategory T.toDGA
  let W := quasiIsomorphisms' T.toDGA
  let L := W.Q
  let F := tensorHomotopyFunctor S.P_T
  let G := tensorHomotopyFunctor S.P_T_dual
  let F' := derivedTensorFunctor S.P_T
  let G' := derivedTensorFunctor S.P_T_dual
  let eF : L ⋙ F' ≅ F ⋙ L := derivedTensorIsoOfPreservesQuasiIso S.P_T S.tensorPreservesQuasiIso_P_T
  let α : L ⋙ G' ⟶ G ⋙ L := derivedTensorFunctorCounit S.P_T_dual
  let N := regularModule T.toDGA
  let R := S.leftDiagRes.rightModule
  let q₁ : R ⟶ S.matrixSubstMod N := S.leftDiagAug ≫ S.matrixSubstRegularIso.inv
  let q : R ⟶ (tensorCompFunctor S.P_T).obj N := q₁ ≫ S.tensorP_TIso.inv.app N
  have hq₁ : QuasiIso ((forgetToCochainComplex T.toDGA).map q₁) := by
    dsimp only [q₁]
    rw [Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).2 S.quasiIso_leftDiagAug
  have hq : QuasiIso ((forgetToCochainComplex T.toDGA).map q) := by
    dsimp only [q]; rw [Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).2 hq₁
  -- Lift `q` to `j : Q.obj R ⟶ F.obj (Q.obj N)` in `K(T)`.
  let j : Q.obj R ⟶ F.obj (Q.obj N) := Q.map q ≫ (tensorCompFunctor_quotient S.P_T).hom.app N
  have hj_iso : IsIso (L.map j) := by
    dsimp only [j]; rw [Functor.map_comp]
    have : IsIso (L.map (Q.map q)) := (isIso_q_map_toHomotopyCategory_map_iff T.toDGA q).2 hq
    infer_instance
  -- Compare `(G'.map (L.map j)) ≫ (G'.map (eF.inv.app (Q.obj N))) ≫ counit.app (L.obj (Q.obj N))`
  -- with `α.app (Q.obj R) ≫ L.map (G.map j ≫ S.homotopyAdj.counit.app (Q.obj N))`.
  have hfac : G'.map (eF.inv.app (Q.obj N)) ≫ S.derivedAdj.counit.app (L.obj (Q.obj N)) =
      α.app (F.obj (Q.obj N)) ≫ L.map (S.homotopyAdj.counit.app (Q.obj N)) := by
    have : F'.IsRightDerivedFunctor eF.inv W :=
      Functor.isRightDerivedFunctor_of_inverts W F' eF
    have : G'.IsLeftAdjoint :=
      (derivedTensorFunctor_adj_derivedHomFunctor S.P_T_dual).isLeftAdjoint
    exact S.homotopyAdj.derivedε_fac_app W α eF.inv (Q.obj N)
  have hnat_α : G'.map (L.map j) ≫ α.app (F.obj (Q.obj N)) =
      α.app (Q.obj R) ≫ L.map (G.map j) :=
    α.naturality j
  have hcomp_eq : G'.map (L.map j) ≫ G'.map (eF.inv.app (Q.obj N)) ≫
        S.derivedAdj.counit.app (L.obj (Q.obj N)) =
      α.app (Q.obj R) ≫ L.map (G.map j ≫ S.homotopyAdj.counit.app (Q.obj N)) := by
    rw [hfac, reassoc_of% hnat_α, ← L.map_comp]
  -- Simplify `G.map j ≫ S.homotopyAdj.counit.app (Q.obj N)`.
  have hG_counit : G.map j ≫ S.homotopyAdj.counit.app (Q.obj N) =
      (tensorCompFunctor_quotient S.P_T_dual).inv.app R ≫
        Q.map ((tensorCompFunctor S.P_T_dual).map q₁ ≫ S.tensorDualAdjMatrixSubst.counit.app N) := by
    rw [S.homotopyAdj_counit_app N]
    dsimp only [j]
    change G.map (Q.map q ≫ (tensorCompFunctor_quotient S.P_T).hom.app N) ≫
      G.map ((tensorCompFunctor_quotient S.P_T).inv.app N) ≫ _ = _
    rw [G.map_comp, Category.assoc, ← G.map_comp_assoc ((tensorCompFunctor_quotient S.P_T).hom.app N),
      Iso.hom_inv_id_app, G.map_id, Category.id_comp]
    have hnatG : G.map (Q.map q) ≫ (tensorCompFunctor_quotient S.P_T_dual).inv.app ((tensorCompFunctor S.P_T).obj N) =
        (tensorCompFunctor_quotient S.P_T_dual).inv.app R ≫ Q.map ((tensorCompFunctor S.P_T_dual).map q) :=
      (tensorCompFunctor_quotient S.P_T_dual).inv.naturality q
    rw [← Category.assoc, hnatG, Category.assoc, ← Q.map_comp]
    congr 2
    have hcP : S.tensorDualAdjP_T.counit.app N =
        (tensorCompFunctor S.P_T_dual).map (S.tensorP_TIso.hom.app N) ≫
          S.tensorDualAdjMatrixSubst.counit.app N := by
      change (S.tensorDualAdjMatrixSubst.ofNatIsoRight S.tensorP_TIso.symm).counit.app N = _
      simp [Adjunction.ofNatIsoRight]
    rw [hcP]
    dsimp only [q]
    rw [Functor.map_comp, Category.assoc]
    congr 1
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  -- Show `(tensorCompFunctor S.P_T_dual).map q₁ ≫ S.tensorDualAdjMatrixSubst.counit.app N` is a quasi-iso!
  have hcomp_qiso : QuasiIso ((forgetToCochainComplex T.toDGA).map
      ((tensorCompFunctor S.P_T_dual).map q₁ ≫ S.tensorDualAdjMatrixSubst.counit.app N)) := by
    dsimp only [q₁, N]
    rw [S.leftDiag_counit_eq, Functor.map_comp, Functor.map_comp]
    have h1 : QuasiIso ((forgetToCochainComplex T.toDGA).map
        (S.diagComparisonRight (DifferentialGradedAlgebra.idHom T.toDGA)
          (DifferentialGradedAlgebra.idHom T.toDGA))) :=
      S.quasiIso_diagComparisonRight_id_of_reduced' π hπ hred
    have h2 : QuasiIso ((forgetToCochainComplex T.toDGA).map (diagAug T)) :=
      quasiIso_diagAug T
    have h12 : QuasiIso ((forgetToCochainComplex T.toDGA).map
          (S.diagComparisonRight (DifferentialGradedAlgebra.idHom T.toDGA)
            (DifferentialGradedAlgebra.idHom T.toDGA)) ≫
        (forgetToCochainComplex T.toDGA).map (diagAug T)) :=
      quasiIso_comp _ _
    exact (quasiIso_iff_comp_left _ _).2 h12
  -- Conclude invertibility on the RHS and cancel the left isomorphisms.
  have hα_iso : IsIso (α.app (Q.obj R)) :=
    isIso_derivedTensorFunctorCounit_cellBimodule _ _ S.P_T_dual
  have hG_iso : IsIso (L.map (G.map j ≫ S.homotopyAdj.counit.app (Q.obj N))) := by
    rw [hG_counit, Functor.map_comp]
    have : IsIso (L.map (Q.map ((tensorCompFunctor S.P_T_dual).map q₁ ≫
        S.tensorDualAdjMatrixSubst.counit.app N))) :=
      (isIso_q_map_toHomotopyCategory_map_iff T.toDGA _).2 hcomp_qiso
    infer_instance
  have hprod : IsIso (G'.map (L.map j) ≫ G'.map (eF.inv.app (Q.obj N)) ≫
      S.derivedAdj.counit.app (L.obj (Q.obj N))) := by
    rw [hcomp_eq]; infer_instance
  have hprod2 : IsIso (G'.map (eF.inv.app (Q.obj N)) ≫ S.derivedAdj.counit.app (L.obj (Q.obj N))) :=
    IsIso.of_isIso_comp_left (G'.map (L.map j)) _
  exact IsIso.of_isIso_comp_left (G'.map (eF.inv.app (Q.obj N)))
    (S.derivedAdj.counit.app (L.obj (Q.obj N)))

/-- If `Γ Δ_T → Δ_T` is a quasi-isomorphism, then the counit of `S.derivedAdj` is a natural
isomorphism on all of `D(T)`. -/
theorem isIso_derivedAdj_counit_of_reducedDiagonal_quasiIso' (S : DGMatrixSubst T)
    {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (hred : QuasiIso ((forgetToCochainComplex _).map (S.diagComparisonRight π π))) :
    IsIso S.derivedAdj.counit := by
  have : NatTrans.CommShift S.derivedAdj.counit ℤ := S.derivedAdj_counit_commShift
  have := (derivedTensorFunctor_adj_derivedHomFunctor S.P_T).leftAdjoint_preservesColimits
  have := (derivedTensorFunctor_adj_derivedHomFunctor S.P_T_dual).leftAdjoint_preservesColimits
  exact isIso_of_regular S.derivedAdj.counit (S.isIso_derivedAdj_counit_regular π hπ hred)

/-- **Main Full-Faithfulness Criterion (Part 2):**
If the explicit reduced-diagonal comparison chain map `S.reducedDiagComparison : Γ Δ_T → Δ_T`
of finite-dimensional complexes over `H⁰(T)` is a quasi-isomorphism, then the derived tensor
functor `derivedTensorFunctor S.P_T : D(T) ⥤ D(T)` is **fully faithful**. -/
def fullyFaithful_of_reducedDiagonal_quasiIso' (S : DGMatrixSubst T)
    {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (π : T.toDGA.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (hred : QuasiIso ((forgetToCochainComplex _).map (S.diagComparisonRight π π))) :
    (derivedTensorFunctor S.P_T).FullyFaithful :=
  haveI := S.isIso_derivedAdj_counit_of_reducedDiagonal_quasiIso' π hπ hred
  S.derivedAdj.fullyFaithfulROfIsIsoCounit

/-- The criterion for the canonical `H⁰` quotient. -/
def fullyFaithful_of_reducedDiagonal_quasiIso (S : DGMatrixSubst T)
    (hred : QuasiIso ((forgetToCochainComplex _).map S.reducedDiagComparison)) :
    (derivedTensorFunctor S.P_T).FullyFaithful :=
  S.fullyFaithful_of_reducedDiagonal_quasiIso' _
    (isH0Quotient_h0QuotHom T.toDGA (isConnective_freeQuiver T)) hred

theorem isIso_derivedAdj_counit_of_reducedDiagonal_quasiIso (S : DGMatrixSubst T)
    (hred : QuasiIso ((forgetToCochainComplex _).map S.reducedDiagComparison)) :
    IsIso S.derivedAdj.counit :=
  S.isIso_derivedAdj_counit_of_reducedDiagonal_quasiIso' _
    (isH0Quotient_h0QuotHom T.toDGA (isConnective_freeQuiver T)) hred

end DGMatrixSubst

end GorensteinSymmetry.Part23
