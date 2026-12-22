module

public import GorensteinSymmetry.Part4.LeftInduced
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleFlip

/-! # Finite left induced bimodules have the duality property

For a finite-dimensional right dg module `N` over any `C`, `Ind N = A ⊠ N` has the duality
property `Good`. Over the base field (`C = k` in degree zero) this is an induction on `dim N`:
a nonzero element `w` in the lowest nonzero degree `m₀` gives a surjective chain map
`N → k[-m₀]` whose kernel is smaller, and the sequence `Ind K → Ind N → Ind k[-m₀]` splits
left-linearly. The quotient is of rank one. A general `C` reduces to the base field by
restriction of scalars, which does not change `Ind N` as a left module. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra GorensteinSymmetry.Part4
open scoped TensorProduct

namespace DifferentialGraded.Bimodule

universe u

variable {k : Type u} [Field k] {A : DifferentialGradedAlgebra.{u, u} k}
  {C C' : DifferentialGradedAlgebra.{u, u} k}

/-! ### Zero -/

/-- The zero left-linear chain map. -/
def LMap.zero (M : Bimodule A C) (M' : Bimodule A C') : LMap M M' where
  toFun := 0
  map_grading _ _ _ := Submodule.zero_mem _
  map_d _ := by simp
  map_lact _ _ := by simp

theorem Good.of_subsingleton {M : Bimodule A C} (h : ∀ x : M.rightModule.M, x = 0)
    {M' : Bimodule A C'} (h' : Good M') : Good M :=
  Good.of_retract (LMap.zero M M') (LMap.zero M' M) (fun x => (h _).trans (h x).symm) h'

/-! ### Rank one -/

variable (k) in
/-- The base field, as a dg algebra in degree zero. -/
abbrev K0 : DifferentialGradedAlgebra.{u, u} k := degreeZero k k

/-- The right action of the base field, as a local instance. -/
@[instance_reducible] def rmodK0 (N : DifferentialGradedModule.{u, u, u} (K0 k)) :
    Module (MulOpposite k) N.M := N.rmodule

attribute [local instance] rmodK0

theorem towerK0 (N : DifferentialGradedModule.{u, u, u} (K0 k)) :
    IsScalarTower k (MulOpposite k) N.M := N.isScalarTower

attribute [local instance] towerK0

/-- The unit of `k[n]`. -/
def oneS (n : ℤ) : (shift (regularModule (K0 k)) n).M := (1 : k)

theorem oneS_mem (n : ℤ) : oneS n ∈ (shift (regularModule (K0 k)) n).grading (-n) := by
  change (1 : k) ∈ degreeZeroGrading k k (-n + n)
  rw [neg_add_cancel]
  simp [degreeZeroGrading]

/-- `Ind k[n] ≅ Aᵒᵖ`. -/
def ridS (A : DifferentialGradedAlgebra.{u, u} k) (n : ℤ) :
    (Ind A (shift (regularModule (K0 k)) n)).rightModule.M ≃ₗ[k] (oppAlgebra A).A :=
  TensorProduct.rid k (oppAlgebra A).A

theorem ridS_itm (n : ℤ) (x : (oppAlgebra A).A) : ridS A n (itm _ x (oneS n)) = x := by
  change TensorProduct.rid k (oppAlgebra A).A (x ⊗ₜ[k] (1 : k)) = x
  rw [TensorProduct.rid_tmul, one_smul]

variable (A) in
theorem good_ind_rankOne (n : ℤ) : Good (Ind A (shift (regularModule (K0 k)) n)) := by
  have h1 : (1 : (oppAlgebra A).A) ∈ (oppAlgebra A).grading 0 :=
    SetLike.GradedOne.one_mem (A := (oppAlgebra A).grading)
  have hv := ind_tmul_mem (A := A) (shift (regularModule (K0 k)) n) h1 (oneS_mem n)
  refine good_rankOne hv ?_ ?_
  · have hgen : ∀ a, ridS A n (genL (Ind A (shift (regularModule (K0 k)) n)) (itm _ 1 (oneS n)) a) =
        (opposite k A).equiv.symm a := by
      intro a
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
      | @homogeneous j a =>
        rw [genL_apply, lact_ind_tmul _ a.2 h1 (oneS_mem n), mul_zero, Int.negOnePow_zero,
          one_smul, one_mul, ridS_itm]
    have : ⇑(genL (Ind A (shift (regularModule (K0 k)) n)) (itm _ 1 (oneS n))) =
        (ridS A n).symm ∘ (opposite k A).equiv.symm := by
      funext a
      rw [Function.comp_apply, ← hgen a, LinearEquiv.symm_apply_apply]
    rw [this]
    exact (ridS A n).symm.bijective.comp (opposite k A).equiv.symm.bijective
  · change absModDifferential (regularModule (oppAlgebra A)) (shift (regularModule (K0 k)) n)
      ((1 : (oppAlgebra A).A) ⊗ₜ[k] oneS n) = 0
    rw [absModDifferential_tmul _ _ 0 ⟨1, h1⟩]
    have e1 : (regularModule (oppAlgebra A)).d 1 = 0 := DifferentialGradedAlgebra.d_one _
    have e2 : (shift (regularModule (K0 k)) n).d (oneS n) = 0 := by
      change (n.negOnePow • (0 : k →ₗ[k] k)) (1 : k) = 0
      simp
    change (regularModule (oppAlgebra A)).d 1 ⊗ₜ[k] oneS n +
      _ • ((1 : (oppAlgebra A).A) ⊗ₜ[k] (shift (regularModule (K0 k)) n).d (oneS n)) = 0
    rw [e1, e2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero]

/-! ### Graded components -/

section Proj

variable (N : DifferentialGradedModule.{u, u, u} (K0 k))

/-- The projection to degree `i`. -/
def projL (i : ℤ) : N.M →ₗ[k] N.M :=
  (N.grading i).subtype ∘ₗ DirectSum.component k ℤ (fun i => N.grading i) i ∘ₗ
    (DirectSum.decomposeLinearEquiv N.grading).toLinearMap

theorem projL_apply (i : ℤ) (x : N.M) :
    projL N i x = (DirectSum.decompose N.grading x i : N.M) := rfl

theorem projL_of_mem {i j : ℤ} {x : N.M} (hx : x ∈ N.grading j) :
    projL N i x = if j = i then x else 0 := by
  rw [projL_apply]
  split_ifs with h
  · subst h; rw [DirectSum.decompose_of_mem_same _ hx]
  · rw [DirectSum.decompose_of_mem_ne _ hx h]

theorem projL_mem (i : ℤ) (x : N.M) : projL N i x ∈ N.grading i :=
  (DirectSum.decompose N.grading x i).2

theorem projL_d (i : ℤ) (x : N.M) : projL N (i + 1) (N.d x) = N.d (projL N i x) :=
  decompose_map (m := 1) N.d (fun j y hy => N.d_mem j y hy) x i

theorem op_smul_eq (c : k) (x : N.M) : MulOpposite.op c • x = c • x := by
  have h : (MulOpposite.op c : MulOpposite k) = c • (MulOpposite.op (1 : k)) := by
    rw [← MulOpposite.op_smul, smul_eq_mul, mul_one]
  rw [h, smul_assoc, MulOpposite.op_one, one_smul]

end Proj

/-! ### The induction -/

section Step

variable (N : DifferentialGradedModule.{u, u, u} (K0 k)) (m₀ : ℤ)
  (hmin : ∀ i, i < m₀ → ∀ x, x ∈ N.grading i → x = 0) (w : N.M) (ξ : Module.Dual k N.M)
  (hξ : ξ w = 1) (hw : w ∈ N.grading m₀)

/-- `x ↦ ξ (x_{m₀})`. -/
def piL : N.M →ₗ[k] k := ξ ∘ₗ projL N m₀

include hmin in
/-- **The chain map to the lowest degree.** -/
def piH : N ⟶ shift (regularModule (K0 k)) (-m₀) where
  toFun := piL N m₀ ξ
  map_smul x c := by
    change piL N m₀ ξ (MulOpposite.op c • x) = piL N m₀ ξ x * c
    rw [op_smul_eq, map_smul, smul_eq_mul, mul_comm]
  map_grading i x hx := by
    change piL N m₀ ξ x ∈ degreeZeroGrading k k (i + -m₀)
    by_cases h : i = m₀
    · rw [h, add_neg_cancel]; simp [degreeZeroGrading]
    · rw [piL, LinearMap.comp_apply, projL_of_mem N hx, ite_eq_right_iff.mpr (fun h' => absurd h' h), map_zero]
      exact Submodule.zero_mem _
  map_d := LinearMap.ext fun x => by
    change piL N m₀ ξ (N.d x) = (-m₀).negOnePow • (0 : k →ₗ[k] k) (piL N m₀ ξ x)
    rw [LinearMap.zero_apply, smul_zero, piL, LinearMap.comp_apply,
      show m₀ = m₀ - 1 + 1 by ring, projL_d,
      hmin (m₀ - 1) (by omega) _ (projL_mem N _ x), map_zero, map_zero]

include hw hξ in
theorem piL_w : piL N m₀ ξ w = 1 := by
  rw [piL, LinearMap.comp_apply, projL_of_mem N hw, ite_cond_eq_true _ _ (eq_self _), hξ]

/-- `c ↦ c w`. -/
def sigL : (shift (regularModule (K0 k)) (-m₀)).M →ₗ[k] N.M := LinearMap.toSpanSingleton k N.M w

include hw in
theorem sigL_mem (i : ℤ) (c : (shift (regularModule (K0 k)) (-m₀)).M)
    (hc : c ∈ (shift (regularModule (K0 k)) (-m₀)).grading i) : sigL N m₀ w c ∈ N.grading i := by
  by_cases h : i = m₀
  · subst h; exact Submodule.smul_of_tower_mem _ _ hw
  · have hc0 : c = 0 := by
      change c ∈ degreeZeroGrading k k (i + -m₀) at hc
      have : i + -m₀ ≠ 0 := by omega
      simpa [degreeZeroGrading, this] using hc
    rw [hc0, map_zero]; exact Submodule.zero_mem _

include hw hξ in
theorem piL_sigL (c : (shift (regularModule (K0 k)) (-m₀)).M) : piL N m₀ ξ (sigL N m₀ w c) = c := by
  change piL N m₀ ξ ((show k from c) • w) = c
  rw [map_smul, piL_w N m₀ w ξ hξ hw, smul_eq_mul, mul_one]

include hw hξ in
theorem rho_mem (x : N.M) :
    x - sigL N m₀ w (piL N m₀ ξ x) ∈ (piH N m₀ hmin ξ).ker.restrictScalars k := by
  change piL N m₀ ξ (x - sigL N m₀ w (piL N m₀ ξ x)) = 0
  rw [map_sub, piL_sigL N m₀ w ξ hξ hw, sub_self]

/-- The retraction onto the kernel. -/
def rhoL : N.M →ₗ[k] (piH N m₀ hmin ξ).kernelObj.M :=
  LinearMap.codRestrict ((piH N m₀ hmin ξ).ker.restrictScalars k)
    (LinearMap.id - sigL N m₀ w ∘ₗ piL N m₀ ξ) (rho_mem N m₀ hmin w ξ hξ hw)

theorem rhoL_val (x : N.M) :
    (piH N m₀ hmin ξ).kernelι.toFun (rhoL N m₀ hmin w ξ hξ hw x) =
      x - sigL N m₀ w (piL N m₀ ξ x) := rfl

include hw in
theorem rhoL_mem (i : ℤ) (x : N.M) (hx : x ∈ N.grading i) :
    rhoL N m₀ hmin w ξ hξ hw x ∈ (piH N m₀ hmin ξ).kernelObj.grading i := by
  change (piH N m₀ hmin ξ).kernelι.toFun (rhoL N m₀ hmin w ξ hξ hw x) ∈ N.grading i
  rw [rhoL_val]
  refine Submodule.sub_mem _ hx (sigL_mem N m₀ w hw i _ ?_)
  exact (piH N m₀ hmin ξ).map_grading i x hx

/-- **The split sequence** `Ind K → Ind N → Ind k[-m₀]`. -/
def stepSplit :
    LSplit (Ind A (piH N m₀ hmin ξ).kernelObj) (Ind A N) (Ind A (shift (regularModule (K0 k)) (-m₀))) where
  f := indL (piH N m₀ hmin ξ).kernelι.toFun (piH N m₀ hmin ξ).kernelι.map_grading
    (fun x => LinearMap.congr_fun (piH N m₀ hmin ξ).kernelι.map_d x)
  g := indL (piH N m₀ hmin ξ).toFun (piH N m₀ hmin ξ).map_grading
    (fun x => LinearMap.congr_fun (piH N m₀ hmin ξ).map_d x)
  s := indG (sigL N m₀ w) (sigL_mem N m₀ w hw)
  π := indG (rhoL N m₀ hmin w ξ hξ hw) (rhoL_mem N m₀ hmin w ξ hξ hw)
  hπf x := by
    change indF _ (indF _ x) = x
    rw [indF_comp]
    have : rhoL N m₀ hmin w ξ hξ hw ∘ₗ (piH N m₀ hmin ξ).kernelι.toFun = LinearMap.id := by
      refine LinearMap.ext fun y => ?_
      apply (show Function.Injective (piH N m₀ hmin ξ).kernelι.toFun from
        fun a b h => Subtype.ext h)
      rw [LinearMap.comp_apply, rhoL_val,
        show piL N m₀ ξ ((piH N m₀ hmin ξ).kernelι.toFun y) = 0 from y.2, map_zero, sub_zero]
      rfl
    rw [this, indF_id]
  hgs x := by
    change indF _ (indF _ x) = x
    rw [indF_comp]
    have : (piH N m₀ hmin ξ).toFun ∘ₗ sigL N m₀ w = LinearMap.id :=
      LinearMap.ext fun c => piL_sigL N m₀ w ξ hξ hw c
    rw [this, indF_id]
  hdec x := by
    change indF _ (indF _ x) + indF _ (indF _ x) = x
    rw [indF_comp, indF_comp, ← indF_add]
    have : (piH N m₀ hmin ξ).kernelι.toFun ∘ₗ rhoL N m₀ hmin w ξ hξ hw +
        sigL N m₀ w ∘ₗ (piH N m₀ hmin ξ).toFun = LinearMap.id := by
      refine LinearMap.ext fun y => ?_
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      change (piH N m₀ hmin ξ).kernelι.toFun (rhoL N m₀ hmin w ξ hξ hw y) +
        sigL N m₀ w (piL N m₀ ξ y) = y
      rw [rhoL_val, sub_add_cancel]
    rw [this, indF_id]

end Step

variable (A) in
/-- **Finite left induced bimodules over the base field have the duality property.** -/
theorem good_ind_field : ∀ (r : ℕ) (N : DifferentialGradedModule.{u, u, u} (K0 k))
    [FiniteDimensional k N.M], Module.finrank k N.M = r → Good (Ind A N) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro N _ hr
  by_cases hN : ∀ x : N.M, x = 0
  · refine Good.of_subsingleton (fun x => ?_) (good_ind_rankOne A 0)
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [hN n]; exact TensorProduct.tmul_zero _ _
    | add x y hx hy => rw [hx, hy, add_zero]
  push_neg at hN
  obtain ⟨x₀, hx₀⟩ := hN
  -- the lowest nonzero degree
  have hind : iSupIndep N.grading :=
    (DirectSum.Decomposition.isInternal N.grading).submodule_iSupIndep
  letI := hind.fintypeNeBotOfFiniteDimensional
  set S : Finset ℤ := Finset.univ.image (fun i : {i // N.grading i ≠ ⊥} => (i : ℤ))
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine hx₀ (eq_zero_of_decompose (𝒱 := N.grading) fun j => ?_)
    by_contra hj
    have : N.grading j ≠ ⊥ := fun h =>
      hj ((Submodule.eq_bot_iff _).mp h _ (DirectSum.decompose N.grading x₀ j).2)
    have hmem : j ∈ S := Finset.mem_image.mpr ⟨⟨j, this⟩, Finset.mem_univ _, rfl⟩
    rw [hS] at hmem; exact Finset.notMem_empty _ hmem
  set m₀ := S.min' hS
  have hm₀ : N.grading m₀ ≠ ⊥ := by
    obtain ⟨⟨i, hi⟩, -, he⟩ := Finset.mem_image.mp (S.min'_mem hS)
    have he' : i = m₀ := he
    rw [← he']; exact hi
  have hmin : ∀ i, i < m₀ → ∀ x, x ∈ N.grading i → x = 0 := by
    intro i hi x hx
    by_contra hx0
    have hne : N.grading i ≠ ⊥ := fun h => hx0 ((Submodule.eq_bot_iff _).mp h x hx)
    have hmem : i ∈ S := Finset.mem_image.mpr ⟨⟨i, hne⟩, Finset.mem_univ _, rfl⟩
    exact absurd (S.min'_le i hmem) (not_le.mpr hi)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hm₀
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Module.Dual k N.M, ξ w = 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k N.M, φ w ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw0 ((Module.forall_dual_apply_eq_zero_iff k w).mp h)
    exact ⟨(φ w)⁻¹ • φ, by simp [hφ]⟩
  -- the kernel is smaller
  set π := piH N m₀ hmin ξ
  have hinj : Function.Injective π.kernelι.toFun := fun a b h => Subtype.ext h
  haveI : FiniteDimensional k π.kernelObj.M := FiniteDimensional.of_injective _ hinj
  have hlt : Module.finrank k π.kernelObj.M < r := by
    rw [← hr, ← LinearMap.finrank_range_of_inj hinj]
    refine Submodule.finrank_lt fun htop => ?_
    have hwr : w ∈ LinearMap.range π.kernelι.toFun := htop ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hwr
    have h0 : piL N m₀ ξ (π.kernelι.toFun y) = 0 := y.2
    rw [hy, piL_w N m₀ w ξ hξ hw] at h0
    exact one_ne_zero h0
  exact Good.of_split (stepSplit N m₀ hmin w ξ hξ hw) (ih _ hlt π.kernelObj rfl)
    (good_ind_rankOne A (-m₀))

variable (A) in
/-- **Finite left induced bimodules have the duality property.** -/
theorem good_ind (N : DifferentialGradedModule.{u, u, u} C) [FiniteDimensional k N.M] :
    Good (Ind A N) := by
  let N₀ := restrictScalars (baseHom C) N
  have : FiniteDimensional k N₀.M := ‹FiniteDimensional k N.M›
  have h₀ := good_ind_field A _ N₀ rfl
  exact Good.of_retract (indL (N' := N₀) LinearMap.id (fun _ _ h => h) (fun _ => rfl))
    (indL (N := N₀) (N' := N) LinearMap.id (fun _ _ h => h) (fun _ => rfl))
    (fun x => (indF_comp _ _ x).trans (indF_id x)) h₀

end DifferentialGraded.Bimodule
