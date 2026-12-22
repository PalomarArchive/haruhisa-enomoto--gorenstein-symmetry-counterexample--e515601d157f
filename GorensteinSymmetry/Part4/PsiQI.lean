module

public import GorensteinSymmetry.Part4.PsiMap
public import GorensteinSymmetry.Part5.AmplitudeReduction
public import GorensteinSymmetry.Part4.DegreeZeroTensor

/-! # `Hom_B(R^* ⊠ K, V) ≅ Hom_B(K, V) ⊗ R`

For a right dg `B`-module `R` with a homogeneous dual basis, the map
`c : Hom_B(K, V) ⊗ R → Hom_B(R^* ⊠ K, V)`, `c(h ⊗ r)(ξ ⊗ κ) = (-1)^{|r|} ξ(r) h(κ)`, is a
bijective map of complexes. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-! ### Precomposition with a homogeneous map of any degree -/

section PreD

variable {A₁ A₂ B C : DifferentialGradedAlgebra.{u, u} k} {T₁ : Bimodule A₁ B} {T₂ : Bimodule A₂ B}
  (V : Bimodule C B) {d : ℤ} (e : HomogeneousMap B T₁.rightModule T₂.rightModule d)

/-- Precomposition with `e` on homogeneous maps. -/
def precompD (n : ℤ) : HomogeneousMap B T₂.rightModule V.rightModule n →ₗ[k]
    HomogeneousMap B T₁.rightModule V.rightModule (n + d) where
  toFun g := homogeneousMapComp B rfl g e
  map_add' _ _ := Subtype.ext (LinearMap.add_comp _ _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

/-- The graded piece of precomposition with `e`. -/
def preDG (n : ℤ) : (homPres T₂ V).module.grading n →ₗ[k] (homPres T₁ V).module.grading (n + d) :=
  ((homPres T₁ V).homogeneousEquiv (n + d)).symm.toLinearMap ∘ₗ precompD V e n ∘ₗ
    ((homPres T₂ V).homogeneousEquiv n).toLinearMap

/-- Precomposition with `e : T₁ → T₂` of degree `d`, `Hom_B(T₂, V) → Hom_B(T₁, V)`. -/
def preD : (homBimod T₂ V).rightModule.M →ₗ[k] (homBimod T₁ V).rightModule.M :=
  (DirectSum.toModule k ℤ (homPres T₁ V).module.M
      (fun n ↦ ((homPres T₁ V).module.grading (n + d)).subtype ∘ₗ preDG V e n)).comp
    (DirectSum.decomposeLinearEquiv (homPres T₂ V).module.grading).toLinearMap

lemma preD_apply_grading (n : ℤ) (x : (homPres T₂ V).module.grading n) :
    preD V e (x : (homPres T₂ V).module.M) = (preDG V e n x : (homPres T₁ V).module.M) := by
  have hdec : DirectSum.decomposeLinearEquiv (homPres T₂ V).module.grading
      (x : (homPres T₂ V).module.M) =
      DirectSum.lof k ℤ (fun i ↦ (homPres T₂ V).module.grading i) n x := by simp
  unfold preD
  erw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdec, DirectSum.toModule_lof]
  rfl

lemma preD_mem {n : ℤ} {x : (homBimod T₂ V).rightModule.M}
    (hx : x ∈ (homBimod T₂ V).rightModule.grading n) :
    preD V e x ∈ (homBimod T₁ V).rightModule.grading (n + d) := by
  rw [show x = ((⟨x, hx⟩ : (homPres T₂ V).module.grading n) : (homPres T₂ V).module.M) from rfl,
    preD_apply_grading]
  exact (preDG V e n ⟨x, hx⟩).property

lemma hval_preD {n : ℤ} {x : (homBimod T₂ V).rightModule.M}
    (hx : x ∈ (homBimod T₂ V).rightModule.grading n) (z : T₁.rightModule.M) :
    hval T₁ V (preD_mem V e hx) z = hval T₂ V hx (e.val z) := by
  have h := preD_apply_grading V e n ⟨x, hx⟩
  rw [hval_congr (preD_mem V e hx) (preDG V e n ⟨x, hx⟩).property h rfl]
  simp only [hval, preDG, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Subtype.coe_eta, LinearEquiv.apply_symm_apply]
  rfl

end PreD

/-! ### Evaluation and insertion maps -/

section EvIns

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B : DifferentialGradedAlgebra.{u, u} k} {R K : DifferentialGradedModule.{u, u, u} B}

variable (K) in
/-- `K` as a `(k, B)`-bimodule. -/
abbrev Kd : Bimodule (DifferentialGradedAlgebra.degreeZero k k) B where
  rightModule := K
  leftAction := (Part5.degreeZeroLeftBimodule k B K).leftAction


/-- `ξ ⊗ κ ↦ ξ(r) κ`, of degree `|r|`. -/
def evK {q : ℤ} {r : R.M} (hr : r ∈ R.grading q) :
    HomogeneousMap B (TY R K).rightModule (Kd K).rightModule q :=
  ⟨TensorProduct.lift ((LinearMap.lsmul k K.M).compl₁₂ (evAt r) LinearMap.id), by
    refine ⟨fun i x hx ↦ ?_, fun b x ↦ ?_⟩
    · change x ∈ absModGrading (kDualOpp R) K i at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨p, t, l, n', hl, hn, rfl, rfl⟩ := hz
        change Part5.KDual.dualFun l r • n' ∈ _
        by_cases h : q = -p
        · subst h
          refine Submodule.smul_mem _ _ ?_
          have : n' ∈ K.grading (p + t + -p) := by rw [show p + t + -p = t by ring]; exact hn
          exact this
        · rw [dualFun_eq_zero hl hr h, zero_smul]
          exact zero_mem _
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · rw [TY_smul]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
      | tmul ξ κ =>
        rw [LinearMap.lTensor_tmul]
        change Part5.KDual.dualFun ξ r • (ExtTensor.rmul K b) κ =
          MulOpposite.op b • (Part5.KDual.dualFun ξ r • κ)
        rw [ExtTensor.rmul_apply, smul_comm]⟩

lemma evK_tmul {q : ℤ} {r : R.M} (hr : r ∈ R.grading q) (ξ : (kDualOpp R).M) (κ : K.M) :
    (evK (K := K) hr).val (ξ ⊗ₜ[k] κ) = Part5.KDual.dualFun ξ r • κ := rfl

/-- `κ ↦ ξ ⊗ κ`, of degree `|ξ|`. -/
def insK {p : ℤ} {ξ : (kDualOpp R).M} (hξ : ξ ∈ (kDualOpp R).grading p) :
    HomogeneousMap B (Kd K).rightModule (TY R K).rightModule p :=
  ⟨TensorProduct.mk k (kDualOpp R).M K.M ξ, by
    refine ⟨fun i x hx ↦ ?_, fun b x ↦ ?_⟩
    · have := absModTmul_mem (kDualOpp R) K p i ξ x hξ hx
      rwa [add_comm] at this
    · refine Eq.trans ?_ (TY_smul b (ξ ⊗ₜ[k] x)).symm
      rw [LinearMap.lTensor_tmul, ExtTensor.rmul_apply]
      rfl⟩

lemma insK_apply {p : ℤ} {ξ : (kDualOpp R).M} (hξ : ξ ∈ (kDualOpp R).grading p) (κ : K.M) :
    (insK (K := K) hξ).val κ = ξ ⊗ₜ[k] κ := rfl

end EvIns

/-! ### The map `c` and its inverse -/

section CIso

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B C : DifferentialGradedAlgebra.{u, u} k} (V : Bimodule C B)
  {R K : DifferentialGradedModule.{u, u, u} B} (E : KBasis R)

variable (K) in
/-- `Hom_B(K, V)`. -/
abbrev HKd : Bimodule C (DifferentialGradedAlgebra.degreeZero k k) := homBimod (Kd K) V

/-- `c : Hom_B(K, V) ⊗ R → Hom_B(R^* ⊠ K, V)`. -/
def cFun : (HKd V K).rightModule.M ⊗[k] R.M →ₗ[k] (HY V R K).rightModule.M :=
  ∑ i, ((E.deg i).negOnePow : ℤ) • TensorProduct.lift ((LinearMap.lsmul k _).compl₁₂
    (Part5.KDual.dualFun (E.ξ i)) (preD V (T₁ := TY R K) (T₂ := Kd K) (evK (E.r_mem i)))).flip

lemma cFun_tmul (h : (HKd V K).rightModule.M) (r : R.M) :
    cFun V E (h ⊗ₜ[k] r) = ∑ i, ((E.deg i).negOnePow : ℤ) •
      (E.ev i r • preD V (T₁ := TY R K) (T₂ := Kd K) (evK (E.r_mem i)) h) := by
  simp [cFun]

lemma cFun_term_mem {m q : ℤ} {h : (HKd V K).rightModule.M} (hh : h ∈ (HKd V K).rightModule.grading m)
    {r : R.M} (hr : r ∈ R.grading q) (i : E.ι) :
    ((E.deg i).negOnePow : ℤ) • (E.ev i r • preD V (T₁ := TY R K) (T₂ := Kd K) (evK (E.r_mem i)) h)
      ∈ (HY V R K).rightModule.grading (m + q) := by
  by_cases hq : q = E.deg i
  · subst hq
    exact zsmul_mem (Submodule.smul_mem _ _ (preD_mem V _ hh)) _
  · rw [E.ev_eq_zero hr hq, zero_smul, smul_zero]
    exact zero_mem _

lemma cFun_mem {m q : ℤ} {h : (HKd V K).rightModule.M} (hh : h ∈ (HKd V K).rightModule.grading m)
    {r : R.M} (hr : r ∈ R.grading q) : cFun V E (h ⊗ₜ[k] r) ∈ (HY V R K).rightModule.grading (m + q) := by
  rw [cFun_tmul]
  exact Submodule.sum_mem _ fun i _ ↦ cFun_term_mem V E hh hr i

lemma hval_cFun {m q : ℤ} {h : (HKd V K).rightModule.M} (hh : h ∈ (HKd V K).rightModule.grading m)
    {r : R.M} (hr : r ∈ R.grading q) (ξ : (kDualOpp R).M) (κ : K.M) :
    hval (TY R K) V (cFun_mem V E hh hr) (ξ ⊗ₜ[k] κ) =
      (q.negOnePow : ℤ) • (Part5.KDual.dualFun ξ r • hval (Kd K) V hh κ) := by
  have h1 := hval_sum (T := TY R K) (V := V) Finset.univ _ (cFun_term_mem V E hh hr)
    (by rw [← cFun_tmul]; exact cFun_mem V E hh hr) (ξ ⊗ₜ[k] κ)
  rw [hval_congr (cFun_mem V E hh hr)
    (Submodule.sum_mem _ fun i _ ↦ cFun_term_mem V E hh hr i) (cFun_tmul V E h r) rfl, h1]
  have h2 : ∀ i, hval (TY R K) V (cFun_term_mem V E hh hr i) (ξ ⊗ₜ[k] κ) =
      E.ev i r • ((q.negOnePow : ℤ) • (Part5.KDual.dualFun ξ (E.r i) • hval (Kd K) V hh κ)) := by
    intro i
    by_cases hq : q = E.deg i
    · subst hq
      have hp := preD_mem V (T₁ := TY R K) (T₂ := Kd K) (evK (E.r_mem i)) hh
      rw [hval_zsmul _ (Submodule.smul_mem _ _ hp), hval_smulk _ hp, hval_preD, evK_tmul,
        map_smul, smul_comm]
    · rw [hval_of_eq_zero _ (by rw [E.ev_eq_zero hr hq, zero_smul, smul_zero]),
        E.ev_eq_zero hr hq, zero_smul]
  simp only [h2]
  let G : R.M →ₗ[k] V.rightModule.M :=
    (q.negOnePow : ℤ) • (Part5.KDual.dualFun ξ).smulRight (hval (Kd K) V hh κ)
  exact (E.expand G r).symm

/-- The inverse of `c`: `H ↦ Σ_i (-1)^{|r_i|} H(ξ_i ⊗ -) ⊗ r_i`. -/
def dFun : (HY V R K).rightModule.M →ₗ[k] (HKd V K).rightModule.M ⊗[k] R.M :=
  ∑ i, ((E.deg i).negOnePow : ℤ) • ((TensorProduct.mk k _ _).flip (E.r i) ∘ₗ
    preD V (T₁ := Kd K) (T₂ := TY R K) (insK (E.ξ_mem i)))

lemma dFun_apply (H : (HY V R K).rightModule.M) :
    dFun V E H = ∑ i, ((E.deg i).negOnePow : ℤ) •
      (preD V (T₁ := Kd K) (T₂ := TY R K) (insK (E.ξ_mem i)) H ⊗ₜ[k] E.r i) := by
  simp [dFun]

lemma dFun_cFun (x : (HKd V K).rightModule.M ⊗[k] R.M) : dFun V E (cFun V E x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul h r =>
    induction h using DirectSum.Decomposition.inductionOn (HKd V K).rightModule.grading with
    | zero => simp
    | add h h' h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
    | @homogeneous m h =>
      induction r using DirectSum.Decomposition.inductionOn R.grading with
      | zero => simp
      | add r r' h1 h2 => rw [TensorProduct.tmul_add, map_add, map_add, h1, h2]
      | @homogeneous q r =>
        obtain ⟨h, hh⟩ := h
        obtain ⟨r, hr⟩ := r
        dsimp only
        have hX := cFun_mem V E hh hr
        have key : ∀ j, ((E.deg j).negOnePow : ℤ) •
            preD V (T₁ := Kd K) (T₂ := TY R K) (insK (E.ξ_mem j)) (cFun V E (h ⊗ₜ[k] r)) =
              E.ev j r • h := by
          intro j
          have hp := preD_mem V (T₁ := Kd K) (T₂ := TY R K) (insK (E.ξ_mem j)) hX
          by_cases hq : q = E.deg j
          · subst hq
            have hp' : ((E.deg j).negOnePow : ℤ) • preD V (T₁ := Kd K) (T₂ := TY R K)
                (insK (E.ξ_mem j)) (cFun V E (h ⊗ₜ[k] r)) ∈ (HKd V K).rightModule.grading m := by
              have := zsmul_mem hp ((E.deg j).negOnePow : ℤ)
              rwa [show m + E.deg j + -E.deg j = m by ring] at this
            refine hext hp' (Submodule.smul_mem _ _ hh) fun κ ↦ ?_
            rw [hval_smulk _ hh, hval_congr hp' (zsmul_mem hp _) rfl (by ring),
              hval_zsmul _ hp, hval_preD V _ hX, insK_apply, hval_cFun V E hh hr, smul_smul, ← Units.val_mul,
              Int.units_mul_self, Units.val_one, one_smul]
          · rw [E.ev_eq_zero hr hq, zero_smul]
            have hp' : ((E.deg j).negOnePow : ℤ) • preD V (T₁ := Kd K) (T₂ := TY R K)
                (insK (E.ξ_mem j)) (cFun V E (h ⊗ₜ[k] r)) ∈
                  (HKd V K).rightModule.grading (m + q + -E.deg j) := zsmul_mem hp _
            refine hext hp' (zero_mem _) fun κ ↦ ?_
            rw [hval_of_eq_zero (zero_mem _) rfl, hval_zsmul _ hp, hval_preD V _ hX, insK_apply,
              hval_cFun V E hh hr]
            change _ • (_ • (E.ev j r • _)) = _
            rw [E.ev_eq_zero hr hq, zero_smul, smul_zero, smul_zero]
        have key' : ∀ j, ((E.deg j).negOnePow : ℤ) • (preD V (T₁ := Kd K) (T₂ := TY R K)
            (insK (E.ξ_mem j)) (cFun V E (h ⊗ₜ[k] r)) ⊗ₜ[k] E.r j) = h ⊗ₜ[k] (E.ev j r • E.r j) := by
          intro j
          rw [← TensorProduct.smul_tmul, ← key j, TensorProduct.smul_tmul']
        rw [dFun_apply, Finset.sum_congr rfl fun j _ ↦ key' j, ← TensorProduct.tmul_sum, E.sum_r]

lemma cFun_dFun (H : (HY V R K).rightModule.M) : cFun V E (dFun V E H) = H := by
  induction H using DirectSum.Decomposition.inductionOn (HY V R K).rightModule.grading with
  | zero => simp
  | add H H' h1 h2 => rw [map_add, map_add, h1, h2]
  | @homogeneous n H =>
    obtain ⟨H, hH⟩ := H
    dsimp only
    have hP : ∀ i, preD V (T₁ := Kd K) (T₂ := TY R K) (insK (E.ξ_mem i)) H ∈
        (HKd V K).rightModule.grading (n + -E.deg i) := fun i ↦ preD_mem V _ hH
    have ht : ∀ i, cFun V E (((E.deg i).negOnePow : ℤ) •
        (preD V (T₁ := Kd K) (T₂ := TY R K) (insK (E.ξ_mem i)) H ⊗ₜ[k] E.r i)) ∈
          (HY V R K).rightModule.grading n := by
      intro i
      have := zsmul_mem (cFun_mem V E (hP i) (E.r_mem i)) ((E.deg i).negOnePow : ℤ)
      rw [← map_zsmul] at this
      rwa [show n + -E.deg i + E.deg i = n by ring] at this
    rw [dFun_apply, map_sum]
    refine hext (Submodule.sum_mem _ fun i _ ↦ ht i) hH fun z ↦ ?_
    rw [hval_sum _ _ ht]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' h1 h2 => simp only [map_add, Finset.sum_add_distrib, h1, h2]
    | tmul ξ κ =>
      have hv : ∀ i, hval (TY R K) V (ht i) (ξ ⊗ₜ[k] κ) =
          Part5.KDual.dualFun ξ (E.r i) • hval (TY R K) V hH (E.ξ i ⊗ₜ[k] κ) := by
        intro i
        have h0 := cFun_mem V E (hP i) (E.r_mem i)
        rw [hval_congr (ht i) (zsmul_mem h0 _) (map_zsmul _ _ _) (by ring), hval_zsmul _ h0,
          hval_cFun V E (hP i) (E.r_mem i), hval_preD V _ hH, insK_apply, smul_smul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, one_smul]
      simp only [hv]
      conv_rhs => rw [E.expand_tmul ξ κ, map_sum]
      simp only [map_smul]

lemma cFun_mem' (n : ℤ) (x : (HKd V K).rightModule.M ⊗[k] R.M)
    (hx : x ∈ absModGrading (HKd V K).rightModule R n) :
    cFun V E x ∈ (HY V R K).rightModule.grading n := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, q, h, r, hh, hr, rfl, rfl⟩ := hz
    exact cFun_mem V E hh hr
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma cFun_d (x : (HKd V K).rightModule.M ⊗[k] R.M) :
    cFun V E (absModDifferential (HKd V K).rightModule R x) =
      (HY V R K).rightModule.d (cFun V E x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul h r =>
    induction h using DirectSum.Decomposition.inductionOn (HKd V K).rightModule.grading with
    | zero => simp
    | add h h' h1 h2 =>
      simp only [TensorProduct.add_tmul, map_add, h1, h2]
    | @homogeneous m h =>
      induction r using DirectSum.Decomposition.inductionOn R.grading with
      | zero => simp
      | add r r' h1 h2 =>
        simp only [TensorProduct.tmul_add, map_add, h1, h2]
      | @homogeneous q r =>
        obtain ⟨h, hh⟩ := h
        obtain ⟨r, hr⟩ := r
        dsimp only
        have hdh := (HKd V K).rightModule.d_mem m h hh
        have hdr : R.d r ∈ R.grading (q + 1) := R.d_mem q r hr
        rw [absModDifferential_tmul (HKd V K).rightModule R m ⟨h, hh⟩ r, map_add, map_zsmul]
        have hx := cFun_mem V E hh hr
        have h1 : cFun V E ((HKd V K).rightModule.d h ⊗ₜ[k] r) ∈
            (HY V R K).rightModule.grading (m + q + 1) := by
          have := cFun_mem V E hdh hr
          rwa [show m + 1 + q = m + q + 1 by ring] at this
        have h2 : cFun V E (h ⊗ₜ[k] R.d r) ∈ (HY V R K).rightModule.grading (m + q + 1) := by
          have := cFun_mem V E hh hdr
          rwa [show m + (q + 1) = m + q + 1 by ring] at this
        refine hext_TY (add_mem h1 (zsmul_mem h2 _)) ((HY V R K).rightModule.d_mem _ _ hx)
          fun s t ξ κ hξ hκ ↦ ?_
        rw [hval_add h1 (zsmul_mem h2 _), hval_zsmul _ h2,
          hval_congr h1 (cFun_mem V E hdh hr) rfl (by ring), hval_cFun V E hdh hr,
          hval_congr h2 (cFun_mem V E hh hdr) rfl (by ring), hval_cFun V E hh hdr,
          hval_d hx]
        rw [show (TY R K).rightModule.d (ξ ⊗ₜ[k] κ) =
            absModDifferential (kDualOpp R) K (ξ ⊗ₜ[k] κ) from rfl,
          absModDifferential_tmul (kDualOpp R) K s ⟨ξ, hξ⟩ κ, map_add, map_zsmul]
        simp only [hval_cFun V E hh hr]
        rw [dualFun_d_apply hr, hval_d hh, map_zsmul, map_smul]
        dsimp only
        by_cases hs : s = -q
        · subst hs
          simp only [Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_succ, Units.val_mul,
            Units.val_neg, smul_assoc, smul_sub, smul_add]
          rcases Int.units_eq_one_or q.negOnePow with h | h <;>
            rcases Int.units_eq_one_or m.negOnePow with h' | h' <;>
            simp [h, h'] <;> abel
        · rw [dualFun_eq_zero hξ hr (by omega)]
          simp only [Int.negOnePow_add, Int.negOnePow_succ, Units.val_mul, Units.val_neg,
            smul_assoc, zero_smul, smul_zero, zero_add, add_zero, smul_sub, sub_zero]
          rcases Int.units_eq_one_or q.negOnePow with h | h <;>
            rcases Int.units_eq_one_or m.negOnePow with h' | h' <;>
            simp [h, h'] <;> abel

lemma cFun_bijective : Function.Bijective (cFun V E (K := K)) :=
  ⟨Function.LeftInverse.injective (dFun_cFun V E), Function.RightInverse.surjective (cFun_dFun V E)⟩

/-- `c` as a map of complexes. -/
def cHom : toK0 (absoluteTensorModule (HKd V K).rightModule R) ⟶
    toK0 ((tensorFunctor C B).obj (HY V R K)) where
  toFun := cFun V E
  map_smul x a := (cFun V E).map_smul a x
  map_grading n x hx := cFun_mem' V E n x hx
  map_d := LinearMap.ext fun x ↦ cFun_d V E x

end CIso

/-! ### `Ψ` is a quasi-isomorphism when `λ` is -/

section QI

lemma quasiIso_of_bijective' {A : DifferentialGradedAlgebra.{u, u} k}
    {M N : DifferentialGradedModule.{u, u, u} A} (f : M ⟶ N) (hf : Function.Bijective f.toFun) :
    QuasiIso ((forgetToCochainComplex A).map f) := by
  change QuasiIso ((forgetToCochainComplex A).map (Hom.isoOfBijective f hf).hom)
  infer_instance

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B C : DifferentialGradedAlgebra.{u, u} k} (V : Bimodule C B)
  {R K : DifferentialGradedModule.{u, u, u} B} (E : KBasis R)
  {X : DifferentialGradedModule.{u, u, u} (oppAlgebra C)}

/-- `X ⊠ R` and `X ⊗_k R` are the same complex. -/
def extAbs : toK0 (ExtTensor.extTensor X R) ⟶ toK0 (absoluteTensorModule (toK0 X) R) where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := rfl

/-- **`Ψ` is a quasi-isomorphism** when it factors as `c ∘ (λ ⊗ R)` with `λ` a
quasi-isomorphism. -/
theorem quasiIso_of_factor (lam : toK0 X ⟶ (HKd V K).rightModule)
    (hlam : QuasiIso ((forgetToCochainComplex _).map lam))
    (φ : ExtTensor.extTensor X R ⟶ (tensorFunctor C B).obj (HY V R K))
    (hφ : ∀ (p q : ℤ) (x : X.M) (r : R.M), x ∈ X.grading p → r ∈ R.grading q →
      φ.toFun (x ⊗ₜ[k] r) = cFun V E (lam.toFun x ⊗ₜ[k] r)) :
    QuasiIso ((forgetToCochainComplex _).map φ) := by
  rw [← quasiIso_toK0Map_iff]
  have e : toK0Map φ = extAbs ≫ toK0Map (absModLeftMap lam R) ≫ cHom V E := by
    refine Hom.ext (TensorProduct.ext' fun x r ↦ ?_)
    change φ.toFun (x ⊗ₜ[k] r) = cFun V E ((absModLeftMap lam R).toFun (x ⊗ₜ[k] r))
    rw [absModLeftMap_tmul]
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]; rfl
    | add x x' h1 h2 => simp only [map_add, TensorProduct.add_tmul, h1, h2]; rfl
    | @homogeneous p x =>
      induction r using DirectSum.Decomposition.inductionOn R.grading with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]; rfl
      | add r r' h1 h2 => simp only [TensorProduct.tmul_add, map_add, h1, h2]; rfl
      | @homogeneous q r => exact hφ p q x r x.2 r.2
  rw [e, Functor.map_comp, Functor.map_comp]
  have h1 := quasiIso_of_bijective' (extAbs (X := X) (R := R)) Function.bijective_id
  have h2 := (quasiIso_toK0Map_iff _).2 (quasiIso_absModLeftMap R lam hlam)
  have h3 := quasiIso_of_bijective' (cHom V E (K := K)) (cFun_bijective V E)
  infer_instance

end QI

end GorensteinSymmetry.Part4
