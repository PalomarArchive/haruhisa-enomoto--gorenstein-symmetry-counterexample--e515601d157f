module

public import GorensteinSymmetry.Part4.CellModules
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor

/-! # Directed structures on opposite and tensor dg algebras

A directed structure on `C` induces one on the graded opposite `Cᵒᵖ`, with the order reversed,
and directed structures on `A` and `C` induce one on the graded tensor product `A ⊗ C`, with the
sum of the ranks. Hence `Bᵒᵖ` and `Bᵉ = Bᵒᵖ ⊗ B` are finite directed when `B` is, so their compact
objects are finite cell modules. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

namespace DirectedStructure

/-! ### The opposite -/

section Opposite

variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- The identification of the opposite with the original algebra. -/
abbrev opEquiv (C : DifferentialGradedAlgebra.{u, u} k) : (oppAlgebra C).A ≃ₗ[k] C.A :=
  (DifferentialGradedAlgebra.opposite k C).equiv

lemma opEquiv_mul_of_mem_zero_left {a : (oppAlgebra C).A} (ha : a ∈ (oppAlgebra C).grading 0)
    (b : (oppAlgebra C).A) : opEquiv C (a * b) = opEquiv C b * opEquiv C a := by
  induction b using DirectSum.Decomposition.inductionOn (oppAlgebra C).grading with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, add_mul]
  | @homogeneous i b =>
    rw [(DifferentialGradedAlgebra.opposite k C).map_mul_of_mem 0 i a b ha b.2]
    simp

lemma opEquiv_mul_of_mem_zero_right {a : (oppAlgebra C).A} (ha : a ∈ (oppAlgebra C).grading 0)
    (b : (oppAlgebra C).A) : opEquiv C (b * a) = opEquiv C a * opEquiv C b := by
  induction b using DirectSum.Decomposition.inductionOn (oppAlgebra C).grading with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, mul_add]
  | @homogeneous i b =>
    rw [(DifferentialGradedAlgebra.opposite k C).map_mul_of_mem i 0 b a b.2 ha]
    simp

variable (D : DirectedStructure C)

/-- The largest rank. -/
def maxRank : ℕ := Finset.univ.sup D.rank

lemma rank_le_maxRank (v : D.ι) : D.rank v ≤ D.maxRank := Finset.le_sup (Finset.mem_univ v)

lemma opEquiv_symm_mem {v : D.ι} : (opEquiv C).symm (D.e v) ∈ (oppAlgebra C).grading 0 := by
  rw [(DifferentialGradedAlgebra.opposite k C).mem_grading_iff]
  simpa using D.e_mem v

/-- The directed structure on the opposite, with the order reversed. -/
def op : DirectedStructure (oppAlgebra C) where
  ι := D.ι
  rank v := D.maxRank - D.rank v
  e v := (opEquiv C).symm (D.e v)
  e_mem v := D.opEquiv_symm_mem
  d_e v := by
    apply (opEquiv C).injective
    rw [(DifferentialGradedAlgebra.opposite k C).map_d]
    simp [D.d_e v]
  e_mul_self v := by
    apply (opEquiv C).injective
    rw [opEquiv_mul_of_mem_zero_left D.opEquiv_symm_mem]
    simp [D.e_mul_self v]
  e_mul_ne v w h := by
    apply (opEquiv C).injective
    rw [opEquiv_mul_of_mem_zero_left D.opEquiv_symm_mem]
    simp [D.e_mul_ne w v (Ne.symm h)]
  sum_e := by
    apply (opEquiv C).injective
    rw [map_sum, (DifferentialGradedAlgebra.opposite k C).map_one]
    simpa using D.sum_e
  e_ne_zero v := by
    intro h
    apply D.e_ne_zero v
    simpa using congrArg (opEquiv C) h
  corner v w x hx := by
    have hx' : D.e w * opEquiv C x * D.e v ≠ 0 := by
      intro h
      apply hx
      apply (opEquiv C).injective
      rw [opEquiv_mul_of_mem_zero_right D.opEquiv_symm_mem,
        opEquiv_mul_of_mem_zero_left D.opEquiv_symm_mem]
      simpa [mul_assoc] using h
    rcases D.corner w v _ hx' with h | h
    · exact Or.inl h.symm
    · right
      have := D.rank_le_maxRank v
      have := D.rank_le_maxRank w
      omega
  diag v x := by
    obtain ⟨c, hc⟩ := D.diag v (opEquiv C x)
    refine ⟨c, (opEquiv C).injective ?_⟩
    rw [opEquiv_mul_of_mem_zero_right D.opEquiv_symm_mem,
      opEquiv_mul_of_mem_zero_left D.opEquiv_symm_mem]
    simpa [mul_assoc] using hc
  findim := by
    have := D.findim
    exact LinearEquiv.finiteDimensional (opEquiv C).symm

end Opposite

/-! ### The tensor product -/

section Tensor

variable {A C : DifferentialGradedAlgebra.{u, u} k}

local notation "of" => GradedTensorProduct.of k A.grading C.grading

lemma tmul_mul_of_left {a₀ : A.A} (_ha : a₀ ∈ A.grading 0) {c₀ : C.A} (hc : c₀ ∈ C.grading 0)
    (t : A.A ⊗[k] C.A) :
    ((a₀ ᵍ⊗ₜ[k] c₀ : A.grading ᵍ⊗[k] C.grading) * of t : (DifferentialGradedAlgebra.tensorProduct A C).A) =
      of (TensorProduct.map (LinearMap.mulLeft k a₀) (LinearMap.mulLeft k c₀) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, mul_add, hx, hy, map_add]
  | tmul a c =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, mul_add, hx, hy, map_add, map_add]
    | @homogeneous i a =>
      have := GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A.grading C.grading a₀
        (⟨c₀, hc⟩ : C.grading 0) a c
      exact this

lemma mul_tmul_of_right {a₀ : A.A} (ha : a₀ ∈ A.grading 0) {c₀ : C.A} (_hc : c₀ ∈ C.grading 0)
    (t : A.A ⊗[k] C.A) :
    (of t * (a₀ ᵍ⊗ₜ[k] c₀ : A.grading ᵍ⊗[k] C.grading) : (DifferentialGradedAlgebra.tensorProduct A C).A) =
      of (TensorProduct.map (LinearMap.mulRight k a₀) (LinearMap.mulRight k c₀) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy, map_add]
  | tmul a c =>
    induction c using DirectSum.Decomposition.inductionOn C.grading with
    | zero => simp
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, add_mul, hx, hy, map_add, map_add]
    | @homogeneous i c =>
      have := GradedTensorProduct.tmul_coe_mul_zero_coe_tmul A.grading C.grading a
        c (⟨a₀, ha⟩ : A.grading 0) c₀
      exact this

/-- Left and right multiplication by fixed elements. -/
def cornerMap (C : DifferentialGradedAlgebra.{u, u} k) (x y : C.A) : C.A →ₗ[k] C.A :=
  (LinearMap.mulRight k y).comp (LinearMap.mulLeft k x)

lemma cornerMap_apply (x y z : C.A) : cornerMap C x y z = x * z * y := rfl

lemma tmul_mul_mul_tmul {a₀ a₁ : A.A} (ha₀ : a₀ ∈ A.grading 0) (ha₁ : a₁ ∈ A.grading 0)
    {c₀ c₁ : C.A} (hc₀ : c₀ ∈ C.grading 0) (hc₁ : c₁ ∈ C.grading 0) (t : A.A ⊗[k] C.A) :
    ((a₀ ᵍ⊗ₜ[k] c₀ : A.grading ᵍ⊗[k] C.grading) * of t * (a₁ ᵍ⊗ₜ[k] c₁ : A.grading ᵍ⊗[k] C.grading) :
      (DifferentialGradedAlgebra.tensorProduct A C).A) =
      of (TensorProduct.map (cornerMap A a₀ a₁) (cornerMap C c₀ c₁) t) := by
  rw [tmul_mul_of_left ha₀ hc₀, mul_tmul_of_right ha₁ hc₁, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp]
  rfl

lemma map_toSpanSingleton (x : A.A) (y : C.A) (t : k ⊗[k] k) :
    TensorProduct.map (LinearMap.toSpanSingleton k A.A x) (LinearMap.toSpanSingleton k C.A y) t =
      TensorProduct.lid k k t • (x ⊗ₜ[k] y) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
      TensorProduct.lid_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul, smul_smul,
      smul_eq_mul, ← TensorProduct.smul_tmul]

variable (D₁ : DirectedStructure A) (D₂ : DirectedStructure C)

lemma cornerMap_diag (v : D₁.ι) :
    cornerMap A (D₁.e v) (D₁.e v) =
      (LinearMap.toSpanSingleton k A.A (D₁.e v)).comp (D₁.chiLin v) := by
  ext x
  simp [cornerMap_apply, e_mul_mul_e]

lemma e_tmul_mem (v : D₁.ι) (w : D₂.ι) :
    (D₁.e v ᵍ⊗ₜ[k] D₂.e w : A.grading ᵍ⊗[k] C.grading) ∈
      (DifferentialGradedAlgebra.tensorProduct A C).grading 0 := by
  simpa using DifferentialGradedAlgebra.tmul_mem_grading A C 0 0 _ _ (D₁.e_mem v) (D₂.e_mem w)

/-- The directed structure on the tensor product, with the sum of the ranks. -/
def tensor : DirectedStructure (DifferentialGradedAlgebra.tensorProduct A C) where
  ι := D₁.ι × D₂.ι
  rank p := D₁.rank p.1 + D₂.rank p.2
  e p := (D₁.e p.1 ᵍ⊗ₜ[k] D₂.e p.2 : A.grading ᵍ⊗[k] C.grading)
  e_mem p := e_tmul_mem D₁ D₂ p.1 p.2
  d_e p := by
    have := DifferentialGradedAlgebra.tensorProductDifferential_tmul A C 0 ⟨D₁.e p.1, D₁.e_mem _⟩
      (D₂.e p.2)
    simp only [D₁.d_e, D₂.d_e] at this
    rw [this]
    simp [GradedTensorProduct.tmul]
  e_mul_self p := by
    have := GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A.grading C.grading (D₁.e p.1)
      (⟨D₂.e p.2, D₂.e_mem _⟩ : C.grading 0) (⟨D₁.e p.1, D₁.e_mem _⟩ : A.grading 0) (D₂.e p.2)
    simp only [D₁.e_mul_self, D₂.e_mul_self] at this
    exact this
  e_mul_ne p q h := by
    have := GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A.grading C.grading (D₁.e p.1)
      (⟨D₂.e p.2, D₂.e_mem _⟩ : C.grading 0) (⟨D₁.e q.1, D₁.e_mem _⟩ : A.grading 0) (D₂.e q.2)
    refine this.trans ?_
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ h (Prod.ext h1 h2)
      simp [D₂.e_mul_ne _ _ h2, GradedTensorProduct.tmul]
    · simp [D₁.e_mul_ne _ _ h1, GradedTensorProduct.tmul]
  sum_e := by
    rw [Fintype.sum_prod_type]
    change ∑ v, ∑ w, of (D₁.e v ⊗ₜ[k] D₂.e w) = 1
    simp_rw [← map_sum, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, D₁.sum_e, D₂.sum_e]
    rfl
  e_ne_zero p := by
    intro h
    have h' : TensorProduct.lid k k (TensorProduct.map (D₁.chiLin p.1) (D₂.chiLin p.2)
        ((of).symm (D₁.e p.1 ᵍ⊗ₜ[k] D₂.e p.2))) = 0 := by
      rw [h]; simp
    change TensorProduct.lid k k (TensorProduct.map (D₁.chiLin p.1) (D₂.chiLin p.2)
        (D₁.e p.1 ⊗ₜ[k] D₂.e p.2)) = 0 at h'
    simp [chiLin_e] at h'
  corner p q x hx := by
    obtain ⟨t, rfl⟩ := (of).surjective x
    rw [tmul_mul_mul_tmul (D₁.e_mem _) (D₁.e_mem _) (D₂.e_mem _) (D₂.e_mem _)] at hx
    have h1 : cornerMap A (D₁.e p.1) (D₁.e q.1) ≠ 0 := by
      intro h; apply hx; rw [h, TensorProduct.map_zero_left]; simp
    have h2 : cornerMap C (D₂.e p.2) (D₂.e q.2) ≠ 0 := by
      intro h; apply hx; rw [h, TensorProduct.map_zero_right]; simp
    obtain ⟨a, ha⟩ : ∃ a, cornerMap A (D₁.e p.1) (D₁.e q.1) a ≠ 0 := by
      by_contra hc; push Not at hc; exact h1 (LinearMap.ext hc)
    obtain ⟨c, hc⟩ : ∃ c, cornerMap C (D₂.e p.2) (D₂.e q.2) c ≠ 0 := by
      by_contra hc'; push Not at hc'; exact h2 (LinearMap.ext hc')
    rcases D₁.corner _ _ a ha with h3 | h3 <;> rcases D₂.corner _ _ c hc with h4 | h4
    · exact Or.inl (Prod.ext h3 h4)
    · right; rw [h3]; omega
    · right; rw [h4]; omega
    · right; omega
  diag p x := by
    obtain ⟨t, rfl⟩ := (of).surjective x
    refine ⟨TensorProduct.lid k k (TensorProduct.map (D₁.chiLin p.1) (D₂.chiLin p.2) t), ?_⟩
    rw [tmul_mul_mul_tmul (D₁.e_mem _) (D₁.e_mem _) (D₂.e_mem _) (D₂.e_mem _), cornerMap_diag,
      cornerMap_diag, TensorProduct.map_comp, LinearMap.comp_apply, map_toSpanSingleton]
    rfl
  findim := by
    have := D₁.findim
    have := D₂.findim
    change FiniteDimensional k (A.A ⊗[k] C.A)
    infer_instance

end Tensor

end DirectedStructure

/-! ### Connectivity -/

open Part23 in
lemma isConnective_opp {C : DifferentialGradedAlgebra.{u, u} k} (hC : IsConnective C) :
    IsConnective (oppAlgebra C) := fun n hn ↦ by
  rw [eq_bot_iff]
  intro x hx
  rw [(DifferentialGradedAlgebra.opposite k C).mem_grading_iff] at hx
  have := hC.eq_zero_of_pos hn hx
  rw [Submodule.mem_bot]
  exact (DirectedStructure.opEquiv C).injective (by simpa using this)

open Part23 in
lemma isConnective_tensor {A C : DifferentialGradedAlgebra.{u, u} k} (hA : IsConnective A)
    (hC : IsConnective C) : IsConnective (DifferentialGradedAlgebra.tensorProduct A C) :=
  fun n hn ↦ by
  change DifferentialGradedAlgebra.tensorProductGrading A C n = ⊥
  rw [DifferentialGradedAlgebra.tensorProductGrading, Submodule.span_eq_bot]
  rintro x ⟨p, q, a, c, ha, hc, hpq, rfl⟩
  rcases lt_or_ge 0 p with hp | hp
  · rw [hA.eq_zero_of_pos hp ha]; simp [GradedTensorProduct.tmul]
  · rw [hC.eq_zero_of_pos (by omega) hc]; simp [GradedTensorProduct.tmul]

namespace DirectedStructure

/-- The directed structure on the enveloping algebra `Bᵒᵖ ⊗ B`. -/
abbrev envelope {B : DifferentialGradedAlgebra.{u, u} k} (D : DirectedStructure B) :
    DirectedStructure (tensorAlgebra B B) :=
  D.op.tensor D

end DirectedStructure

end GorensteinSymmetry.Part4
