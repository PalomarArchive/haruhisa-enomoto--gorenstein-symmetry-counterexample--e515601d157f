module

public import GorensteinSymmetry.Part4.HomExact

/-! # Precomposition between Hom presentations

For right dg `B`-modules `N₁ → N₂` carrying left actions of possibly different algebras `A₁`,
`A₂`, precomposition with a graded map `e : N₁ → N₂` is a linear map
`Hom_B(N₂, P) → Hom_B(N₁, P)` of presentations. It preserves degrees, is functorial, commutes
with the differentials when `e` does, and commutes with postcomposition. The left actions play
no role. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A₁ A₂ A₃ B : DifferentialGradedAlgebra.{u, u} R}
  {N₁ N₂ N₃ P : DifferentialGradedModule.{u, u, u} B}
  {L₁ : BimoduleStructure A₁ B N₁} {L₂ : BimoduleStructure A₂ B N₂}
  {L₃ : BimoduleStructure A₃ B N₃}

section Pre

variable (e : DifferentialGradedModule.GradedHom N₁ N₂)
  (H₁ : HomModuleData A₁ B N₁ P L₁) (H₂ : HomModuleData A₂ B N₂ P L₂)

/-- The graded piece of precomposition with `e`. -/
def preG (n : ℤ) : H₂.module.grading n →ₗ[R] H₁.module.grading n :=
  (H₁.homogeneousEquiv n).symm.toLinearMap ∘ₗ
    homogeneousMapPrecompₗ (P := P) e.toHomogeneousMap n ∘ₗ (H₂.homogeneousEquiv n).toLinearMap

theorem preG_apply (n : ℤ) (x : H₂.module.grading n) (z : N₁.M) :
    (H₁.homogeneousEquiv n (preG e H₁ H₂ n x)).val z = (H₂.homogeneousEquiv n x).val (e.toFun z) := by
  simp only [preG, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, homogeneousMapPrecompₗ_val, GradedHom.toHomogeneousMap_val,
    LinearMap.comp_apply]

/-- Precomposition with `e`, as a linear map of presentations. -/
def pre : H₂.module.M →ₗ[R] H₁.module.M :=
  (DirectSum.toModule R ℤ H₁.module.M
      (fun n => (H₁.module.grading n).subtype ∘ₗ preG e H₁ H₂ n)).comp
    (DirectSum.decomposeLinearEquiv H₂.module.grading).toLinearMap

theorem pre_apply_grading (n : ℤ) (x : H₂.module.grading n) :
    pre e H₁ H₂ (x : H₂.module.M) = (preG e H₁ H₂ n x : H₁.module.M) := by
  have hdec : DirectSum.decomposeLinearEquiv H₂.module.grading (x : H₂.module.M) =
      DirectSum.lof R ℤ (fun i => H₂.module.grading i) n x := by simp
  simp only [pre, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdec,
    DirectSum.toModule_lof, Submodule.coe_subtype]

theorem pre_mem {n : ℤ} {x : H₂.module.M} (hx : x ∈ H₂.module.grading n) :
    pre e H₁ H₂ x ∈ H₁.module.grading n := by
  rw [show x = ((⟨x, hx⟩ : H₂.module.grading n) : H₂.module.M) from rfl, pre_apply_grading]
  exact (preG e H₁ H₂ n ⟨x, hx⟩).property

/-- **The value of a precomposite.** -/
theorem pre_val {n : ℤ} {x : H₂.module.M} (hx : x ∈ H₂.module.grading n)
    (hy : pre e H₁ H₂ x ∈ H₁.module.grading n) (z : N₁.M) :
    (H₁.homogeneousEquiv n ⟨pre e H₁ H₂ x, hy⟩).val z =
      (H₂.homogeneousEquiv n ⟨x, hx⟩).val (e.toFun z) := by
  rw [← preG_apply e H₁ H₂ n ⟨x, hx⟩ z, show (⟨pre e H₁ H₂ x, hy⟩ : H₁.module.grading n) =
    preG e H₁ H₂ n ⟨x, hx⟩ from Subtype.ext (pre_apply_grading e H₁ H₂ n ⟨x, hx⟩)]

end Pre

/-- An element of a presentation is determined by its homogeneous map. -/
theorem pres_eq_of_val {H : HomModuleData A₁ B N₁ P L₁} {n : ℤ} {x y : H.module.M}
    (hx : x ∈ H.module.grading n) (hy : y ∈ H.module.grading n)
    (h : ∀ z, (H.homogeneousEquiv n ⟨x, hx⟩).val z = (H.homogeneousEquiv n ⟨y, hy⟩).val z) :
    x = y :=
  congrArg Subtype.val ((H.homogeneousEquiv n).injective (Subtype.ext (LinearMap.ext h)))

/-- Two degree-preserving linear maps out of a presentation agree once their homogeneous maps
agree. -/
theorem pres_linearMap_ext {H : HomModuleData A₁ B N₁ P L₁} {H' : HomModuleData A₂ B N₂ P L₂}
    (φ ψ : H.module.M →ₗ[R] H'.module.M)
    (hφ : ∀ n (x : H.module.M), x ∈ H.module.grading n → φ x ∈ H'.module.grading n)
    (hψ : ∀ n (x : H.module.M), x ∈ H.module.grading n → ψ x ∈ H'.module.grading n)
    (h : ∀ n (x : H.module.M) (hx : x ∈ H.module.grading n) z,
      (H'.homogeneousEquiv n ⟨φ x, hφ n x hx⟩).val z =
        (H'.homogeneousEquiv n ⟨ψ x, hψ n x hx⟩).val z) :
    φ = ψ := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn H.module.grading with
  | zero => simp
  | @homogeneous n x => exact pres_eq_of_val _ _ (h n x x.property)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

section Functorial

variable (H₁ : HomModuleData A₁ B N₁ P L₁) (H₂ : HomModuleData A₂ B N₂ P L₂)
  (H₃ : HomModuleData A₃ B N₃ P L₃)

theorem pre_comp (e₁ : DifferentialGradedModule.GradedHom N₁ N₂)
    (e₂ : DifferentialGradedModule.GradedHom N₂ N₃) (e₃ : DifferentialGradedModule.GradedHom N₁ N₃)
    (h : ∀ z, e₃.toFun z = e₂.toFun (e₁.toFun z)) :
    pre e₃ H₁ H₃ = pre e₁ H₁ H₂ ∘ₗ pre e₂ H₂ H₃ := by
  refine pres_linearMap_ext _ _ (fun n x hx => pre_mem e₃ H₁ H₃ hx)
    (fun n x hx => pre_mem e₁ H₁ H₂ (pre_mem e₂ H₂ H₃ hx)) fun n x hx z => ?_
  change _ = (H₁.homogeneousEquiv n ⟨pre e₁ H₁ H₂ (pre e₂ H₂ H₃ x), _⟩).val z
  rw [pre_val e₃ H₁ H₃ hx, pre_val e₁ H₁ H₂ (pre_mem e₂ H₂ H₃ hx), pre_val e₂ H₂ H₃ hx, h]

theorem pre_id (e : DifferentialGradedModule.GradedHom N₁ N₁) (h : ∀ z, e.toFun z = z) :
    pre e H₁ H₁ = LinearMap.id := by
  refine pres_linearMap_ext _ _ (fun n x hx => pre_mem e H₁ H₁ hx) (fun n x hx => hx)
    fun n x hx z => ?_
  rw [pre_val e H₁ H₁ hx, h]
  rfl

theorem pre_add (e₁ e₂ e₃ : DifferentialGradedModule.GradedHom N₁ N₂)
    (h : ∀ z, e₃.toFun z = e₁.toFun z + e₂.toFun z) :
    pre e₃ H₁ H₂ = pre e₁ H₁ H₂ + pre e₂ H₁ H₂ := by
  refine pres_linearMap_ext _ _ (fun n x hx => pre_mem e₃ H₁ H₂ hx)
    (fun n x hx => Submodule.add_mem _ (pre_mem e₁ H₁ H₂ hx) (pre_mem e₂ H₁ H₂ hx))
    fun n x hx z => ?_
  rw [pre_val e₃ H₁ H₂ hx, h, map_add]
  change _ = (H₁.homogeneousEquiv n (⟨_, pre_mem e₁ H₁ H₂ hx⟩ + ⟨_, pre_mem e₂ H₁ H₂ hx⟩)).val z
  rw [map_add]
  change _ = (H₁.homogeneousEquiv n ⟨_, pre_mem e₁ H₁ H₂ hx⟩).val z +
    (H₁.homogeneousEquiv n ⟨_, pre_mem e₂ H₁ H₂ hx⟩).val z
  rw [pre_val e₁ H₁ H₂ hx, pre_val e₂ H₁ H₂ hx]

theorem pre_zero (e : DifferentialGradedModule.GradedHom N₁ N₂) (h : ∀ z, e.toFun z = 0) :
    pre e H₁ H₂ = 0 := by
  refine pres_linearMap_ext _ _ (fun n x hx => pre_mem e H₁ H₂ hx)
    (fun n x _ => Submodule.zero_mem _) fun n x hx z => ?_
  rw [pre_val e H₁ H₂ hx, h, map_zero]
  change 0 = (H₁.homogeneousEquiv n 0).val z
  rw [map_zero]
  rfl

/-- Precomposition with a dg map commutes with the differentials. -/
theorem pre_d (e : N₁ ⟶ N₂) (x : H₂.module.M) :
    pre e.toGradedHom H₁ H₂ (H₂.module.d x) = H₁.module.d (pre e.toGradedHom H₁ H₂ x) := by
  induction x using DirectSum.Decomposition.inductionOn H₂.module.grading with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous n x =>
    let y : H₁.module.grading n := ⟨_, pre_mem e.toGradedHom H₁ H₂ x.property⟩
    have hdx : H₂.module.d x ∈ H₂.module.grading (n + 1) :=
      (H₂.module.gradedDifferential n x).property
    have hdy : H₁.module.d y ∈ H₁.module.grading (n + 1) :=
      (H₁.module.gradedDifferential n y).property
    refine pres_eq_of_val (pre_mem e.toGradedHom H₁ H₂ hdx) hdy fun z => ?_
    rw [pre_val e.toGradedHom H₁ H₂ hdx]
    rw [show (⟨H₂.module.d x, hdx⟩ : H₂.module.grading (n + 1)) =
      H₂.module.gradedDifferential n x from rfl, H₂.map_d n x,
      show (⟨H₁.module.d y, hdy⟩ : H₁.module.grading (n + 1)) =
      H₁.module.gradedDifferential n y from rfl, H₁.map_d n y]
    simp only [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply]
    change _ = P.d ((H₁.homogeneousEquiv n ⟨_, pre_mem e.toGradedHom H₁ H₂ x.property⟩).val z) -
      _ • (H₁.homogeneousEquiv n ⟨_, pre_mem e.toGradedHom H₁ H₂ x.property⟩).val (N₁.d z)
    rw [pre_val e.toGradedHom H₁ H₂ x.property, pre_val e.toGradedHom H₁ H₂ x.property]
    congr 3
    exact (LinearMap.congr_fun e.map_d z).symm

/-- The value of a postcomposite. -/
theorem post_val {m p : ℤ} (f : HomogeneousMap B P P m) {x : H₁.module.M}
    (hx : x ∈ H₁.module.grading p)
    (hy : (homPostcompHomogeneousMap A₁ B N₁ L₁ H₁ H₁ m f).val x ∈ H₁.module.grading (m + p))
    (z : N₁.M) :
    (H₁.homogeneousEquiv (m + p) ⟨_, hy⟩).val z =
      f.val ((H₁.homogeneousEquiv p ⟨x, hx⟩).val z) := by
  have h := homPostcompHomogeneousMap_apply A₁ B N₁ L₁ H₁ H₁ m p f ⟨x, hx⟩
  rw [show (⟨(homPostcompHomogeneousMap A₁ B N₁ L₁ H₁ H₁ m f).val x, hy⟩ :
      H₁.module.grading (m + p)) = (H₁.homogeneousEquiv (m + p)).symm
        (homogeneousMapComp B (rfl : m + p = m + p) f (H₁.homogeneousEquiv p ⟨x, hx⟩)) from
      Subtype.ext h, LinearEquiv.apply_symm_apply]
  rfl

theorem post_mem {m p : ℤ} (f : HomogeneousMap B P P m) {x : H₁.module.M}
    (hx : x ∈ H₁.module.grading p) :
    (homPostcompHomogeneousMap A₁ B N₁ L₁ H₁ H₁ m f).val x ∈ H₁.module.grading (m + p) := by
  simpa [add_comm] using (homPostcompHomogeneousMap A₁ B N₁ L₁ H₁ H₁ m f).property.1 p x hx

/-- Precomposition commutes with postcomposition. -/
theorem pre_post (e : DifferentialGradedModule.GradedHom N₁ N₂) {m : ℤ}
    (f : HomogeneousMap B P P m) (x : H₂.module.M) :
    pre e H₁ H₂ ((homPostcompHomogeneousMap A₂ B N₂ L₂ H₂ H₂ m f).val x) =
      (homPostcompHomogeneousMap A₁ B N₁ L₁ H₁ H₁ m f).val (pre e H₁ H₂ x) := by
  induction x using DirectSum.Decomposition.inductionOn H₂.module.grading with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous p x =>
    have h₂ := post_mem H₂ f x.property
    have h₁ := post_mem H₁ f (pre_mem e H₁ H₂ x.property)
    refine pres_eq_of_val (pre_mem e H₁ H₂ h₂) h₁ fun z => ?_
    rw [pre_val e H₁ H₂ h₂, post_val H₂ f x.property, post_val H₁ f (pre_mem e H₁ H₂ x.property),
      pre_val e H₁ H₂ x.property]

end Functorial

end DifferentialGraded.Bimodule
