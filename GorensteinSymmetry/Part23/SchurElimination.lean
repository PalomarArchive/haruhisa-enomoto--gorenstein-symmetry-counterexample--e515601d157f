module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-! # Eliminating three invertible blocks from a two-term complex

For a map between two products of four modules, cancel an isolated equivalence, an
invertible diagonal block, and an equivalence in the resulting Schur complement.
The projections give explicit isomorphisms on the kernel and the cokernel.
-/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

universe u

section BlockEliminationAlgebra

variable {R : Type u} [Ring R]
variable {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type u}
variable [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
variable [AddCommGroup X₃] [Module R X₃] [AddCommGroup X₄] [Module R X₄]
variable [AddCommGroup Y₁] [Module R Y₁] [AddCommGroup Y₂] [Module R Y₂]
variable [AddCommGroup Y₃] [Module R Y₃] [AddCommGroup Y₄] [Module R Y₄]

/-- A 4-block linear map `X₁ × X₂ × X₃ × X₄ →ₗ[R] Y₁ × Y₂ × Y₃ × Y₄` of the exact form appearing
in Part 3 after separating `W`, `W₀_comp`, `common`, and `extraExtra`:
`(x₁, x₂, x₃, x₄) ↦ (g₁ x₃, g₂ x₃, f₁ x₁ + f₂ x₂ + P x₃, Q x₄)`. -/
def fourBlockMap
    (f₁ : X₁ →ₗ[R] Y₃) (f₂ : X₂ →ₗ[R] Y₃)
    (g₁ : X₃ →ₗ[R] Y₁) (g₂ : X₃ →ₗ[R] Y₂)
    (P : X₃ →ₗ[R] Y₃) (Q : X₄ →ₗ[R] Y₄) :
    (X₁ × X₂ × X₃ × X₄) →ₗ[R] (Y₁ × Y₂ × Y₃ × Y₄) where
  toFun x := (g₁ x.2.2.1, g₂ x.2.2.1, f₁ x.1 + f₂ x.2.1 + P x.2.2.1, Q x.2.2.2)
  map_add' x y := by
    ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r x := by
    ext <;> simp [smul_add]

/-- Domain projection `(x₁, x₂, x₃, x₄) ↦ x₁` for 4-block Schur elimination. -/
def fourBlockProjX : (X₁ × X₂ × X₃ × X₄) →ₗ[R] X₁ where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Codomain projection `(y₁, y₂, y₃, y₄) ↦ y₁ - g₁ (P⁻¹ y₃)` for 4-block Schur elimination. -/
def fourBlockProjY (g₁ : X₃ →ₗ[R] Y₁) (P : X₃ ≃ₗ[R] Y₃) :
    (Y₁ × Y₂ × Y₃ × Y₄) →ₗ[R] Y₁ where
  toFun y := y.1 - g₁ (P.symm y.2.2.1)
  map_add' y z := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' r y := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_sub]

/-- Commutativity of the 4-block Schur elimination square. -/
lemma fourBlock_comm
    (f₁ : X₁ →ₗ[R] Y₃) (f₂ : X₂ →ₗ[R] Y₃)
    (g₁ : X₃ →ₗ[R] Y₁) (g₂ : X₃ →ₗ[R] Y₂)
    (P : X₃ ≃ₗ[R] Y₃) (Q : X₄ ≃ₗ[R] Y₄)
    (d : X₁ →ₗ[R] Y₁)
    (h11 : ∀ x₁, -g₁ (P.symm (f₁ x₁)) = d x₁)
    (h12 : ∀ x₂, g₁ (P.symm (f₂ x₂)) = 0) :
    (fourBlockProjY g₁ P).comp (fourBlockMap f₁ f₂ g₁ g₂ P.toLinearMap Q.toLinearMap) =
      d.comp (fourBlockProjX (R := R) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄)) := by
  apply LinearMap.ext
  rintro ⟨x₁, x₂, x₃, x₄⟩
  simp only [LinearMap.comp_apply, fourBlockMap, fourBlockProjX, fourBlockProjY,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap, map_add,
    LinearEquiv.symm_apply_apply]
  rw [h12 x₂, add_zero]
  have h := h11 x₁
  rw [← h]
  abel

/-- Explicit `R`-linear isomorphism on kernels induced by `fourBlockProjX`. -/
def fourBlock_kerEquiv
    (f₁ : X₁ →ₗ[R] Y₃) (f₂ : X₂ →ₗ[R] Y₃)
    (g₁ : X₃ →ₗ[R] Y₁) (g₂ : X₃ →ₗ[R] Y₂)
    (P : X₃ ≃ₗ[R] Y₃) (Q : X₄ ≃ₗ[R] Y₄)
    (d : X₁ →ₗ[R] Y₁) (Φ : X₂ ≃ₗ[R] Y₂)
    (h11 : ∀ x₁, -g₁ (P.symm (f₁ x₁)) = d x₁)
    (h12 : ∀ x₂, g₁ (P.symm (f₂ x₂)) = 0)
    (h21 : ∀ x₁, g₂ (P.symm (f₁ x₁)) = 0)
    (h22 : ∀ x₂, -g₂ (P.symm (f₂ x₂)) = Φ x₂) :
    LinearMap.ker (fourBlockMap f₁ f₂ g₁ g₂ P.toLinearMap Q.toLinearMap) ≃ₗ[R] LinearMap.ker d where
  toFun x :=
    ⟨fourBlockProjX (R := R) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄) x.1, by
      have hx := x.2
      rw [LinearMap.mem_ker] at hx ⊢
      have hc := LinearMap.congr_fun (fourBlock_comm f₁ f₂ g₁ g₂ P Q d h11 h12) x.1
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hx, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x₁ :=
    ⟨(x₁.1, 0, -P.symm (f₁ x₁.1), 0), by
      rw [LinearMap.mem_ker]
      have hx₁ : d x₁.1 = 0 := LinearMap.mem_ker.mp x₁.2
      ext
      · change g₁ (-P.symm (f₁ x₁.1)) = 0
        rw [map_neg, h11 x₁.1, hx₁]
      · change g₂ (-P.symm (f₁ x₁.1)) = 0
        rw [map_neg, h21 x₁.1, neg_zero]
      · change f₁ x₁.1 + f₂ 0 + P (-P.symm (f₁ x₁.1)) = 0
        simp [map_neg]
      · change Q 0 = 0
        simp⟩
  left_inv x := by
    rcases x with ⟨⟨x₁, x₂, x₃, x₄⟩, hx⟩
    rw [LinearMap.mem_ker] at hx
    have h2 : g₂ x₃ = 0 := congrArg (fun p ↦ p.2.1) hx
    have h3 : f₁ x₁ + f₂ x₂ + P x₃ = 0 := congrArg (fun p ↦ p.2.2.1) hx
    have h4 : Q x₄ = 0 := congrArg (fun p ↦ p.2.2.2) hx
    have hx4 : x₄ = 0 := Q.injective (by simpa using h4)
    have hPx3 : P x₃ = -(f₁ x₁ + f₂ x₂) := eq_neg_of_add_eq_zero_right h3
    have hx3 : x₃ = -P.symm (f₁ x₁) - P.symm (f₂ x₂) := by
      have := congrArg P.symm hPx3
      simpa [map_neg, map_add, sub_eq_add_neg, add_comm] using this
    have hx2 : x₂ = 0 := by
      apply Φ.injective
      rw [map_zero, ← h22 x₂]
      have hg2 : g₂ x₃ = -g₂ (P.symm (f₁ x₁)) - g₂ (P.symm (f₂ x₂)) := by
        rw [hx3, map_sub, map_neg]
      rw [h2, h21 x₁] at hg2
      simpa using hg2.symm
    have hx3' : x₃ = -P.symm (f₁ x₁) := by
      rw [hx3, hx2, map_zero, map_zero, sub_zero]
    ext
    · rfl
    · exact hx2.symm
    · exact hx3'.symm
    · exact hx4.symm
  right_inv _ := rfl

/-- Explicit `R`-linear isomorphism on cokernels induced by `fourBlockProjY`. -/
def fourBlock_cokerEquiv
    (f₁ : X₁ →ₗ[R] Y₃) (f₂ : X₂ →ₗ[R] Y₃)
    (g₁ : X₃ →ₗ[R] Y₁) (g₂ : X₃ →ₗ[R] Y₂)
    (P : X₃ ≃ₗ[R] Y₃) (Q : X₄ ≃ₗ[R] Y₄)
    (d : X₁ →ₗ[R] Y₁) (Φ : X₂ ≃ₗ[R] Y₂)
    (h11 : ∀ x₁, -g₁ (P.symm (f₁ x₁)) = d x₁)
    (h12 : ∀ x₂, g₁ (P.symm (f₂ x₂)) = 0)
    (h21 : ∀ x₁, g₂ (P.symm (f₁ x₁)) = 0)
    (h22 : ∀ x₂, -g₂ (P.symm (f₂ x₂)) = Φ x₂) :
    ((Y₁ × Y₂ × Y₃ × Y₄) ⧸
      LinearMap.range (fourBlockMap f₁ f₂ g₁ g₂ P.toLinearMap Q.toLinearMap)) ≃ₗ[R]
      (Y₁ ⧸ LinearMap.range d) := by
  let M := fourBlockMap f₁ f₂ g₁ g₂ P.toLinearMap Q.toLinearMap
  have hle_fwd : LinearMap.range M ≤ (LinearMap.range d).comap (fourBlockProjY g₁ P) := by
    rintro _ ⟨x, rfl⟩
    change fourBlockProjY g₁ P (M x) ∈ LinearMap.range d
    have hc := LinearMap.congr_fun (fourBlock_comm f₁ f₂ g₁ g₂ P Q d h11 h12) x
    simp only [LinearMap.comp_apply] at hc
    exact ⟨fourBlockProjX x, hc.symm⟩
  let fwd := Submodule.mapQ (LinearMap.range M) (LinearMap.range d) (fourBlockProjY g₁ P) hle_fwd
  let ι : Y₁ →ₗ[R] (Y₁ × Y₂ × Y₃ × Y₄) :=
    { toFun := fun y₁ ↦ (y₁, 0, 0, 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hle_bwd : LinearMap.range d ≤ (LinearMap.range M).comap ι := by
    rintro _ ⟨x₁, rfl⟩
    refine ⟨(x₁, 0, -P.symm (f₁ x₁), 0), ?_⟩
    ext
    · change g₁ (-P.symm (f₁ x₁)) = d x₁
      rw [map_neg, h11 x₁]
    · change g₂ (-P.symm (f₁ x₁)) = 0
      rw [map_neg, h21 x₁, neg_zero]
    · change f₁ x₁ + f₂ 0 + P (-P.symm (f₁ x₁)) = 0
      simp [map_neg]
    · change Q 0 = 0
      simp
  let bwd := Submodule.mapQ (LinearMap.range d) (LinearMap.range M) ι hle_bwd
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H y₁ =>
      change Submodule.mkQ (LinearMap.range d) (fourBlockProjY g₁ P (y₁, 0, 0, 0)) =
        Submodule.mkQ (LinearMap.range d) y₁
      simp [fourBlockProjY]
  · apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      rcases y with ⟨y₁, y₂, y₃, y₄⟩
      change Submodule.Quotient.mk (y₁ - g₁ (P.symm y₃), 0, 0, 0) =
        Submodule.Quotient.mk (y₁, y₂, y₃, y₄)
      rw [Submodule.Quotient.eq]
      let x₂ : X₂ := Φ.symm (y₂ - g₂ (P.symm y₃))
      let x₃ : X₃ := P.symm (y₃ - f₂ x₂)
      let x₄ : X₄ := Q.symm y₄
      have hmem : (g₁ (P.symm y₃), y₂, y₃, y₄) ∈ LinearMap.range M := by
        refine ⟨(0, x₂, x₃, x₄), ?_⟩
        ext
        · change g₁ (P.symm (y₃ - f₂ x₂)) = g₁ (P.symm y₃)
          rw [map_sub, map_sub, h12 x₂, sub_zero]
        · change g₂ (P.symm (y₃ - f₂ x₂)) = y₂
          rw [map_sub, map_sub]
          have h := h22 x₂
          have h' : -g₂ (P.symm (f₂ x₂)) = y₂ - g₂ (P.symm y₃) := by
            rw [h]; exact Φ.apply_symm_apply _
          calc
            g₂ (P.symm y₃) - g₂ (P.symm (f₂ x₂))
                = g₂ (P.symm y₃) + (-g₂ (P.symm (f₂ x₂))) := sub_eq_add_neg _ _
            _ = g₂ (P.symm y₃) + (y₂ - g₂ (P.symm y₃)) := by rw [h']
            _ = y₂ := by abel
        · change f₁ 0 + f₂ x₂ + P (P.symm (y₃ - f₂ x₂)) = y₃
          simp
        · change Q (Q.symm y₄) = y₄
          exact Q.apply_symm_apply y₄
      have hdiff : ((y₁ - g₁ (P.symm y₃), 0, 0, 0) : Y₁ × Y₂ × Y₃ × Y₄) - (y₁, y₂, y₃, y₄) =
          -(g₁ (P.symm y₃), y₂, y₃, y₄) := by
        ext <;> simp
      rw [hdiff]
      exact (LinearMap.range M).neg_mem hmem

/-- A quasi-isomorphism between two 2-term complexes (single `R`-linear maps) `d₁ : A →ₗ B` and
`d₂ : C →ₗ D`: a commuting square `(π_X, π_Y)` inducing `R`-linear isomorphisms on both kernels
and cokernels. -/
structure TwoTermQuasiIso {A B C D : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (d₁ : A →ₗ[R] B) (d₂ : C →ₗ[R] D) where
  projX : A →ₗ[R] C
  projY : B →ₗ[R] D
  comm : projY.comp d₁ = d₂.comp projX
  kerEquiv : LinearMap.ker d₁ ≃ₗ[R] LinearMap.ker d₂
  kerEquiv_apply : ∀ x : LinearMap.ker d₁, (kerEquiv x).1 = projX x.1
  cokerEquiv : (B ⧸ LinearMap.range d₁) ≃ₗ[R] (D ⧸ LinearMap.range d₂)
  cokerEquiv_apply : ∀ b : B, cokerEquiv (Submodule.Quotient.mk b) =
    Submodule.Quotient.mk (projY b)

/-- Transporting a 4-block Schur elimination quasi-isomorphism along domain and codomain
`LinearEquiv`s. -/
def fourBlock_transport_quasiIso
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (dTop : A →ₗ[R] B) (dBot : X₁ →ₗ[R] Y₁)
    (eX : A ≃ₗ[R] (X₁ × X₂ × X₃ × X₄)) (eY : B ≃ₗ[R] (Y₁ × Y₂ × Y₃ × Y₄))
    (f₁ : X₁ →ₗ[R] Y₃) (f₂ : X₂ →ₗ[R] Y₃)
    (g₁ : X₃ →ₗ[R] Y₁) (g₂ : X₃ →ₗ[R] Y₂)
    (P : X₃ ≃ₗ[R] Y₃) (Q : X₄ ≃ₗ[R] Y₄) (Φ : X₂ ≃ₗ[R] Y₂)
    (hconj : ∀ a, eY (dTop a) = fourBlockMap f₁ f₂ g₁ g₂ P.toLinearMap Q.toLinearMap (eX a))
    (h11 : ∀ x₁, -g₁ (P.symm (f₁ x₁)) = dBot x₁)
    (h12 : ∀ x₂, g₁ (P.symm (f₂ x₂)) = 0)
    (h21 : ∀ x₁, g₂ (P.symm (f₁ x₁)) = 0)
    (h22 : ∀ x₂, -g₂ (P.symm (f₂ x₂)) = Φ x₂) :
    TwoTermQuasiIso dTop dBot := by
  let M := fourBlockMap f₁ f₂ g₁ g₂ P.toLinearMap Q.toLinearMap
  have hcomm : ((fourBlockProjY g₁ P).comp eY.toLinearMap).comp dTop =
      dBot.comp ((fourBlockProjX (R := R)).comp eX.toLinearMap) := by
    apply LinearMap.ext; intro a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hconj a]
    have hc := LinearMap.congr_fun (fourBlock_comm f₁ f₂ g₁ g₂ P Q dBot h11 h12) (eX a)
    simpa [LinearMap.comp_apply] using hc
  let kerTransport : LinearMap.ker dTop ≃ₗ[R] LinearMap.ker M :=
    { toFun := fun x ↦ ⟨eX x.1, by
        have ha := LinearMap.mem_ker.mp x.2
        rw [LinearMap.mem_ker, ← hconj x.1, ha, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add eX x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul eX r x.1)
      invFun := fun x ↦ ⟨eX.symm x.1, by
        have hx := LinearMap.mem_ker.mp x.2
        rw [LinearMap.mem_ker]
        apply eY.injective
        rw [map_zero, hconj, eX.apply_symm_apply, hx]⟩
      left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eX.apply_symm_apply x.1) }
  let cokerTransport : (B ⧸ LinearMap.range dTop) ≃ₗ[R]
      ((Y₁ × Y₂ × Y₃ × Y₄) ⧸ LinearMap.range M) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ (LinearMap.range dTop) (LinearMap.range M) eY.toLinearMap (by
        rintro _ ⟨a, rfl⟩
        exact ⟨eX a, (hconj a).symm⟩))
      (Submodule.mapQ (LinearMap.range M) (LinearMap.range dTop) eY.symm.toLinearMap (by
        rintro _ ⟨x, rfl⟩
        refine ⟨eX.symm x, ?_⟩
        apply eY.injective
        simp [hconj, M]))
      (by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H y => simp)
      (by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H b => simp)
  exact
    { projX := (fourBlockProjX (R := R)).comp eX.toLinearMap
      projY := (fourBlockProjY g₁ P).comp eY.toLinearMap
      comm := hcomm
      kerEquiv := kerTransport.trans (fourBlock_kerEquiv f₁ f₂ g₁ g₂ P Q dBot Φ h11 h12 h21 h22)
      kerEquiv_apply := fun _ ↦ by
        simp [kerTransport, fourBlock_kerEquiv, fourBlockProjX]
      cokerEquiv := cokerTransport.trans
        (fourBlock_cokerEquiv f₁ f₂ g₁ g₂ P Q dBot Φ h11 h12 h21 h22)
      cokerEquiv_apply := fun _ ↦ rfl }

end BlockEliminationAlgebra

end GorensteinSymmetry.Part23
