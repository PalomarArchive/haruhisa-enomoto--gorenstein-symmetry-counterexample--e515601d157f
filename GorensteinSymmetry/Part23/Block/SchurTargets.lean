module

public import GorensteinSymmetry.Part23.Block.ChainMatrix

/-! # Prescribing entries of the inverse on the source and target blocks
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Canonical index equivalence `((S₁.sum S₂).gamma I.m).Idx ≃ (S₁.gamma I.m).Idx ⊕ (S₂.gamma I.m).Idx`. -/
def gammaSumIdxEquiv (S₁ S₂ : ProjSpec) :
    ((S₁.sum S₂).gamma I.m).Idx ≃ (S₁.gamma I.m).Idx ⊕ (S₂.gamma I.m).Idx where
  toFun := fun
    | ⟨.inl s₁, a, b, α, β⟩ => .inl ⟨s₁, a, b, α, β⟩
    | ⟨.inr s₂, a, b, α, β⟩ => .inr ⟨s₂, a, b, α, β⟩
  invFun := fun
    | .inl ⟨s₁, a, b, α, β⟩ => ⟨.inl s₁, a, b, α, β⟩
    | .inr ⟨s₂, a, b, α, β⟩ => ⟨.inr s₂, a, b, α, β⟩
  left_inv := by rintro ⟨s₁ | s₂, a, b, α, β⟩ <;> rfl
  right_inv := by rintro (⟨s₁, a, b, α, β⟩ | ⟨s₂, a, b, α, β⟩) <;> rfl

lemma gammaSumIdxEquiv_src (S₁ S₂ : ProjSpec) (x : ((S₁.sum S₂).gamma I.m).Idx) :
    ((S₁.gamma I.m).sum (S₂.gamma I.m)).src (I.gammaSumIdxEquiv S₁ S₂ x) =
      ((S₁.sum S₂).gamma I.m).src x := by
  rcases x with ⟨s₁ | s₂, a, b, α, β⟩ <;> rfl

lemma gammaSumIdxEquiv_tgt (S₁ S₂ : ProjSpec) (x : ((S₁.sum S₂).gamma I.m).Idx) :
    ((S₁.gamma I.m).sum (S₂.gamma I.m)).tgt (I.gammaSumIdxEquiv S₁ S₂ x) =
      ((S₁.sum S₂).gamma I.m).tgt x := by
  rcases x with ⟨s₁ | s₂, a, b, α, β⟩ <;> rfl

/-- Canonical `Aᵉ`-linear isomorphism `Γ(S₁ ⊕ S₂) ≃ₗ Γ(S₁) × Γ(S₂)`. -/
def gammaSumEquiv (S₁ S₂ : ProjSpec) :
    ProjBimod I.idemp ((S₁.sum S₂).gamma I.m) ≃ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (S₁.gamma I.m) × ProjBimod I.idemp (S₂.gamma I.m)) :=
  (ProjBimod.equivOfIdxEquiv (I.gammaSumIdxEquiv S₁ S₂)
    (I.gammaSumIdxEquiv_src S₁ S₂) (I.gammaSumIdxEquiv_tgt S₁ S₂)).trans
    (ProjBimod.sumEquiv (S₁.gamma I.m) (S₂.gamma I.m))

lemma gammaSumEquiv_apply_fst (S₁ S₂ : ProjSpec) (x : ProjBimod I.idemp ((S₁.sum S₂).gamma I.m))
    (i₁ : (S₁.gamma I.m).Idx) :
    ((I.gammaSumEquiv S₁ S₂ x).1 i₁).1 = (x ((I.gammaSumIdxEquiv S₁ S₂).symm (.inl i₁))).1 := rfl

lemma gammaSumEquiv_apply_snd (S₁ S₂ : ProjSpec) (x : ProjBimod I.idemp ((S₁.sum S₂).gamma I.m))
    (i₂ : (S₂.gamma I.m).Idx) :
    ((I.gammaSumEquiv S₁ S₂ x).2 i₂).1 = (x ((I.gammaSumIdxEquiv S₁ S₂).symm (.inr i₂))).1 := rfl

/-- `gammaToUJ` valued in `U × J` (using `I.gammaToUJ_mem`). -/
def gammaToUJ_J {S : ProjSpec} (φ : ProjBimod I.idemp S →ₗ[EnvAlg k I.A] I.J) :
    ProjBimod I.idemp (S.gamma I.m) →ₗ[EnvAlg k I.A] (ProjBimod I.idemp I.S_U × I.J) where
  toFun x := ((I.gammaToUJ φ x).1, ⟨(I.gammaToUJ φ x).2, I.gammaToUJ_mem φ x⟩)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Surjection `Γ(H₀ ⊕ S_J) → Γ H₀ × (U × J)` combining `id_{Γ H₀}` and `gammaToUJ_J pJ`. -/
def piSTarg :
    ProjBimod I.idemp (I.STarg.gamma I.m) →ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (I.H₀.gamma I.m) × (ProjBimod I.idemp I.S_U × I.J)) :=
  (LinearMap.prodMap LinearMap.id (I.gammaToUJ_J I.pJ)).comp (I.gammaSumEquiv I.H₀ I.S_J).toLinearMap

lemma piSTarg_surj : Function.Surjective I.piSTarg := by
  rintro ⟨h, u, j⟩
  rcases I.gammaToUJ_pJ_surj u j with ⟨x, hx⟩
  refine ⟨(I.gammaSumEquiv I.H₀ I.S_J).symm (h, x), ?_⟩
  simp only [piSTarg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply, LinearMap.id_apply, gammaToUJ_J,
    LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext rfl (Prod.ext ?_ (Subtype.ext ?_))
  · dsimp only; exact congrArg Prod.fst hx
  · dsimp only; exact congrArg Prod.snd hx

/-- Diagonal splitting `Γ S ≃ₗ S × (Γ S \ S)` of a projective bimodule. -/
def splitGammaDiagEquiv (S : ProjSpec) :
    ProjBimod I.idemp (S.gamma I.m) ≃ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp S × ProjBimod I.idemp (I.compSpec S)) :=
  (ProjBimod.equivOfIdxEquiv (I.splitGammaDiag S)
    (I.splitGammaDiag_src S) (I.splitGammaDiag_tgt S)).trans
    (ProjBimod.sumEquiv S (I.compSpec S))

/-- The target map `Φ_comp : Γ W₀ → Γ H₀ × (U × J)` that is `0` on `W₀`, `phiIso` on `Γ W₀ \ W₀`,
and `0` in `J`. -/
def phiCompMap :
    ProjBimod I.idemp (I.W₀.gamma I.m) →ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (I.H₀.gamma I.m) × (ProjBimod I.idemp I.S_U × I.J)) where
  toFun w :=
    let p := I.phiIso (I.splitGammaDiagEquiv I.W₀ w).2
    ((I.splitGammaDiagEquiv I.H₀).symm (0, p.1), (p.2, 0))
  map_add' w₁ w₂ := by
    simp only [map_add, Prod.snd_add, Prod.fst_add]
    refine Prod.ext ?_ (Prod.ext rfl (by simp))
    change (I.splitGammaDiagEquiv I.H₀).symm (0, _) =
      (I.splitGammaDiagEquiv I.H₀).symm (0, _) + (I.splitGammaDiagEquiv I.H₀).symm (0, _)
    rw [← map_add]; exact congrArg _ (Prod.ext (by simp) rfl)
  map_smul' r w := by
    simp only [map_smul, Prod.smul_snd, Prod.smul_fst, RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext rfl (by simp))
    change (I.splitGammaDiagEquiv I.H₀).symm (0, _) =
      r • (I.splitGammaDiagEquiv I.H₀).symm (0, _)
    rw [← map_smul]; exact congrArg _ (Prod.ext (by simp) rfl)

/-- Copy count `B₀ = nA + nB` for constructing the fixed targets `T11, T12, T21`. -/
abbrev B₀ : ℕ := I.nA + I.nB

lemma nA_le_B₀ : I.nA ≤ I.B₀ := Nat.le_add_right _ _
lemma nA_add_nB_le_B₀ : I.nA + I.nB ≤ I.B₀ := le_refl _

/-- Lifted matrix `M11_pre : Γ W₀ → Γ(H₀ ⊕ S_J)` satisfying `piSTarg (M11_pre w) = - phiCompMap w`. -/
def M11PreMat : ProjMat I.idemp (I.W₀.gamma I.m) (I.STarg.gamma I.m) :=
  -(ProjMat.ofLinearMap (Classical.choose (ProjBimod.lift_surj I.piSTarg I.piSTarg_surj I.phiCompMap)))

lemma piSTarg_M11PreMat (w : ProjBimod I.idemp (I.W₀.gamma I.m)) :
    I.piSTarg (I.M11PreMat.toLinearMap w) = -I.phiCompMap w := by
  unfold M11PreMat
  let g := ProjMat.ofLinearMap (Classical.choose (ProjBimod.lift_surj I.piSTarg I.piSTarg_surj I.phiCompMap))
  have hneg : (-g).toLinearMap w = -(g.toLinearMap w) := by
    ext y
    change (∑ x, (w x).1 * -g.entry x y) = -(∑ x, (w x).1 * g.entry x y)
    simp_rw [_root_.mul_neg (w _).1]
    exact Finset.sum_neg_distrib (f := fun x ↦ (w x).1 * g.entry x y)
  have hmap_neg : I.piSTarg (-(g.toLinearMap w)) = -(I.piSTarg (g.toLinearMap w)) := by
    have h0 : -(g.toLinearMap w) + g.toLinearMap w = 0 := by
      funext s; ext; exact neg_add_cancel _
    have h : I.piSTarg (-(g.toLinearMap w)) + I.piSTarg (g.toLinearMap w) = 0 := by
      rw [← map_add, h0, map_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (I.piSTarg (-(g.toLinearMap w))).1 = -(I.piSTarg (g.toLinearMap w)).1
      funext s; ext
      exact eq_neg_of_add_eq_zero_left
        (congrArg (fun p ↦ (p.1 s).1) h)
    · change (I.piSTarg (-(g.toLinearMap w))).2.1 = -(I.piSTarg (g.toLinearMap w)).2.1
      funext s; ext
      exact eq_neg_of_add_eq_zero_left
        (congrArg (fun p ↦ (p.2.1 s).1) h)
    · change (I.piSTarg (-(g.toLinearMap w))).2.2 = -(I.piSTarg (g.toLinearMap w)).2.2
      exact Subtype.ext (eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ p.2.2.1) h))
  change I.piSTarg ((-g).toLinearMap w) = -I.phiCompMap w
  rw [hneg, hmap_neg]
  congr 1
  dsimp only [g]
  rw [ProjMat.toLinearMap_ofLinearMap]
  exact LinearMap.congr_fun
    (Classical.choose_spec (ProjBimod.lift_surj I.piSTarg I.piSTarg_surj I.phiCompMap)) w

/-- Target matrix `T11 : CommonSpec B₀ → CommonSpec B₀` supported on `Block_A → Block_B`. -/
def T11Mat : ProjMat I.idemp (CommonSpec I.m I.B₀) (CommonSpec I.m I.B₀) :=
  (I.A1SplitMat I.B₀ I.nA_le_B₀).mul (I.M11PreMat.mul (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀))

lemma T11Mat_support (σ τ : (CommonSpec I.m I.B₀).Idx) (hne : I.T11Mat.entry σ τ ≠ 0) :
    (σ.1.val < I.nA ∧ (σ.2.2.2 = SpecialCoords.tIdx ∨ σ.2.2.2 = I.coords.exchIdx)) ∧
    (I.nA ≤ τ.1.val ∧ τ.1.val < I.nA + I.nB ∧
      (τ.2.2.2 = SpecialCoords.tIdx ∨ τ.2.2.2 = I.coords.exchIdx)) := by
  have hex : ∃ x y,
      (I.A1SplitMat I.B₀ I.nA_le_B₀).entry σ x ≠ 0 ∧
      (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀).entry y τ ≠ 0 := by
    by_contra hall
    apply hne
    simp only [T11Mat, ProjMat.mul]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h1 : (I.A1SplitMat I.B₀ I.nA_le_B₀).entry σ x = 0
    · rw [h1, zero_mul]
    · suffices (∑ y, I.M11PreMat.entry x y * (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀).entry y τ) = 0 by
        rw [this, mul_zero]
      apply Finset.sum_eq_zero
      intro y _
      have h2 : (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀).entry y τ = 0 := by
        by_contra h2; exact hall ⟨x, y, h1, h2⟩
      rw [h2, mul_zero]
  rcases hex with ⟨x, y, h1, h2⟩
  have hσ : σ = I.aTarget I.B₀ I.nA_le_B₀ x := by
    by_contra hne'; exact h1 (by simp [A1SplitMat, hne'])
  have hτ : τ = I.bSource I.B₀ I.nA_add_nB_le_B₀ y := by
    by_contra hne'; exact h2 (by simp [B1PreSecMat, hne'])
  subst hσ; subst hτ
  refine ⟨⟨(I.eA _).isLt, ?_⟩, ⟨Nat.le_add_right _ _, by dsimp only [bSource]; exact Nat.add_lt_add_left (I.eB _).isLt _, ?_⟩⟩
  · -- `tCoordToIndex` is always `tIdx` or `exchIdx`
    dsimp only [aTarget, tCoordToIndex]
    cases I.targetTCoord (I.W₀.src x.1) x.2.1 x.2.2.2.1 with
    | common u => exact Or.inl rfl
    | extra h1 h2 => exact Or.inr rfl
  · dsimp only [bSource, tCoordToIndex]
    cases I.targetTCoord (I.STarg.tgt y.1) y.2.2.1 y.2.2.2.2 with
    | common u => exact Or.inl rfl
    | extra h1 h2 => exact Or.inr rfl

/-- Helper matrix sending `embedDiag w₀ ∈ Γ W₀` to `-A0Mat` placed at `(v, c.1, p, sRIdx)` for `v < nA`,
and `0` on `compSpec W₀`. -/
def A0ToSRMat : ProjMat I.idemp (I.W₀.gamma I.m) (CommonSpec I.m I.B₀) where
  entry x τ :=
    if h : x = I.embedDiag I.W₀ x.1 ∧ τ.1.val < I.nA ∧ τ.2.2.1 = Vertex.p ∧
        τ.2.2.2 = I.coords.sRIdx then
      if ha : τ.2.1 ≠ Vertex.p then
        -((I.A0Mat I.B₀ I.nA_le_B₀).entry x.1 (τ.1, ⟨τ.2.1, ha⟩))
      else 0
    else 0
  corner x τ := by
    by_cases h : x = I.embedDiag I.W₀ x.1 ∧ τ.1.val < I.nA ∧ τ.2.2.1 = Vertex.p ∧
        τ.2.2.2 = I.coords.sRIdx
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      by_cases ha : τ.2.1 ≠ Vertex.p
      · rw [dite_eq_left_of_eq_true (eq_true ha)]
        have hs1 : (I.W₀.gamma I.m).src x = I.W₀.src x.1 := by
          conv_lhs => rw [h.1]
          rfl
        have ht1 : (I.W₀.gamma I.m).tgt x = I.W₀.tgt x.1 := by
          conv_lhs => rw [h.1]
          rfl
        have hcor := (I.A0Mat I.B₀ I.nA_le_B₀).corner x.1 (τ.1, ⟨τ.2.1, ha⟩)
        change I.idemp.ePair (I.W₀.gamma I.m |>.src x) (I.W₀.gamma I.m |>.tgt x) *
            (-(I.A0Mat I.B₀ I.nA_le_B₀).entry x.1 (τ.1, ⟨τ.2.1, ha⟩)) *
            I.idemp.ePair τ.2.1 τ.2.2.1 = _
        rw [hs1, ht1, h.2.2.1, _root_.mul_neg (I.idemp.ePair _ _), neg_mul]
        exact congrArg Neg.neg hcor
      · rw [dite_eq_right_of_eq_false (eq_false ha)]; simp
    · rw [dite_eq_right_of_eq_false (eq_false h)]; simp

/-- Target matrix `T12 : CommonSpec B₀ → CommonSpec B₀` supported on `Block_A → Block_sR`. -/
def T12Mat : ProjMat I.idemp (CommonSpec I.m I.B₀) (CommonSpec I.m I.B₀) :=
  (I.A1SplitMat I.B₀ I.nA_le_B₀).mul I.A0ToSRMat

lemma T12Mat_support (σ τ : (CommonSpec I.m I.B₀).Idx) (hne : I.T12Mat.entry σ τ ≠ 0) :
    (σ.1.val < I.nA ∧ (σ.2.2.2 = SpecialCoords.tIdx ∨ σ.2.2.2 = I.coords.exchIdx)) ∧
    (τ.1.val < I.nA ∧ τ.2.2.2 = I.coords.sRIdx) := by
  have hex : ∃ x, (I.A1SplitMat I.B₀ I.nA_le_B₀).entry σ x ≠ 0 ∧ I.A0ToSRMat.entry x τ ≠ 0 := by
    by_contra hall
    apply hne
    simp only [T12Mat, ProjMat.mul]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h1 : (I.A1SplitMat I.B₀ I.nA_le_B₀).entry σ x = 0
    · rw [h1, zero_mul]
    · have h2 : I.A0ToSRMat.entry x τ = 0 := by
        by_contra h2; exact hall ⟨x, h1, h2⟩
      rw [h2, mul_zero]
  rcases hex with ⟨x, h1, h2⟩
  have hσ : σ = I.aTarget I.B₀ I.nA_le_B₀ x := by
    by_contra hne'; exact h1 (by simp [A1SplitMat, hne'])
  have hτ : τ.1.val < I.nA ∧ τ.2.2.2 = I.coords.sRIdx := by
    by_contra hnot
    apply h2
    simp only [A0ToSRMat]
    rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ hnot ⟨h.2.1, h.2.2.2⟩))]
  subst hσ
  refine ⟨⟨(I.eA _).isLt, ?_⟩, hτ⟩
  dsimp only [aTarget, tCoordToIndex]
  cases I.targetTCoord (I.W₀.src x.1) x.2.1 x.2.2.2.1 with
  | common u => exact Or.inl rfl
  | extra h1 h2 => exact Or.inr rfl

/-- The target map `B0TargetMap : W₊(B₀) → Γ H₀ × (U × J)` sending `w₊` to
`((ι_diag (B0_H w₊)), (0, pJ (B0_J w₊)))`. -/
def B0TargetMap :
    ProjBimod I.idemp (WPlusSpec I.B₀) →ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (I.H₀.gamma I.m) × (ProjBimod I.idemp I.S_U × I.J)) where
  toFun w :=
    let p := ProjBimod.sumEquiv I.H₀ I.S_J ((I.B0PreMat I.B₀ I.nA_add_nB_le_B₀).toLinearMap w)
    ((I.splitGammaDiagEquiv I.H₀).symm (p.1, 0), (0, I.pJ p.2))
  map_add' w₁ w₂ := by
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    refine Prod.ext ?_ (Prod.ext (by simp) rfl)
    change (I.splitGammaDiagEquiv I.H₀).symm (_, 0) =
      (I.splitGammaDiagEquiv I.H₀).symm (_, 0) + (I.splitGammaDiagEquiv I.H₀).symm (_, 0)
    rw [← map_add]; exact congrArg _ (Prod.ext rfl (by simp))
  map_smul' r w := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext (by simp) rfl)
    change (I.splitGammaDiagEquiv I.H₀).symm (_, 0) =
      r • (I.splitGammaDiagEquiv I.H₀).symm (_, 0)
    rw [← map_smul]; exact congrArg _ (Prod.ext rfl (by simp))

/-- Lifted matrix `M21_pre : W₊(B₀) → Γ(H₀ ⊕ S_J)` supported on copies `nA ≤ u < nA + nB`
and satisfying `piSTarg (M21_pre w) = - B0TargetMap w`. -/
def M21PreMatRaw : ProjMat I.idemp (WPlusSpec I.B₀) (I.STarg.gamma I.m) :=
  -(ProjMat.ofLinearMap (Classical.choose (ProjBimod.lift_surj I.piSTarg I.piSTarg_surj I.B0TargetMap)))

def M21PreMat : ProjMat I.idemp (WPlusSpec I.B₀) (I.STarg.gamma I.m) where
  entry x y := if I.nA ≤ x.1.val then I.M21PreMatRaw.entry x y else 0
  corner x y := by
    split_ifs with h
    · exact I.M21PreMatRaw.corner x y
    · simp

lemma piSTarg_M21PreMat (w : ProjBimod I.idemp (WPlusSpec I.B₀)) :
    I.piSTarg (I.M21PreMat.toLinearMap w) = -I.B0TargetMap w := by
  have hraw : ∀ u, I.piSTarg (I.M21PreMatRaw.toLinearMap u) = -I.B0TargetMap u := by
    intro u
    unfold M21PreMatRaw
    let g := ProjMat.ofLinearMap (Classical.choose (ProjBimod.lift_surj I.piSTarg I.piSTarg_surj I.B0TargetMap))
    have hneg : (-g).toLinearMap u = -(g.toLinearMap u) := by
      ext y
      change (∑ x, (u x).1 * -g.entry x y) = -(∑ x, (u x).1 * g.entry x y)
      simp_rw [_root_.mul_neg (u _).1]
      exact Finset.sum_neg_distrib (f := fun x ↦ (u x).1 * g.entry x y)
    have hmap_neg : I.piSTarg (-(g.toLinearMap u)) = -(I.piSTarg (g.toLinearMap u)) := by
      have h0 : -(g.toLinearMap u) + g.toLinearMap u = 0 := by
        funext s; ext; exact neg_add_cancel _
      have h : I.piSTarg (-(g.toLinearMap u)) + I.piSTarg (g.toLinearMap u) = 0 := by
        rw [← map_add, h0, map_zero]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (I.piSTarg (-(g.toLinearMap u))).1 = -(I.piSTarg (g.toLinearMap u)).1
        funext s; ext
        exact eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ (p.1 s).1) h)
      · change (I.piSTarg (-(g.toLinearMap u))).2.1 = -(I.piSTarg (g.toLinearMap u)).2.1
        funext s; ext
        exact eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ (p.2.1 s).1) h)
      · change (I.piSTarg (-(g.toLinearMap u))).2.2 = -(I.piSTarg (g.toLinearMap u)).2.2
        exact Subtype.ext (eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ p.2.2.1) h))
    change I.piSTarg ((-g).toLinearMap u) = -I.B0TargetMap u
    rw [hneg, hmap_neg]
    congr 1
    dsimp only [g]
    rw [ProjMat.toLinearMap_ofLinearMap]
    exact LinearMap.congr_fun
      (Classical.choose_spec (ProjBimod.lift_surj I.piSTarg I.piSTarg_surj I.B0TargetMap)) u
  have hsum0 : I.piSTarg (I.M21PreMat.toLinearMap w) + I.B0TargetMap w = 0 := by
    rw [ProjBimod.eq_sum_basisGen w, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x _
    rw [map_smul, map_smul, map_smul, ← smul_add]
    suffices h : I.piSTarg (I.M21PreMat.toLinearMap (ProjBimod.basisGen (WPlusSpec I.B₀) x)) +
        I.B0TargetMap (ProjBimod.basisGen (WPlusSpec I.B₀) x) = 0 by
      rw [h, smul_zero]
    by_cases hx : I.nA ≤ x.1.val
    · have heq : I.M21PreMat.toLinearMap (ProjBimod.basisGen (WPlusSpec I.B₀) x) =
          I.M21PreMatRaw.toLinearMap (ProjBimod.basisGen (WPlusSpec I.B₀) x) := by
        funext y; ext
        have h1 := congrArg (fun M : ProjMat I.idemp (WPlusSpec I.B₀) (I.STarg.gamma I.m) ↦ M.entry x y)
          (ProjMat.ofLinearMap_toLinearMap I.M21PreMat)
        have h2 := congrArg (fun M : ProjMat I.idemp (WPlusSpec I.B₀) (I.STarg.gamma I.m) ↦ M.entry x y)
          (ProjMat.ofLinearMap_toLinearMap I.M21PreMatRaw)
        change (ProjMat.ofLinearMap I.M21PreMat.toLinearMap).entry x y =
          (ProjMat.ofLinearMap I.M21PreMatRaw.toLinearMap).entry x y
        rw [h1, h2]
        simp only [M21PreMat, hx, ↓reduceIte]
      rw [heq, hraw]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext s; ext; exact neg_add_cancel _
      · funext s; ext; exact neg_add_cancel _
      · exact Subtype.ext (neg_add_cancel _)
    · have hzeroL : I.M21PreMat.toLinearMap (ProjBimod.basisGen (WPlusSpec I.B₀) x) = 0 := by
        funext y; ext
        have h1 := congrArg (fun M : ProjMat I.idemp (WPlusSpec I.B₀) (I.STarg.gamma I.m) ↦ M.entry x y)
          (ProjMat.ofLinearMap_toLinearMap I.M21PreMat)
        change (ProjMat.ofLinearMap I.M21PreMat.toLinearMap).entry x y = 0
        rw [h1]
        simp only [M21PreMat, hx, ↓reduceIte]
      have hzeroR : (I.B0PreMat I.B₀ I.nA_add_nB_le_B₀).toLinearMap
          (ProjBimod.basisGen (WPlusSpec I.B₀) x) = 0 := by
        funext z; ext
        have h1 := congrArg (fun M : ProjMat I.idemp (WPlusSpec I.B₀) I.STarg ↦ M.entry x z)
          (ProjMat.ofLinearMap_toLinearMap (I.B0PreMat I.B₀ I.nA_add_nB_le_B₀))
        change (ProjMat.ofLinearMap (I.B0PreMat I.B₀ I.nA_add_nB_le_B₀).toLinearMap).entry x z = 0
        rw [h1]
        simp only [B0PreMat]
        rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ hx h.1))]
      simp only [hzeroL, map_zero, B0TargetMap, LinearMap.coe_mk, AddHom.coe_mk, hzeroR,
        Prod.fst_zero, Prod.snd_zero]
      have h0 : (I.splitGammaDiagEquiv I.H₀).symm (0, 0) = 0 := map_zero _
      rw [h0]
      simp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (I.piSTarg (I.M21PreMat.toLinearMap w)).1 = -(I.B0TargetMap w).1
    funext s; ext
    exact eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ (p.1 s).1) hsum0)
  · change (I.piSTarg (I.M21PreMat.toLinearMap w)).2.1 = -(I.B0TargetMap w).2.1
    funext s; ext
    exact eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ (p.2.1 s).1) hsum0)
  · change (I.piSTarg (I.M21PreMat.toLinearMap w)).2.2 = -(I.B0TargetMap w).2.2
    exact Subtype.ext (eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ p.2.2.1) hsum0))

/-- Embedding `Block_sL` (`nA ≤ u < nA + nB`, `a = p`, `b ≠ p`, `y = sLIdx`) into `W₊(B₀)`. -/
def sLToWPlusMat : ProjMat I.idemp (CommonSpec I.m I.B₀) (WPlusSpec I.B₀) where
  entry σ x :=
    if σ.1 = x.1 ∧ σ.2.1 = Vertex.p ∧ σ.2.2.1 = x.2.1 ∧ σ.2.2.2 = I.coords.sLIdx then
      I.idemp.ePair Vertex.p x.2.1
    else 0
  corner σ x := by
    split_ifs with h
    · rcases h with ⟨_, ha, hb, _⟩
      change I.idemp.ePair σ.2.1 σ.2.2.1 * I.idemp.ePair Vertex.p x.2.1 *
          I.idemp.ePair Vertex.p x.2.1 = _
      rw [ha, hb, I.idemp.ePair_mul_self, I.idemp.ePair_mul_self]
    · simp

/-- Target matrix `T21 : CommonSpec B₀ → CommonSpec B₀` supported on `Block_sL → Block_B`. -/
def T21Mat : ProjMat I.idemp (CommonSpec I.m I.B₀) (CommonSpec I.m I.B₀) :=
  I.sLToWPlusMat.mul (I.M21PreMat.mul (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀))

lemma T21Mat_support (σ τ : (CommonSpec I.m I.B₀).Idx) (hne : I.T21Mat.entry σ τ ≠ 0) :
    (I.nA ≤ σ.1.val ∧ σ.1.val < I.nA + I.nB ∧ σ.2.2.2 = I.coords.sLIdx) ∧
    (I.nA ≤ τ.1.val ∧ τ.1.val < I.nA + I.nB ∧
      (τ.2.2.2 = SpecialCoords.tIdx ∨ τ.2.2.2 = I.coords.exchIdx)) := by
  have hex : ∃ x y,
      I.sLToWPlusMat.entry σ x ≠ 0 ∧ I.M21PreMat.entry x y ≠ 0 ∧
      (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀).entry y τ ≠ 0 := by
    by_contra hall
    apply hne
    simp only [T21Mat, ProjMat.mul]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h1 : I.sLToWPlusMat.entry σ x = 0
    · rw [h1, zero_mul]
    · suffices (∑ y, I.M21PreMat.entry x y * (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀).entry y τ) = 0 by
        rw [this, mul_zero]
      apply Finset.sum_eq_zero
      intro y _
      by_cases h2 : I.M21PreMat.entry x y = 0
      · rw [h2, zero_mul]
      · have h3 : (I.B1PreSecMat I.B₀ I.nA_add_nB_le_B₀).entry y τ = 0 := by
          by_contra h3; exact hall ⟨x, y, h1, h2, h3⟩
        rw [h3, mul_zero]
  rcases hex with ⟨x, y, h1, h2, h3⟩
  have hσ1 : σ.1 = x.1 ∧ σ.2.2.2 = I.coords.sLIdx := by
    by_contra hnot
    apply h1
    simp only [sLToWPlusMat]
    apply ite_eq_right_iff.mpr
    intro h
    exact absurd ⟨h.1, h.2.2.2⟩ hnot
  have hxge : I.nA ≤ x.1.val := by
    by_contra hlt; exact h2 (by simp [M21PreMat, hlt])
  have hτ : τ = I.bSource I.B₀ I.nA_add_nB_le_B₀ y := by
    by_contra hne'; exact h3 (by simp [B1PreSecMat, hne'])
  subst hτ
  refine ⟨⟨by rw [hσ1.1]; exact hxge, σ.1.isLt, hσ1.2⟩,
    ⟨Nat.le_add_right _ _, by dsimp only [bSource]; exact Nat.add_lt_add_left (I.eB _).isLt _, ?_⟩⟩
  dsimp only [bSource, tCoordToIndex]
  cases I.targetTCoord (I.STarg.tgt y.1) y.2.2.1 y.2.2.2.2 with
  | common u => exact Or.inl rfl
  | extra h1 h2 => exact Or.inr rfl

/-- Combined target matrix `T = T11 + T12 + T21` on `CommonSpec B₀`. -/
def targetMat : ProjMat I.idemp (CommonSpec I.m I.B₀) (CommonSpec I.m I.B₀) :=
  I.T11Mat + I.T12Mat + I.T21Mat

lemma targetMat_support (σ τ : (CommonSpec I.m I.B₀).Idx) (hne : I.targetMat.entry σ τ ≠ 0) :
    I.isSourcePos σ.1.val σ.2.2.2 ∧ I.isTargetPos τ.1.val τ.2.2.2 := by
  have hor : I.T11Mat.entry σ τ ≠ 0 ∨ I.T12Mat.entry σ τ ≠ 0 ∨ I.T21Mat.entry σ τ ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    change I.T11Mat.entry σ τ + I.T12Mat.entry σ τ + I.T21Mat.entry σ τ = 0
    rw [h.1, h.2.1, h.2.2, add_zero, add_zero]
  rcases hor with h11 | h12 | h21
  · rcases I.T11Mat_support σ τ h11 with ⟨hσ, hτ⟩
    exact ⟨Or.inl hσ, Or.inl hτ⟩
  · rcases I.T12Mat_support σ τ h12 with ⟨hσ, hτ⟩
    exact ⟨Or.inl hσ, Or.inr hτ⟩
  · rcases I.T21Mat_support σ τ h21 with ⟨hσ, hτ⟩
    exact ⟨Or.inr hσ, Or.inl hτ⟩

lemma targetMat_sL_to_sR_zero (σ τ : (CommonSpec I.m I.B₀).Idx)
    (hσ : σ.2.2.2 = I.coords.sLIdx) (hτ : τ.2.2.2 = I.coords.sRIdx) :
    I.targetMat.entry σ τ = 0 := by
  have hne_sa : ∀ {i j : Fin 7}, i ≠ j → I.coords.setAside i ≠ I.coords.setAside j :=
    fun hij heq ↦ hij (I.coords.setAside_inj heq)
  have h11 : I.T11Mat.entry σ τ = 0 := by
    by_contra hne
    have h := (I.T11Mat_support σ τ hne).1.2
    rw [hσ] at h
    rcases h with h | h
    · exact hne_sa (i := ⟨3, by decide⟩) (j := ⟨0, by decide⟩) (by decide) h
    · exact hne_sa (i := ⟨3, by decide⟩) (j := ⟨1, by decide⟩) (by decide) h
  have h12 : I.T12Mat.entry σ τ = 0 := by
    by_contra hne
    have h := (I.T12Mat_support σ τ hne).1.2
    rw [hσ] at h
    rcases h with h | h
    · exact hne_sa (i := ⟨3, by decide⟩) (j := ⟨0, by decide⟩) (by decide) h
    · exact hne_sa (i := ⟨3, by decide⟩) (j := ⟨1, by decide⟩) (by decide) h
  have h21 : I.T21Mat.entry σ τ = 0 := by
    by_contra hne
    have h := (I.T21Mat_support σ τ hne).2.2.2
    rw [hτ] at h
    rcases h with h | h
    · exact hne_sa (i := ⟨4, by decide⟩) (j := ⟨0, by decide⟩) (by decide) h
    · exact hne_sa (i := ⟨4, by decide⟩) (j := ⟨1, by decide⟩) (by decide) h
  change I.T11Mat.entry σ τ + I.T12Mat.entry σ τ + I.T21Mat.entry σ τ = 0
  rw [h11, h12, h21, add_zero, add_zero]

end BlockElimInput

end GorensteinSymmetry.Part23
