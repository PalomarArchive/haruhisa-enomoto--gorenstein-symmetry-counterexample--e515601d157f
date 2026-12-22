module

public import GorensteinSymmetry.Part23.Block.SideBlocks

/-! # Decomposing the source and target of the substituted differential
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Final projective bimodule specifications `W = W₀ ⊕ W₊(BFinal)` and `H = H₀ ⊕ H₊(BFinal)`. -/
@[reducible] def WFinal : ProjSpec := I.W₀.sum (WPlusSpec I.BFinal)
@[reducible] def HFinal : ProjSpec := I.H₀.sum (HPlusSpec I.BFinal)

/-- Component `B₀_H : W₊(BFinal) → H₀` of `B₀_pre`. -/
def B0HMat : ProjMat I.idemp (WPlusSpec I.BFinal) I.H₀ where
  entry x h := (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).entry x (.inl h)
  corner x h := (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).corner x (.inl h)

/-- Component `B₀_J : W₊(BFinal) → S_J` of `B₀_pre`. -/
def B0JMat : ProjMat I.idemp (WPlusSpec I.BFinal) I.S_J where
  entry x j := (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).entry x (.inr j)
  corner x j := (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).corner x (.inr j)

/-- Block matrix `D₀ : W₀ ⊕ W₊ → H₀ ⊕ H₊` with blocks `[[0, A₀], [B₀_H, D₊]]`. -/
def D0Mat : ProjMat I.idemp I.WFinal I.HFinal where
  entry
    | .inl _, .inl _ => 0
    | .inl w₀, .inr y => (I.A0Mat I.BFinal I.hBFinal_ge_nA).entry w₀ y
    | .inr x, .inl h₀ => I.B0HMat.entry x h₀
    | .inr x, .inr y => I.DPlusMat.entry x y
  corner s t := by
    rcases s with w₀ | x <;> rcases t with h₀ | y
    · simp
    · exact (I.A0Mat I.BFinal I.hBFinal_ge_nA).corner w₀ y
    · exact I.B0HMat.corner x h₀
    · exact I.DPlusMat.corner x y

/-- The `Aᵉ`-linear map `D₀ : ProjBimod WFinal →ₗ ProjBimod HFinal`. -/
def D0Map : ProjBimod I.idemp I.WFinal →ₗ[EnvAlg k I.A] ProjBimod I.idemp I.HFinal :=
  I.D0Mat.toLinearMap

/-- Matrix `θ_pre : W₀ ⊕ W₊ → S_J` (`0` on `W₀`, `B₀_J` on `W₊`). -/
def thetaPreMat : ProjMat I.idemp I.WFinal I.S_J where
  entry
    | .inl _, _ => 0
    | .inr x, j => I.B0JMat.entry x j
  corner s j := by
    rcases s with w₀ | x
    · simp
    · exact I.B0JMat.corner x j

/-- The `Aᵉ`-linear map `θ : ProjBimod WFinal →ₗ J` factored as `pJ ∘ θ_pre`. -/
def thetaMap : ProjBimod I.idemp I.WFinal →ₗ[EnvAlg k I.A] I.J :=
  I.pJ.comp I.thetaPreMat.toLinearMap

/-- Splitting `Γ(W₊(BFinal)) ≃ₗ W₊(BFinal) × CommonSpec BFinal × ExtraExtraSpec BFinal`. -/
def splitGammaWPlusEquiv :
    ProjBimod I.idemp ((WPlusSpec I.BFinal).gamma I.m) ≃ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (WPlusSpec I.BFinal) ×
        ProjBimod I.idemp (CommonSpec I.m I.BFinal) ×
        ProjBimod I.idemp (ExtraExtraSpec I.BFinal)) :=
  (ProjBimod.equivOfIdxEquiv (I.splitGammaWPlus I.BFinal)
    (I.splitGammaWPlus_src I.BFinal) (I.splitGammaWPlus_tgt I.BFinal)).trans
    ((ProjBimod.sumEquiv (WPlusSpec I.BFinal)
        ((CommonSpec I.m I.BFinal).sum (ExtraExtraSpec I.BFinal))).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
        (ProjBimod.sumEquiv (CommonSpec I.m I.BFinal) (ExtraExtraSpec I.BFinal))))

/-- Splitting `Γ(H₊(BFinal)) ≃ₗ H₊(BFinal) × CommonSpec BFinal × ExtraExtraSpec BFinal`. -/
def splitGammaHPlusEquiv :
    ProjBimod I.idemp ((HPlusSpec I.BFinal).gamma I.m) ≃ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (HPlusSpec I.BFinal) ×
        ProjBimod I.idemp (CommonSpec I.m I.BFinal) ×
        ProjBimod I.idemp (ExtraExtraSpec I.BFinal)) :=
  (ProjBimod.equivOfIdxEquiv (I.splitGammaHPlus I.BFinal)
    (I.splitGammaHPlus_src I.BFinal) (I.splitGammaHPlus_tgt I.BFinal)).trans
    ((ProjBimod.sumEquiv (HPlusSpec I.BFinal)
        ((CommonSpec I.m I.BFinal).sum (ExtraExtraSpec I.BFinal))).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
        (ProjBimod.sumEquiv (CommonSpec I.m I.BFinal) (ExtraExtraSpec I.BFinal))))

/-- Domain 4-block equivalence `eX : Γ(WFinal) ≃ₗ WFinal × (Γ W₀ \ W₀) × Common × EE`. -/
def eXFinal :
    ProjBimod I.idemp (I.WFinal.gamma I.m) ≃ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp I.WFinal ×
        ProjBimod I.idemp (I.compSpec I.W₀) ×
        ProjBimod I.idemp (CommonSpec I.m I.BFinal) ×
        ProjBimod I.idemp (ExtraExtraSpec I.BFinal)) where
  toFun a :=
    let p := I.gammaSumEquiv I.W₀ (WPlusSpec I.BFinal) a
    let q0 := I.splitGammaDiagEquiv I.W₀ p.1
    let qp := I.splitGammaWPlusEquiv p.2
    ((ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal)).symm (q0.1, qp.1), q0.2, qp.2.1, qp.2.2)
  invFun t :=
    let w := ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) t.1
    (I.gammaSumEquiv I.W₀ (WPlusSpec I.BFinal)).symm
      ((I.splitGammaDiagEquiv I.W₀).symm (w.1, t.2.1),
       I.splitGammaWPlusEquiv.symm (w.2, t.2.2.1, t.2.2.2))
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
    funext s; cases s <;> rfl
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
    funext s; cases s <;> rfl
  left_inv a := by
    simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  right_inv t := by
    rcases t with ⟨w, wcomp, c, ee⟩
    simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- Codomain 4-block equivalence `eY : Γ(HFinal) × (U × V) ≃ₗ (HFinal × V) × ((Γ H₀ \ H₀) × U) × Common × EE`. -/
def eYFinal :
    (ProjBimod I.idemp (I.HFinal.gamma I.m) × (ProjBimod I.idemp I.S_U × I.V)) ≃ₗ[EnvAlg k I.A]
      ((ProjBimod I.idemp I.HFinal × I.V) ×
        (ProjBimod I.idemp (I.compSpec I.H₀) × ProjBimod I.idemp I.S_U) ×
        ProjBimod I.idemp (CommonSpec I.m I.BFinal) ×
        ProjBimod I.idemp (ExtraExtraSpec I.BFinal)) where
  toFun b :=
    let p := I.gammaSumEquiv I.H₀ (HPlusSpec I.BFinal) b.1
    let q0 := I.splitGammaDiagEquiv I.H₀ p.1
    let qp := I.splitGammaHPlusEquiv p.2
    (((ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm (q0.1, qp.1), b.2.2),
     (q0.2, b.2.1), qp.2.1, qp.2.2)
  invFun t :=
    let h := ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal) t.1.1
    ((I.gammaSumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
        ((I.splitGammaDiagEquiv I.H₀).symm (h.1, t.2.1.1),
         I.splitGammaHPlusEquiv.symm (h.2, t.2.2.1, t.2.2.2)),
     (t.2.1.2, t.1.2))
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))
    funext s; cases s <;> rfl
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))
    funext s; cases s <;> rfl
  left_inv b := by
    rcases b with ⟨h, u, v⟩
    simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  right_inv t := by
    rcases t with ⟨⟨h, v⟩, ⟨hcomp, u⟩, c, ee⟩
    simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- Combined map `B1FullMap = piSTarg ∘ B1PreCommonMat : CommonSpec BFinal →ₗ Γ H₀ × (U × J)`. -/
def B1FullMap :
    ProjBimod I.idemp (CommonSpec I.m I.BFinal) →ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (I.H₀.gamma I.m) × (ProjBimod I.idemp I.S_U × I.J)) :=
  I.piSTarg.comp (I.B1PreCommonMat I.BFinal I.hBFinal_ge_B₀).toLinearMap

/-- Block map `f₁ : WFinal →ₗ CommonSpec BFinal`. -/
def f1Final :
    ProjBimod I.idemp I.WFinal →ₗ[EnvAlg k I.A] ProjBimod I.idemp (CommonSpec I.m I.BFinal) where
  toFun w :=
    let p := ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) w
    (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (p.1, 0)) +
      I.LMat.toLinearMap p.2
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    have h0 : (I.splitGammaDiagEquiv I.W₀).symm
        ((ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) x).1 +
          (ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) y).1, 0) =
        (I.splitGammaDiagEquiv I.W₀).symm ((ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) x).1, 0) +
        (I.splitGammaDiagEquiv I.W₀).symm ((ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) y).1, 0) := by
      rw [← map_add]; exact congrArg _ (Prod.ext rfl (by simp))
    rw [h0, map_add]
    funext c; ext
    change ((_ + _) + (_ + _)) = ((_ + _) + (_ + _))
    abel
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    have h0 : (I.splitGammaDiagEquiv I.W₀).symm
        (r • (ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) x).1, 0) =
        r • (I.splitGammaDiagEquiv I.W₀).symm ((ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) x).1, 0) := by
      rw [← map_smul]; exact congrArg _ (Prod.ext rfl (by simp))
    rw [h0, map_smul, smul_add]

/-- Block map `f₂ : (Γ W₀ \ W₀) →ₗ CommonSpec BFinal`. -/
def f2Final :
    ProjBimod I.idemp (I.compSpec I.W₀) →ₗ[EnvAlg k I.A] ProjBimod I.idemp (CommonSpec I.m I.BFinal) where
  toFun wcomp :=
    (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp))
  map_add' x y := by
    have h0 : (I.splitGammaDiagEquiv I.W₀).symm (0, x + y) =
        (I.splitGammaDiagEquiv I.W₀).symm (0, x) + (I.splitGammaDiagEquiv I.W₀).symm (0, y) := by
      rw [← map_add]; exact congrArg _ (Prod.ext (by simp) rfl)
    rw [h0, map_add]
  map_smul' r x := by
    have h0 : (I.splitGammaDiagEquiv I.W₀).symm (0, r • x) =
        r • (I.splitGammaDiagEquiv I.W₀).symm (0, x) := by
      rw [← map_smul]; exact congrArg _ (Prod.ext (by simp) rfl)
    rw [h0, map_smul]; rfl

/-- Block map `g₁ : CommonSpec BFinal →ₗ HFinal × V`. -/
def g1Final :
    ProjBimod I.idemp (CommonSpec I.m I.BFinal) →ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp I.HFinal × I.V) where
  toFun c :=
    let p := I.B1FullMap c
    ((ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
      ((I.splitGammaDiagEquiv I.H₀ p.1).1, I.RMat.toLinearMap c), p.2.2.1)
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    refine Prod.ext ?_ rfl
    funext s; cases s <;> rfl
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply]
    refine Prod.ext ?_ rfl
    funext s; cases s <;> rfl

/-- Block map `g₂ : CommonSpec BFinal →ₗ (Γ H₀ \ H₀) × U`. -/
def g2Final :
    ProjBimod I.idemp (CommonSpec I.m I.BFinal) →ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (I.compSpec I.H₀) × ProjBimod I.idemp I.S_U) where
  toFun c :=
    let p := I.B1FullMap c
    ((I.splitGammaDiagEquiv I.H₀ p.1).2, p.2.1)
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Top differential `dTop = (Γ D₀, Γ_θ) : Γ WFinal →ₗ Γ HFinal × (U × V)`. -/
def dTopFinal :
    ProjBimod I.idemp (I.WFinal.gamma I.m) →ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (I.HFinal.gamma I.m) × (ProjBimod I.idemp I.S_U × I.V)) :=
  LinearMap.prod (I.subst.gammaMap I.D0Map) (I.gammaToUJ I.thetaMap)

/-- Bottom differential `dBot = (D₀, incl_J ∘ θ) : WFinal →ₗ HFinal × V`. -/
def dBotFinal :
    ProjBimod I.idemp I.WFinal →ₗ[EnvAlg k I.A] (ProjBimod I.idemp I.HFinal × I.V) :=
  LinearMap.prod I.D0Map (I.J.subtype.comp I.thetaMap)

/-- Block-entry projection lemmas for `Γ(D0Mat)` and `Γ(thetaPreMat)`. -/
lemma gamma_D0Mat_inl_inl (x₀ : (I.W₀.gamma I.m).Idx) (y₀ : (I.H₀.gamma I.m).Idx) :
    (I.subst.gammaMat I.D0Mat).entry
      ((I.gammaSumIdxEquiv I.W₀ (WPlusSpec I.BFinal)).symm (.inl x₀))
      ((I.gammaSumIdxEquiv I.H₀ (HPlusSpec I.BFinal)).symm (.inl y₀)) = 0 := by
  rcases x₀ with ⟨s, a, b, α, β⟩; rcases y₀ with ⟨t, c, d, γ, δ⟩
  simp [MatrixSubst.gammaMat, D0Mat, gammaSumIdxEquiv]

lemma gamma_D0Mat_inl_inr (x₀ : (I.W₀.gamma I.m).Idx) (y₁ : ((HPlusSpec I.BFinal).gamma I.m).Idx) :
    (I.subst.gammaMat I.D0Mat).entry
      ((I.gammaSumIdxEquiv I.W₀ (WPlusSpec I.BFinal)).symm (.inl x₀))
      ((I.gammaSumIdxEquiv I.H₀ (HPlusSpec I.BFinal)).symm (.inr y₁)) =
    (I.subst.gammaMat (I.A0Mat I.BFinal I.hBFinal_ge_nA)).entry x₀ y₁ := by
  rcases x₀ with ⟨s, a, b, α, β⟩; rcases y₁ with ⟨t, c, d, γ, δ⟩; rfl

lemma gamma_D0Mat_inr_inl (x₁ : ((WPlusSpec I.BFinal).gamma I.m).Idx) (y₀ : (I.H₀.gamma I.m).Idx) :
    (I.subst.gammaMat I.D0Mat).entry
      ((I.gammaSumIdxEquiv I.W₀ (WPlusSpec I.BFinal)).symm (.inr x₁))
      ((I.gammaSumIdxEquiv I.H₀ (HPlusSpec I.BFinal)).symm (.inl y₀)) =
    (I.subst.gammaMat (I.B0PreMat I.BFinal I.hBFinal_ge_B₀)).entry x₁
      ((I.gammaSumIdxEquiv I.H₀ I.S_J).symm (.inl y₀)) := by
  rcases x₁ with ⟨s, a, b, α, β⟩; rcases y₀ with ⟨t, c, d, γ, δ⟩; rfl

lemma gamma_D0Mat_inr_inr (x₁ : ((WPlusSpec I.BFinal).gamma I.m).Idx)
    (y₁ : ((HPlusSpec I.BFinal).gamma I.m).Idx) :
    (I.subst.gammaMat I.D0Mat).entry
      ((I.gammaSumIdxEquiv I.W₀ (WPlusSpec I.BFinal)).symm (.inr x₁))
      ((I.gammaSumIdxEquiv I.H₀ (HPlusSpec I.BFinal)).symm (.inr y₁)) =
    (I.subst.gammaMat I.DPlusMat).entry x₁ y₁ := by
  rcases x₁ with ⟨s, a, b, α, β⟩; rcases y₁ with ⟨t, c, d, γ, δ⟩
  simp only [MatrixSubst.gammaMat, D0Mat, gammaSumIdxEquiv]
  rfl

lemma gamma_thetaPreMat_inl (x₀ : (I.W₀.gamma I.m).Idx) (y₁ : (I.S_J.gamma I.m).Idx) :
    (I.subst.gammaMat I.thetaPreMat).entry
      ((I.gammaSumIdxEquiv I.W₀ (WPlusSpec I.BFinal)).symm (.inl x₀)) y₁ = 0 := by
  rcases x₀ with ⟨s, a, b, α, β⟩; rcases y₁ with ⟨t, c, d, γ, δ⟩
  simp [MatrixSubst.gammaMat, thetaPreMat, gammaSumIdxEquiv]

lemma gamma_thetaPreMat_inr (x₁ : ((WPlusSpec I.BFinal).gamma I.m).Idx) (y₁ : (I.S_J.gamma I.m).Idx) :
    (I.subst.gammaMat I.thetaPreMat).entry
      ((I.gammaSumIdxEquiv I.W₀ (WPlusSpec I.BFinal)).symm (.inr x₁)) y₁ =
    (I.subst.gammaMat (I.B0PreMat I.BFinal I.hBFinal_ge_B₀)).entry x₁
      ((I.gammaSumIdxEquiv I.H₀ I.S_J).symm (.inr y₁)) := by
  rcases x₁ with ⟨s, a, b, α, β⟩; rcases y₁ with ⟨t, c, d, γ, δ⟩; rfl


/-- In the sum decomposition, ΓD₀ and the preliminary Γθ together are the
two columns of the block matrix with rows (0, ΓA₀) and (ΓB₀, ΓD₊). -/
private lemma gamma_columns (a : ProjBimod I.idemp (I.WFinal.gamma I.m)) :
    let w := I.gammaSumEquiv I.W₀ (WPlusSpec I.BFinal) a
    let b := I.gammaSumEquiv I.H₀ I.S_J
      ((I.subst.gammaMat (I.B0PreMat I.BFinal I.hBFinal_ge_B₀)).toLinearMap w.2)
    I.gammaSumEquiv I.H₀ (HPlusSpec I.BFinal) (I.subst.gammaMap I.D0Map a) =
      (b.1, (I.subst.gammaMat (I.A0Mat I.BFinal I.hBFinal_ge_nA)).toLinearMap w.1 +
        (I.subst.gammaMat I.DPlusMat).toLinearMap w.2) ∧
    I.subst.gammaMap I.thetaPreMat.toLinearMap a = b.2 := by
  simp only [D0Map, MatrixSubst.gammaMap_toLinearMap]
  refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> funext y <;> ext
  all_goals
    simp only [I.gammaSumEquiv_apply_fst, I.gammaSumEquiv_apply_snd, Pi.add_apply,
      Submodule.coe_add, ProjMat.toLinearMap_apply_val]
    rw [← Equiv.sum_comp (I.gammaSumIdxEquiv I.W₀ (WPlusSpec I.BFinal)).symm, Fintype.sum_sum_type]
  · simp only [I.gamma_D0Mat_inl_inl, I.gamma_D0Mat_inr_inl, mul_zero,
      Finset.sum_const_zero, zero_add]
  · simp only [I.gamma_D0Mat_inl_inr, I.gamma_D0Mat_inr_inr]
  · simp only [I.gamma_thetaPreMat_inl, I.gamma_thetaPreMat_inr, mul_zero,
      Finset.sum_const_zero, zero_add]

private lemma gamma_B0_apply (z : ProjBimod I.idemp ((WPlusSpec I.BFinal).gamma I.m)) :
    (I.subst.gammaMat (I.B0PreMat I.BFinal I.hBFinal_ge_B₀)).toLinearMap z =
      (I.B1PreCommonMat I.BFinal I.hBFinal_ge_B₀).toLinearMap (I.splitGammaWPlusEquiv z).2.1 := by
  funext y; ext
  rw [ProjMat.toLinearMap_apply_val, ← Equiv.sum_comp (I.splitGammaWPlus I.BFinal).symm,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs (x : (WPlusSpec I.BFinal).Idx) := I.gamma_B0PreMat_nonCommon_zero I.BFinal
    I.hBFinal_ge_B₀ ((I.splitGammaWPlus I.BFinal).symm (.inl x)) y rfl
  have he (e : (ExtraExtraSpec I.BFinal).Idx) := I.gamma_B0PreMat_nonCommon_zero I.BFinal
    I.hBFinal_ge_B₀ ((I.splitGammaWPlus I.BFinal).symm (.inr (.inr e))) y rfl
  simp only [hs, he, mul_zero, Finset.sum_const_zero, zero_add, add_zero, I.gamma_B0PreMat_common]
  rfl

private lemma gamma_A0_apply (w : ProjBimod I.idemp (I.W₀.gamma I.m)) :
    I.splitGammaHPlusEquiv ((I.subst.gammaMat (I.A0Mat I.BFinal I.hBFinal_ge_nA)).toLinearMap w) =
      (0, (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap w, 0) := by
  let α := I.subst.gammaMat (I.A0Mat I.BFinal I.hBFinal_ge_nA)
  have hz (y : ((HPlusSpec I.BFinal).gamma I.m).Idx) (hy : y.1.2.1 = cVtx) :
      (α.toLinearMap w y).1 = 0 := by
    rw [ProjMat.toLinearMap_apply_val]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [show α.entry x y = 0 from I.gamma_A0Mat_nonCommon_zero _ _ x y hy, mul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext y <;> ext
  · exact hz ((I.splitGammaHPlus I.BFinal).symm (.inl y)) rfl
  · change (α.toLinearMap w ((I.splitGammaHPlus I.BFinal).symm (.inr (.inl y)))).1 = _
    simp only [α, ProjMat.toLinearMap_apply_val, I.gamma_A0Mat_common]
    rfl
  · exact hz ((I.splitGammaHPlus I.BFinal).symm (.inr (.inr y))) rfl

private lemma gamma_DPlus_apply (z : ProjBimod I.idemp ((WPlusSpec I.BFinal).gamma I.m)) :
    let q := I.splitGammaWPlusEquiv z
    I.splitGammaHPlusEquiv ((I.subst.gammaMat I.DPlusMat).toLinearMap z) =
      (I.RMat.toLinearMap q.2.1, I.LMat.toLinearMap q.1 + I.PMat.toLinearMap q.2.1, q.2.2) := by
  have hs (t : ProjBimod I.idemp ((HPlusSpec I.BFinal).gamma I.m)) (y : (HPlusSpec I.BFinal).Idx) :
      ((I.splitGammaHPlusEquiv t).1 y).1 =
        (t ((I.splitGammaHPlus I.BFinal).symm (.inl y))).1 := rfl
  have hc (t : ProjBimod I.idemp ((HPlusSpec I.BFinal).gamma I.m)) (y : (CommonSpec I.m I.BFinal).Idx) :
      ((I.splitGammaHPlusEquiv t).2.1 y).1 =
        (t ((I.splitGammaHPlus I.BFinal).symm (.inr (.inl y)))).1 := rfl
  have he (t : ProjBimod I.idemp ((HPlusSpec I.BFinal).gamma I.m)) (y : (ExtraExtraSpec I.BFinal).Idx) :
      ((I.splitGammaHPlusEquiv t).2.2 y).1 =
        (t ((I.splitGammaHPlus I.BFinal).symm (.inr (.inr y)))).1 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext y <;> ext
  all_goals
    simp only [hs, hc, he, Pi.add_apply, Submodule.coe_add, ProjMat.toLinearMap_apply_val]
    rw [← Equiv.sum_comp (I.splitGammaWPlus I.BFinal).symm, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [I.gamma_DPlusMat, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  · rfl
  · rfl
  · rw [Fintype.sum_eq_single y]
    · simp only [ProjMat.id, ↓reduceIte]
      exact ((I.splitGammaWPlusEquiv z).2.2 y).2
    · intro e he; simp [ProjMat.id, he]

/-- Conjugation identity: `eYFinal (dTopFinal a) = fourBlockMap f1Final f2Final g1Final g2Final P Q (eXFinal a)`. -/
lemma hconj_final (a : ProjBimod I.idemp (I.WFinal.gamma I.m)) :
    I.eYFinal (I.dTopFinal a) =
      fourBlockMap I.f1Final I.f2Final I.g1Final I.g2Final
        I.PEquiv.toLinearMap (LinearEquiv.refl (EnvAlg k I.A) _).toLinearMap (I.eXFinal a) := by
  -- Decompose `a` into `(w₀, w_comp)` in `Γ W₀` and `(w₊, c_in, ee_in)` in `Γ W₊`.
  let pA := I.gammaSumEquiv I.W₀ (WPlusSpec I.BFinal) a
  let wAll := pA.1
  let wpAll := pA.2
  let qW0 := I.splitGammaDiagEquiv I.W₀ wAll
  let qWp := I.splitGammaWPlusEquiv wpAll
  let cIn := qWp.2.1
  have hD := I.gamma_columns a
  dsimp only at hD
  rw [I.gamma_B0_apply] at hD
  have hH0_eq := congrArg Prod.fst hD.1
  have hHp := congrArg (fun p ↦ I.splitGammaHPlusEquiv p.2) hD.1
  dsimp only at hH0_eq hHp
  rw [map_add, I.gamma_A0_apply, I.gamma_DPlus_apply] at hHp
  simp only [Prod.mk_add_mk, zero_add] at hHp
  have hUV_eq : I.gammaToUJ I.thetaMap a =
      ((I.B1FullMap cIn).2.1, (I.B1FullMap cIn).2.2.1) := by
    unfold thetaMap
    rw [I.gammaToUJ_comp, LinearMap.comp_apply, hD.2]
    rfl
  have hHp_comm : (I.splitGammaHPlusEquiv
      (I.gammaSumEquiv I.H₀ (HPlusSpec I.BFinal) (I.subst.gammaMap I.D0Map a)).2).2.1 =
      I.f1Final (I.eXFinal a).1 + I.f2Final (I.eXFinal a).2.1 + I.PEquiv.toLinearMap cIn := by
    have hA_split :
        (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap wAll =
        (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (qW0.1, 0)) +
        (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (0, qW0.2)) := by
      rw [← map_add, ← map_add]
      have hpair : (qW0.1, (0 : ProjBimod I.idemp (I.compSpec I.W₀))) + (0, qW0.2) = qW0 :=
        Prod.ext (by simp) (by simp)
      rw [hpair]
      exact congrArg _ ((I.splitGammaDiagEquiv I.W₀).symm_apply_apply wAll).symm
    have hf1_eq : I.f1Final (I.eXFinal a).1 =
        (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (qW0.1, 0)) +
          I.LMat.toLinearMap qWp.1 := by
      simp [f1Final, eXFinal, pA, wAll, wpAll, qW0, qWp]
    have hf2_eq : I.f2Final (I.eXFinal a).2.1 =
        (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (0, qW0.2)) :=
      rfl
    rw [show _ = _ from congrArg (fun p ↦ p.2.1) hHp, hf1_eq, hf2_eq]
    change (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap wAll +
      (I.LMat.toLinearMap qWp.1 + I.PMat.toLinearMap cIn) = _
    rw [hA_split]
    rw [add_add_add_comm _ _ (I.LMat.toLinearMap qWp.1), ← add_assoc]
    rfl
  have hHp_surv := congrArg Prod.fst hHp
  dsimp only at hHp_surv
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · change (ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
        ((I.splitGammaDiagEquiv I.H₀
          (I.gammaSumEquiv I.H₀ (HPlusSpec I.BFinal) (I.subst.gammaMap I.D0Map a)).1).1,
         (I.splitGammaHPlusEquiv
          (I.gammaSumEquiv I.H₀ (HPlusSpec I.BFinal) (I.subst.gammaMap I.D0Map a)).2).1) =
      (ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
        ((I.splitGammaDiagEquiv I.H₀ (I.B1FullMap cIn).1).1, I.RMat.toLinearMap cIn)
    rw [hH0_eq, hHp_surv]; rfl
  · change (I.gammaToUJ I.thetaMap a).2 = (I.B1FullMap cIn).2.2.1
    rw [hUV_eq]
  · change (I.splitGammaDiagEquiv I.H₀
        (I.gammaSumEquiv I.H₀ (HPlusSpec I.BFinal) (I.subst.gammaMap I.D0Map a)).1).2 =
      (I.splitGammaDiagEquiv I.H₀ (I.B1FullMap cIn).1).2
    rw [hH0_eq]; rfl
  · change (I.gammaToUJ I.thetaMap a).1 = (I.B1FullMap cIn).2.1
    rw [hUV_eq]
  · exact hHp_comm
  · exact congrArg (fun p ↦ p.2.2) hHp

end BlockElimInput

end GorensteinSymmetry.Part23
