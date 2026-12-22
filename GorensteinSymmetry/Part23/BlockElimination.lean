module

public import GorensteinSymmetry.Part23.Block.BlockComparison
public import GorensteinSymmetry.Part23.Block.SchurMixed
public import GorensteinSymmetry.Part23.Block.SchurPlus

/-! # Removing the projective discrepancy by two extra degrees

For any `BlockElimInput`, `constructBlockElimination` gives projectives W and H,
maps D₀ and θ, and a quasi-isomorphism from (Γ D₀, Γ_θ) to (D₀, incl_J ∘ θ).
The projection in the second degree restricts to (0, pr_V) on U ⊕ V.

The construction uses the general elimination in `SchurElimination`. Here we
compute the map in the coordinates of `BlockComparison`. We identify
the four remaining blocks in `SchurMixed` and `SchurPlus`.
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Auxiliary: applying `B1FullMap ∘ P⁻¹ ∘ A₁` to `w : Γ W₀` gives `-phiCompMap w`. -/
lemma B1Full_PInv_A1 (w : ProjBimod I.idemp (I.W₀.gamma I.m)) :
    I.B1FullMap (I.PEquiv.symm ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap w)) =
      -I.phiCompMap w := by
  have hcomp : I.B1FullMap (I.PEquiv.symm ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap w)) =
      I.piSTarg (((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).mul
        (I.PInvMat.mul (I.B1PreCommonMat I.BFinal I.hBFinal_ge_B₀))).toLinearMap w) := by
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_mul]; rfl
  rw [hcomp, I.schur_phiComp]
  exact I.piSTarg_M11PreMat w

/-- Auxiliary: applying `R ∘ P⁻¹ ∘ A₁` to `ι_diag w₀` gives `-A₀ w₀`, and to `ι_comp w_comp` gives `0`. -/
lemma R_PInv_A1_diag (w₀ : ProjBimod I.idemp I.W₀) :
    I.RMat.toLinearMap (I.PEquiv.symm
        ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (w₀, 0)))) =
      -((I.A0Mat I.BFinal I.hBFinal_ge_nA).toLinearMap w₀) := by
  have hcomp : I.RMat.toLinearMap (I.PEquiv.symm
      ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (w₀, 0)))) =
      ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).mul (I.PInvMat.mul I.RMat)).toLinearMap
        ((I.splitGammaDiagEquiv I.W₀).symm (w₀, 0)) := by
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_mul]; rfl
  rw [hcomp]
  funext y; ext
  change (∑ x : (I.W₀.gamma I.m).Idx,
      (((I.splitGammaDiagEquiv I.W₀).symm (w₀, 0)) x).1 *
        ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).mul (I.PInvMat.mul I.RMat)).entry x y) =
    -(∑ s : I.W₀.Idx, (w₀ s).1 * (I.A0Mat I.BFinal I.hBFinal_ge_nA).entry s y)
  simp_rw [I.schur_A0]
  rw [← Equiv.sum_comp (I.splitGammaDiag I.W₀).symm, Fintype.sum_sum_type]
  have hcomp0 : (∑ x : (I.compSpec I.W₀).Idx,
      (((I.splitGammaDiagEquiv I.W₀).symm (w₀, 0)) ((I.splitGammaDiag I.W₀).symm (.inr x))).1 *
        if ((I.splitGammaDiag I.W₀).symm (.inr x)) =
            I.embedDiag I.W₀ ((I.splitGammaDiag I.W₀).symm (.inr x)).1 then
          -(I.A0Mat I.BFinal I.hBFinal_ge_nA).entry ((I.splitGammaDiag I.W₀).symm (.inr x)).1 y
        else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    have hnot : (I.splitGammaDiag I.W₀).symm (.inr x) ≠
        I.embedDiag I.W₀ ((I.splitGammaDiag I.W₀).symm (.inr x)).1 := fun h ↦ x.2 ⟨_, h⟩
    simp [hnot]
  rw [hcomp0, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiag : (I.splitGammaDiag I.W₀).symm (.inl s) =
      I.embedDiag I.W₀ ((I.splitGammaDiag I.W₀).symm (.inl s)).1 := rfl
  have hw : (((I.splitGammaDiagEquiv I.W₀).symm (w₀, 0)) ((I.splitGammaDiag I.W₀).symm (.inl s))).1 =
      (w₀ s).1 := by
    have := congrArg (fun p : ProjBimod I.idemp I.W₀ × ProjBimod I.idemp (I.compSpec I.W₀) ↦ (p.1 s).1)
      ((I.splitGammaDiagEquiv I.W₀).apply_symm_apply (w₀, 0))
    exact this
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiag h), hw]
  exact _root_.mul_neg (w₀ s).1 ((I.A0Mat I.BFinal I.hBFinal_ge_nA).entry s y)

lemma R_PInv_A1_comp (wcomp : ProjBimod I.idemp (I.compSpec I.W₀)) :
    I.RMat.toLinearMap (I.PEquiv.symm
        ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)))) = 0 := by
  have hcomp : I.RMat.toLinearMap (I.PEquiv.symm
      ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)))) =
      ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).mul (I.PInvMat.mul I.RMat)).toLinearMap
        ((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)) := by
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_mul]; rfl
  rw [hcomp]
  funext y; ext
  change (∑ x : (I.W₀.gamma I.m).Idx,
      (((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)) x).1 *
        ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).mul (I.PInvMat.mul I.RMat)).entry x y) = 0
  simp_rw [I.schur_A0]
  rw [← Equiv.sum_comp (I.splitGammaDiag I.W₀).symm, Fintype.sum_sum_type]
  have h1 : (∑ s : I.W₀.Idx,
      (((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)) ((I.splitGammaDiag I.W₀).symm (.inl s))).1 *
        if ((I.splitGammaDiag I.W₀).symm (.inl s)) =
            I.embedDiag I.W₀ ((I.splitGammaDiag I.W₀).symm (.inl s)).1 then
          -(I.A0Mat I.BFinal I.hBFinal_ge_nA).entry ((I.splitGammaDiag I.W₀).symm (.inl s)).1 y
        else 0) = 0 := by
    apply Finset.sum_eq_zero; intro s _
    have h0 : (((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)) ((I.splitGammaDiag I.W₀).symm (.inl s))).1 = 0 :=
      congrArg (fun p : ProjBimod I.idemp I.W₀ × ProjBimod I.idemp (I.compSpec I.W₀) ↦ (p.1 s).1)
        ((I.splitGammaDiagEquiv I.W₀).apply_symm_apply (0, wcomp))
    rw [h0, zero_mul]
  have h2 : (∑ x : (I.compSpec I.W₀).Idx,
      (((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)) ((I.splitGammaDiag I.W₀).symm (.inr x))).1 *
        if ((I.splitGammaDiag I.W₀).symm (.inr x)) =
            I.embedDiag I.W₀ ((I.splitGammaDiag I.W₀).symm (.inr x)).1 then
          -(I.A0Mat I.BFinal I.hBFinal_ge_nA).entry ((I.splitGammaDiag I.W₀).symm (.inr x)).1 y
        else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    have hnot : (I.splitGammaDiag I.W₀).symm (.inr x) ≠
        I.embedDiag I.W₀ ((I.splitGammaDiag I.W₀).symm (.inr x)).1 := fun h ↦ x.2 ⟨_, h⟩
    simp [hnot]
  rw [h1, h2, add_zero]

/-- Embedding of `W₊(B₀)` indices into `W₊(BFinal)` indices. -/
@[reducible] def embWPlusB₀ : (WPlusSpec I.B₀).Idx ↪ (WPlusSpec I.BFinal).Idx where
  toFun x := (⟨x.1.val, lt_of_lt_of_le x.1.isLt I.hBFinal_ge_B₀⟩, x.2)
  inj' x₁ x₂ h := by
    dsimp only at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (congrArg (Fin.val : Fin I.BFinal → ℕ) h1)) h2

/-- Restrict a `W₊(BFinal)` vector to its first `B₀` copies. -/
@[reducible] def restrictWPlusB₀ (wp : ProjBimod I.idemp (WPlusSpec I.BFinal)) :
    ProjBimod I.idemp (WPlusSpec I.B₀) :=
  fun x ↦ wp (⟨x.1.val, lt_of_lt_of_le x.1.isLt I.hBFinal_ge_B₀⟩, x.2)

/-- Restricting a `W₊(BFinal)` vector to its first `B₀` copies does not change `B0PreMat`. -/
lemma B0PreMat_restrict (wp : ProjBimod I.idemp (WPlusSpec I.BFinal)) :
    (I.B0PreMat I.B₀ I.nA_add_nB_le_B₀).toLinearMap (I.restrictWPlusB₀ wp) =
      (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).toLinearMap wp := by
  funext z; ext
  rw [ProjMat.toLinearMap_apply_val, ProjMat.toLinearMap_apply_val]
  have hsub : (∑ x ∈ (Finset.univ : Finset (WPlusSpec I.B₀).Idx).map I.embWPlusB₀,
      (wp x).1 * (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).entry x z) =
    ∑ x : (WPlusSpec I.BFinal).Idx,
      (wp x).1 * (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).entry x z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hnot : ¬x.1.val < I.nA + I.nB := fun hlt ↦
      hx (Finset.mem_map.mpr ⟨(⟨x.1.val, hlt⟩, x.2), Finset.mem_univ _, Prod.ext (Fin.ext rfl) rfl⟩)
    have hz : (I.B0PreMat I.BFinal I.hBFinal_ge_B₀).entry x z = 0 := by
      simp only [B0PreMat]; rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ hnot h.2.1))]
    rw [hz, mul_zero]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he : I.embWPlusB₀ x = (⟨x.1.val, lt_of_lt_of_le x.1.isLt I.hBFinal_ge_B₀⟩, x.2) := rfl
  rw [he]
  refine congrArg (fun m ↦ (I.restrictWPlusB₀ wp x).1 * m) ?_
  simp only [B0PreMat]

/-- Matrix application `(L * P⁻¹ * B₁_pre) wp = M21PreMat (restrictWPlusB₀ wp)`. -/
lemma L_PInv_B1Pre_apply (wp : ProjBimod I.idemp (WPlusSpec I.BFinal)) :
    ((I.LMat.mul (I.PInvMat.mul (I.B1PreCommonMat I.BFinal I.hBFinal_ge_B₀))).toLinearMap wp) =
      I.M21PreMat.toLinearMap (I.restrictWPlusB₀ wp) := by
  funext y; ext
  rw [ProjMat.toLinearMap_apply_val, ProjMat.toLinearMap_apply_val]
  simp_rw [I.schur_B0]
  have hsub : (∑ x ∈ (Finset.univ : Finset (WPlusSpec I.B₀).Idx).map I.embWPlusB₀,
      (wp x).1 * if h : x.1.val < I.B₀ then I.M21PreMat.entry (⟨x.1.val, h⟩, x.2) y else 0) =
    ∑ x : (WPlusSpec I.BFinal).Idx,
      (wp x).1 * if h : x.1.val < I.B₀ then I.M21PreMat.entry (⟨x.1.val, h⟩, x.2) y else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hnot : ¬x.1.val < I.B₀ := fun hlt ↦
      hx (Finset.mem_map.mpr ⟨(⟨x.1.val, hlt⟩, x.2), Finset.mem_univ _, Prod.ext (Fin.ext rfl) rfl⟩)
    rw [dite_eq_right_of_eq_false (eq_false hnot), mul_zero]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hlt : (I.embWPlusB₀ x).1.val < I.B₀ := x.1.isLt
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hx : (⟨(I.embWPlusB₀ x).1.val, hlt⟩, (I.embWPlusB₀ x).2) = x := by
    cases x with | mk a b => cases a; rfl
  rw [hx]; rfl

/-- Auxiliary: applying `B1FullMap ∘ P⁻¹ ∘ L` to `wp : W₊(BFinal)` gives
`- ((ι_diag (B0HMat wp)), (0, pJ (B0JMat wp)))`. -/
lemma B1Full_PInv_L (wp : ProjBimod I.idemp (WPlusSpec I.BFinal)) :
    I.B1FullMap (I.PEquiv.symm (I.LMat.toLinearMap wp)) =
      -((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap wp, 0),
        (0, I.pJ (I.B0JMat.toLinearMap wp))) := by
  have hcomp : I.B1FullMap (I.PEquiv.symm (I.LMat.toLinearMap wp)) =
      I.piSTarg ((I.LMat.mul (I.PInvMat.mul (I.B1PreCommonMat I.BFinal I.hBFinal_ge_B₀))).toLinearMap wp) := by
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_mul]; rfl
  rw [hcomp, I.L_PInv_B1Pre_apply wp, I.piSTarg_M21PreMat (I.restrictWPlusB₀ wp)]
  have hB0H : (ProjBimod.sumEquiv I.H₀ I.S_J
      ((I.B0PreMat I.BFinal I.hBFinal_ge_B₀).toLinearMap wp)).1 = I.B0HMat.toLinearMap wp := by
    funext h; ext
    change ((I.B0PreMat I.BFinal I.hBFinal_ge_B₀).toLinearMap wp (.inl h)).1 =
      (I.B0HMat.toLinearMap wp h).1
    rw [ProjMat.toLinearMap_apply_val, ProjMat.toLinearMap_apply_val]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [B0HMat]
  have hB0J : (ProjBimod.sumEquiv I.H₀ I.S_J
      ((I.B0PreMat I.BFinal I.hBFinal_ge_B₀).toLinearMap wp)).2 = I.B0JMat.toLinearMap wp := by
    funext j; ext
    change ((I.B0PreMat I.BFinal I.hBFinal_ge_B₀).toLinearMap wp (.inr j)).1 =
      (I.B0JMat.toLinearMap wp j).1
    rw [ProjMat.toLinearMap_apply_val, ProjMat.toLinearMap_apply_val]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [B0JMat]
  refine congrArg Neg.neg ?_
  simp only [B0TargetMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [I.B0PreMat_restrict wp, hB0H, hB0J]

/-- Auxiliary: applying `R ∘ P⁻¹ ∘ L` to `wp : W₊(BFinal)` gives `- DPlusMat wp`. -/
lemma R_PInv_L (wp : ProjBimod I.idemp (WPlusSpec I.BFinal)) :
    I.RMat.toLinearMap (I.PEquiv.symm (I.LMat.toLinearMap wp)) = -(I.DPlusMat.toLinearMap wp) := by
  have hcomp : I.RMat.toLinearMap (I.PEquiv.symm (I.LMat.toLinearMap wp)) =
      (I.LMat.mul (I.PInvMat.mul I.RMat)).toLinearMap wp := by
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_mul]; rfl
  rw [hcomp, I.schur_DPlus]
  exact ProjMat.toLinearMap_neg_apply I.DPlusMat wp

/-- The 4 Schur equations `h11, h12, h21, h22` for `fourBlock_transport_quasiIso`. -/
lemma h11_final (w : ProjBimod I.idemp I.WFinal) :
    -I.g1Final (I.PEquiv.symm (I.f1Final w)) = I.dBotFinal w := by
  let p := ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) w
  have hf1 : I.f1Final w =
      (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (p.1, 0)) +
      I.LMat.toLinearMap p.2 := rfl
  have hB1 : I.B1FullMap (I.PEquiv.symm (I.f1Final w)) =
      -((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0),
        (0, I.pJ (I.B0JMat.toLinearMap p.2))) := by
    rw [hf1, map_add, map_add, I.B1Full_PInv_A1, I.B1Full_PInv_L]
    have hphi0 : I.phiCompMap ((I.splitGammaDiagEquiv I.W₀).symm (p.1, 0)) = 0 := by
      simp [phiCompMap]
    have hneg0 : -(0 : ProjBimod I.idemp (I.H₀.gamma I.m) × (ProjBimod I.idemp I.S_U × I.J)) = 0 :=
      Prod.ext (by funext s; ext; exact neg_zero)
        (Prod.ext (by funext s; ext; exact neg_zero) (Subtype.ext neg_zero))
    rw [hphi0, hneg0, zero_add]
  have hR : I.RMat.toLinearMap (I.PEquiv.symm (I.f1Final w)) =
      -((I.A0Mat I.BFinal I.hBFinal_ge_nA).toLinearMap p.1 + I.DPlusMat.toLinearMap p.2) := by
    rw [hf1, map_add, map_add, I.R_PInv_A1_diag, I.R_PInv_L]
    funext y; ext
    change (-((I.A0Mat I.BFinal I.hBFinal_ge_nA).toLinearMap p.1 y).1 + -(I.DPlusMat.toLinearMap p.2 y).1) =
      -(((I.A0Mat I.BFinal I.hBFinal_ge_nA).toLinearMap p.1 y).1 + (I.DPlusMat.toLinearMap p.2 y).1)
    abel
  have hD0 : I.D0Map w = (ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
      (I.B0HMat.toLinearMap p.2,
       (I.A0Mat I.BFinal I.hBFinal_ge_nA).toLinearMap p.1 + I.DPlusMat.toLinearMap p.2) := by
    funext s; rcases s with h₀ | y
    · ext
      unfold D0Map
      rw [ProjMat.toLinearMap_apply_val]
      change (∑ x : I.W₀.Idx ⊕ (WPlusSpec I.BFinal).Idx, (w x).1 * I.D0Mat.entry x (.inl h₀)) =
        (I.B0HMat.toLinearMap p.2 h₀).1
      rw [Fintype.sum_sum_type, ProjMat.toLinearMap_apply_val]
      have h0 : (∑ w₀ : I.W₀.Idx, (w (.inl w₀)).1 * I.D0Mat.entry (.inl w₀) (.inl h₀)) = 0 := by
        apply Finset.sum_eq_zero; intro w₀ _; simp [D0Mat]
      rw [h0, zero_add]; rfl
    · ext
      unfold D0Map
      rw [ProjMat.toLinearMap_apply_val]
      change (∑ x : I.W₀.Idx ⊕ (WPlusSpec I.BFinal).Idx, (w x).1 * I.D0Mat.entry x (.inr y)) =
        ((I.A0Mat I.BFinal I.hBFinal_ge_nA).toLinearMap p.1 y).1 + (I.DPlusMat.toLinearMap p.2 y).1
      rw [Fintype.sum_sum_type, ProjMat.toLinearMap_apply_val, ProjMat.toLinearMap_apply_val]
      rfl
  have hth : I.thetaMap w = I.pJ (I.B0JMat.toLinearMap p.2) := by
    change I.pJ (I.thetaPreMat.toLinearMap w) = I.pJ (I.B0JMat.toLinearMap p.2)
    congr 1
    funext j; ext
    rw [ProjMat.toLinearMap_apply_val, ProjMat.toLinearMap_apply_val]
    change (∑ x : I.W₀.Idx ⊕ (WPlusSpec I.BFinal).Idx, (w x).1 * I.thetaPreMat.entry x j) =
      ∑ x : (WPlusSpec I.BFinal).Idx, (p.2 x).1 * I.B0JMat.entry x j
    rw [Fintype.sum_sum_type]
    have h0 : (∑ w₀ : I.W₀.Idx, (w (.inl w₀)).1 * I.thetaPreMat.entry (.inl w₀) j) = 0 := by
      apply Finset.sum_eq_zero; intro w₀ _; simp [thetaPreMat]
    rw [h0, zero_add]; rfl
  refine Prod.ext ?_ ?_
  · change -((ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
        ((I.splitGammaDiagEquiv I.H₀ (I.B1FullMap (I.PEquiv.symm (I.f1Final w))).1).1,
         I.RMat.toLinearMap (I.PEquiv.symm (I.f1Final w)))) = I.D0Map w
    rw [hB1, hR, hD0]
    have hfst : (I.splitGammaDiagEquiv I.H₀
        (-((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0)))).1 =
        -(I.B0HMat.toLinearMap p.2) := by
      have hneg : -((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0)) =
          (I.splitGammaDiagEquiv I.H₀).symm (-(I.B0HMat.toLinearMap p.2), 0) := by
        apply (I.splitGammaDiagEquiv I.H₀).injective
        rw [LinearEquiv.apply_symm_apply]
        have hadd : I.splitGammaDiagEquiv I.H₀
            (-((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0))) +
            (I.B0HMat.toLinearMap p.2, 0) = 0 := by
          conv_lhs =>
            arg 2
            rw [← (I.splitGammaDiagEquiv I.H₀).apply_symm_apply (I.B0HMat.toLinearMap p.2, 0)]
          rw [← map_add]
          have h0 : -((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0)) +
              (I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0) = 0 := by
            funext s; ext; exact neg_add_cancel _
          rw [h0, map_zero]
        refine Prod.ext ?_ ?_
        · funext s; ext; exact eq_neg_of_add_eq_zero_left (congrArg (fun q ↦ (q.1 s).1) hadd)
        · funext s; ext; exact (add_zero _).symm.trans (congrArg (fun q ↦ (q.2 s).1) hadd)
      rw [hneg, LinearEquiv.apply_symm_apply]
    change -((ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
        ((I.splitGammaDiagEquiv I.H₀ (-((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0)))).1,
         -((I.A0Mat I.BFinal I.hBFinal_ge_nA).toLinearMap p.1 + I.DPlusMat.toLinearMap p.2))) = _
    rw [hfst]
    funext s; rcases s with h₀ | y
    · ext; exact neg_neg _
    · ext; exact neg_neg _
  · change -((I.B1FullMap (I.PEquiv.symm (I.f1Final w))).2.2.1) = (I.thetaMap w).1
    rw [hB1, hth]
    exact neg_neg _

lemma h12_final (wcomp : ProjBimod I.idemp (I.compSpec I.W₀)) :
    I.g1Final (I.PEquiv.symm (I.f2Final wcomp)) = 0 := by
  have hB1 : I.B1FullMap (I.PEquiv.symm (I.f2Final wcomp)) =
      -((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1), ((I.phiIso wcomp).2, 0)) := by
    change I.B1FullMap (I.PEquiv.symm
      ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)))) = _
    rw [I.B1Full_PInv_A1]
    simp [phiCompMap]
  have hR : I.RMat.toLinearMap (I.PEquiv.symm (I.f2Final wcomp)) = 0 := I.R_PInv_A1_comp wcomp
  refine Prod.ext ?_ ?_
  · change (ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
        ((I.splitGammaDiagEquiv I.H₀ (I.B1FullMap (I.PEquiv.symm (I.f2Final wcomp))).1).1,
         I.RMat.toLinearMap (I.PEquiv.symm (I.f2Final wcomp))) = 0
    rw [hB1, hR]
    have hfst : (I.splitGammaDiagEquiv I.H₀
        (-((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1)))).1 = 0 := by
      have hadd : I.splitGammaDiagEquiv I.H₀
          (-((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1))) +
          (0, (I.phiIso wcomp).1) = 0 := by
        conv_lhs =>
          arg 2
          rw [← (I.splitGammaDiagEquiv I.H₀).apply_symm_apply (0, (I.phiIso wcomp).1)]
        rw [← map_add]
        have h0 : -((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1)) +
            (I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1) = 0 := by
          funext s; ext; exact neg_add_cancel _
        rw [h0, map_zero]
      funext s; ext
      exact (add_zero _).symm.trans (congrArg (fun q ↦ (q.1 s).1) hadd)
    change (ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
        ((I.splitGammaDiagEquiv I.H₀ (-((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1)))).1, 0) = 0
    rw [hfst]
    exact map_zero _
  · change (I.B1FullMap (I.PEquiv.symm (I.f2Final wcomp))).2.2.1 = 0
    rw [hB1]
    simp

lemma h21_final (w : ProjBimod I.idemp I.WFinal) :
    I.g2Final (I.PEquiv.symm (I.f1Final w)) = 0 := by
  let p := ProjBimod.sumEquiv I.W₀ (WPlusSpec I.BFinal) w
  have hf1 : I.f1Final w =
      (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (p.1, 0)) +
      I.LMat.toLinearMap p.2 := rfl
  have hB1 : I.B1FullMap (I.PEquiv.symm (I.f1Final w)) =
      -((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0),
        (0, I.pJ (I.B0JMat.toLinearMap p.2))) := by
    rw [hf1, map_add, map_add, I.B1Full_PInv_A1, I.B1Full_PInv_L]
    have hphi0 : I.phiCompMap ((I.splitGammaDiagEquiv I.W₀).symm (p.1, 0)) = 0 := by
      simp [phiCompMap]
    have hneg0 : -(0 : ProjBimod I.idemp (I.H₀.gamma I.m) × (ProjBimod I.idemp I.S_U × I.J)) = 0 :=
      Prod.ext (by funext s; ext; exact neg_zero)
        (Prod.ext (by funext s; ext; exact neg_zero) (Subtype.ext neg_zero))
    rw [hphi0, hneg0, zero_add]
  refine Prod.ext ?_ ?_
  · change (I.splitGammaDiagEquiv I.H₀ (I.B1FullMap (I.PEquiv.symm (I.f1Final w))).1).2 = 0
    rw [hB1]
    have hadd : I.splitGammaDiagEquiv I.H₀
        (-((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0))) +
        (I.B0HMat.toLinearMap p.2, 0) = 0 := by
      conv_lhs =>
        arg 2
        rw [← (I.splitGammaDiagEquiv I.H₀).apply_symm_apply (I.B0HMat.toLinearMap p.2, 0)]
      rw [← map_add]
      have h0 : -((I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0)) +
          (I.splitGammaDiagEquiv I.H₀).symm (I.B0HMat.toLinearMap p.2, 0) = 0 := by
        funext s; ext; exact neg_add_cancel _
      rw [h0, map_zero]
    funext s; ext
    exact (add_zero _).symm.trans (congrArg (fun q ↦ (q.2 s).1) hadd)
  · change (I.B1FullMap (I.PEquiv.symm (I.f1Final w))).2.1 = 0
    rw [hB1]
    funext s; ext; exact neg_zero

lemma h22_final (wcomp : ProjBimod I.idemp (I.compSpec I.W₀)) :
    -I.g2Final (I.PEquiv.symm (I.f2Final wcomp)) = I.phiIso wcomp := by
  have hB1 : I.B1FullMap (I.PEquiv.symm (I.f2Final wcomp)) =
      -((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1), ((I.phiIso wcomp).2, 0)) := by
    change I.B1FullMap (I.PEquiv.symm
      ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).toLinearMap ((I.splitGammaDiagEquiv I.W₀).symm (0, wcomp)))) = _
    rw [I.B1Full_PInv_A1]
    simp [phiCompMap]
  refine Prod.ext ?_ ?_
  · change -(I.splitGammaDiagEquiv I.H₀ (I.B1FullMap (I.PEquiv.symm (I.f2Final wcomp))).1).2 =
      (I.phiIso wcomp).1
    rw [hB1]
    have hadd : I.splitGammaDiagEquiv I.H₀
        (-((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1))) +
        (0, (I.phiIso wcomp).1) = 0 := by
      conv_lhs =>
        arg 2
        rw [← (I.splitGammaDiagEquiv I.H₀).apply_symm_apply (0, (I.phiIso wcomp).1)]
      rw [← map_add]
      have h0 : -((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1)) +
          (I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1) = 0 := by
        funext s; ext; exact neg_add_cancel _
      rw [h0, map_zero]
    funext s; ext
    have hneg : ((I.splitGammaDiagEquiv I.H₀
        (-((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1)))).2 s).1 =
        -((I.phiIso wcomp).1 s).1 :=
      eq_neg_of_add_eq_zero_left (congrArg (fun q ↦ (q.2 s).1) hadd)
    change -((I.splitGammaDiagEquiv I.H₀
        (-((I.splitGammaDiagEquiv I.H₀).symm (0, (I.phiIso wcomp).1)))).2 s).1 = _
    rw [hneg, neg_neg]
  · change -(I.B1FullMap (I.PEquiv.symm (I.f2Final wcomp))).2.1 = (I.phiIso wcomp).2
    rw [hB1]
    funext s; ext; exact neg_neg _

end BlockElimInput
/-- Explicit Part 3 block-elimination construction for any `I : BlockElimInput k`. -/
def constructBlockElimination {k : Type u} [Field k] (I : BlockElimInput k) :
    BlockElimResult I where
  W := I.WFinal
  H := I.HFinal
  D₀ := I.D0Map
  θ := I.thetaMap
  qi :=
    fourBlock_transport_quasiIso
      I.dTopFinal I.dBotFinal I.eXFinal I.eYFinal
      I.f1Final I.f2Final I.g1Final I.g2Final
      I.PEquiv (LinearEquiv.refl (EnvAlg k I.A) _) I.phiIso
      I.hconj_final I.h11_final I.h12_final I.h21_final I.h22_final
  projY_on_UV u v := by
    change fourBlockProjY I.g1Final I.PEquiv (I.eYFinal (0, (u, v))) = (0, v)
    have h0 : I.eYFinal (0, (u, v)) = ((0, v), (0, u), 0, 0) := by
      simp only [BlockElimInput.eYFinal, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        map_zero, Prod.fst_zero, Prod.snd_zero]
      refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))
      exact map_zero (ProjBimod.sumEquiv I.H₀ (HPlusSpec I.BFinal)).symm
    rw [h0]
    simp [fourBlockProjY]

/-- Main Part 3 theorem: for every valid `BlockElimInput k`, there exist finite projective
bimodules `W, H`, bimodule maps `D₀ : W → H` and `θ : W → J`, and a commuting two-term
quasi-isomorphism from `(Γ D₀, Γ_θ)` to `(D₀, incl_J ∘ θ)` restricting on `U ⊕ V` to `(0, pr_V)`. -/
theorem exists_blockElimination_quasiIso {k : Type u} [Field k] (I : BlockElimInput k) :
    Nonempty (BlockElimResult I) :=
  ⟨constructBlockElimination I⟩

end GorensteinSymmetry.Part23
