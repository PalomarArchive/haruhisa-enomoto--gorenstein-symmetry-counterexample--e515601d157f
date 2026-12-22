module

public import GorensteinSymmetry.Part23.Block.SchurBoundary

/-! # The Schur complement on the extra summands

The chain contribution vanishes. The two side slots give the negative of
the two side blocks, and the packed slots give the remaining rank-one terms.
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

private lemma bL_ne_bR : I.coords.bLIdx ≠ I.coords.bRIdx :=
  I.coord_ne_of_setAside (i := ⟨5, by decide⟩) (j := ⟨6, by decide⟩) (by decide)
private lemma bL_ne_dIdx (d : Fin 16) : I.coords.bLIdx ≠ I.coords.dIdx d :=
  I.coords.setAside_ne_dIdx ⟨5, by decide⟩ d
private lemma bR_ne_dIdx (d : Fin 16) : I.coords.bRIdx ≠ I.coords.dIdx d :=
  I.coords.setAside_ne_dIdx ⟨6, by decide⟩ d

private lemma PInv_R_off_chain (σ : (CommonSpec I.m I.BFinal).Idx)
    (y : (HPlusSpec I.BFinal).Idx) (h : ¬ I.chainCoord σ.2.2.2) :
    (I.PInvMat.mul I.RMat).entry σ y = I.RMat.entry (I.invPerm σ) y := by
  have hσ : ∀ τ, I.PInvMat.entry σ τ = I.PInvolutionMat.entry σ τ :=
    fun τ ↦ I.PInvMat_entry_outside_five σ τ (.inl (by simpa only [chainCoord, not_or] using h))
  rw [ProjMat.mul_entry, Fintype.sum_eq_single (I.invPerm σ)]
  · rw [hσ]
    simp only [PInvolutionMat, ↓reduceIte]
    have hab := I.invPerm_ab σ
    simpa [hab.1, hab.2] using I.RMat.corner_left (I.invPerm σ) y
  · intro τ hτ
    simp [hσ, PInvolutionMat, hτ]

/-- At a slot outside the chains the two vertex sums have just one term:
the b vertex from the left and the c vertex from the right. -/
private lemma side_product (u v : Fin I.BFinal) (b c : NonP)
    (w w' : Fin I.BFinal) (z z' : CoordIndex I.m) (hz : ¬ I.chainCoord z)
    (he : ∀ a b', I.invPerm (w, a, b', z) = (w', a, b', z')) :
    (∑ a : Vertex, ∑ b' : Vertex, I.LMat.entry (u, b) (w, a, b', z) *
      (I.PInvMat.mul I.RMat).entry (w, a, b', z) (v, c)) =
    (I.subst.F (I.lMat u w) (pPos I.m Vertex.p) (I.coords.physPos c.1 z) * I.idemp.e c.1) ⊗ₜ[k]
      MulOpposite.op (I.subst.F (I.rMat w' v) (pPos I.m Vertex.p) (I.coords.physPos b.1 z') *
        I.idemp.e b.1) := by
  have pr (a b' : Vertex) := (I.PInv_R_off_chain (w, a, b', z) (v, c) hz).trans
    (congrArg (fun t ↦ I.RMat.entry t (v, c)) (he a b'))
  simp_rw [pr]
  simp only [LMat, RMat, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_zero, Algebra.TensorProduct.tmul_mul_tmul, MulOpposite.op_mul]

private lemma sum_sides (f : CoordIndex I.m → EnvAlg k I.A)
    (hf : ∀ z, z ≠ I.coords.bLIdx → z ≠ I.coords.bRIdx → (∀ d, z ≠ I.coords.dIdx d) → f z = 0) :
    ∑ z, f z = f I.coords.bLIdx + f I.coords.bRIdx + ∑ d, f (I.coords.dIdx d) := by
  have h (z : CoordIndex I.m) : f z =
      (if z = I.coords.bLIdx then f I.coords.bLIdx else 0) +
      (if z = I.coords.bRIdx then f I.coords.bRIdx else 0) +
      ∑ d, if z = I.coords.dIdx d then f (I.coords.dIdx d) else 0 := by
    by_cases hl : z = I.coords.bLIdx
    · subst z; simp [I.bL_ne_bR, I.bL_ne_dIdx]
    by_cases hr : z = I.coords.bRIdx
    · subst z; simp [hl, I.bR_ne_dIdx]
    by_cases hd : ∃ d, z = I.coords.dIdx d
    · obtain ⟨d, rfl⟩ := hd
      simp [hl, hr, I.coords.dIdx_inj.eq_iff]
    · push Not at hd
      simp [hl, hr, hd, hf _ hl hr hd]
  rw [Finset.sum_congr rfl (fun z _ ↦ h z)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp

private lemma sum_by_coord (f : (CommonSpec I.m I.BFinal).Idx → EnvAlg k I.A) :
    ∑ c, f c = ∑ z, ∑ w, ∑ a, ∑ b, f (w,a,b,z) := by
  simp only [Fintype.sum_prod_type]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext
    rw [Finset.sum_comm]
    arg 2; ext
    rw [Finset.sum_comm]

/-- Schur identity 1: `L * P⁻¹ * R = - D₊`. -/
lemma schur_DPlus :
    I.LMat.mul (I.PInvMat.mul I.RMat) = -I.DPlusMat := by
  ext ⟨u, b⟩ ⟨v, c⟩
  change (∑ c₁ : (CommonSpec I.m I.BFinal).Idx,
      I.LMat.entry (u, b) c₁ * (I.PInvMat.mul I.RMat).entry c₁ (v, c)) =
    -I.DPlusMat.entry (u, b) (v, c)
  rw [I.sum_by_coord]
  let term (z : CoordIndex I.m) : EnvAlg k I.A :=
    ∑ w : Fin I.BFinal, ∑ a : Vertex, ∑ b' : Vertex,
      I.LMat.entry (u, b) (w, a, b', z) * (I.PInvMat.mul I.RMat).entry (w, a, b', z) (v, c)
  change (∑ z, term z) = _
  have hL : ¬ I.chainCoord I.coords.bLIdx := fun h ↦ (chainCoord.disjoint I h).1 rfl
  have hR : ¬ I.chainCoord I.coords.bRIdx := fun h ↦ (chainCoord.disjoint I h).2.1 rfl
  have hsL := I.coord_ne_of_setAside (i := 5) (j := 3) (by decide)
  have hsR := I.coord_ne_of_setAside (i := 6) (j := 4) (by decide)
  have hl₁ : I.coords.bLIdx ≠ I.coords.sLIdx := hsL
  have hl₂ : I.coords.bLIdx ≠ I.coords.sRIdx := I.coord_ne_of_setAside (i := 5) (j := 4) (by decide)
  have hr₁ : I.coords.bRIdx ≠ I.coords.sLIdx := I.coord_ne_of_setAside (i := 6) (j := 3) (by decide)
  have hr₂ : I.coords.bRIdx ≠ I.coords.sRIdx := hsR
  have ht_bL : term I.coords.bLIdx = -I.LBlockMat.entry (u,b) (v,c) := by
    dsimp only [term]
    simp_rw [fun w ↦ I.side_product u v b c w w _ I.coords.bLIdx hL
      (fun a b' ↦ I.invPerm_setAside w a b' 5)]
    simp [I.F_lMat_physPos_p, I.F_rMat_physPos_p, I.bL_ne_bR, I.bL_ne_dIdx, hl₁, hl₂,
      _root_.mul_assoc, LBlockMat, tensorBlock,
      ite_mul, apply_ite MulOpposite.op, TensorProduct.tmul_ite, TensorProduct.tmul_neg]
  have ht_bR : term I.coords.bRIdx = -I.RBlockMat.entry (u,b) (v,c) := by
    dsimp only [term]
    simp_rw [fun w ↦ I.side_product u v b c w w _ I.coords.bRIdx hR
      (fun a b' ↦ I.invPerm_setAside w a b' 6)]
    simp [I.F_lMat_physPos_p, I.F_rMat_physPos_p, I.bL_ne_bR.symm, I.bR_ne_dIdx, hr₁, hr₂,
      _root_.mul_assoc, RBlockMat, tensorBlock,
      ite_mul, TensorProduct.ite_tmul, TensorProduct.neg_tmul]
  have ht_d : ∀ d : Fin 16, term (I.coords.dIdx d) =
      -∑ w : Fin I.BFinal,
        (I.rankPairMat (I.packed (w,d))).entry (u, b) (v, c) := by
    intro d
    dsimp only [term]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hd : ¬ I.chainCoord (I.coords.dIdx d) := fun h ↦ (chainCoord.disjoint I h).2.2 d rfl
    rw [I.side_product u v b c w (I.swapD (w,d)).1 _ (I.coords.dIdx (I.swapD (w,d)).2) hd
      (fun a b' ↦ I.invPerm_dIdx w a b' d)]
    have hs₁ (i : Fin 16) : I.coords.dIdx i ≠ I.coords.sLIdx := (I.coords.setAside_ne_dIdx 3 i).symm
    have hs₂ (i : Fin 16) : I.coords.dIdx i ≠ I.coords.sRIdx := (I.coords.setAside_ne_dIdx 4 i).symm
    have hbl (i : Fin 16) := (I.bL_ne_dIdx i).symm
    have hbr (i : Fin 16) := (I.bR_ne_dIdx i).symm
    have hi : I.swapD ((I.swapD (w, d)).1, (I.swapD (w, d)).2) = (w,d) := I.swapD_involutive (w,d)
    simp [I.F_lMat_physPos_p, I.F_rMat_physPos_p, hbl, hbr, hs₁, hs₂,
      I.coords.dIdx_inj.eq_iff, hi, _root_.mul_assoc, rankPairMat, tensorBlock, αFactor, βFactor, TensorProduct.neg_tmul]
  have ht_other : ∀ z : CoordIndex I.m,
      z ≠ I.coords.bLIdx → z ≠ I.coords.bRIdx → (∀ d : Fin 16, z ≠ I.coords.dIdx d) →
      term z = 0 := by
    intro z h1 h2 h3
    dsimp only [term]
    apply Finset.sum_eq_zero; intro w _
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    by_cases hsL : z = I.coords.sLIdx
    · subst hsL; rw [I.PInvMat_mul_RMat_sL_zero, mul_zero]
    · simp [LMat, I.F_lMat_physPos_p, h1, h2, h3, hsL]
  have hsumD : (∑ d, term (I.coords.dIdx d)) =
      -(I.diagEEMat + I.CMat).entry (u, b) (v, c) := by
    rw [← I.sum_packed_rankPairMat, ProjMat.sum_entry, Fintype.sum_prod_type_right]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ht_d d
  rw [I.sum_sides _ ht_other, hsumD, ht_bL, ht_bR]
  unfold DPlusMat
  change (-I.LBlockMat.entry (u, b) (v, c) + -I.RBlockMat.entry (u, b) (v, c)) +
      (-(I.diagEEMat.entry (u, b) (v, c) + I.CMat.entry (u, b) (v, c))) =
    -(I.diagEEMat.entry (u, b) (v, c) + I.CMat.entry (u, b) (v, c) +
      I.LBlockMat.entry (u, b) (v, c) + I.RBlockMat.entry (u, b) (v, c))
  abel

end BlockElimInput

end GorensteinSymmetry.Part23
