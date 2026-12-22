module

public import GorensteinSymmetry.Part23.Block.SideBlocks

/-! # The inverse on the chain coordinates

On the five coordinates reserved for the chains, L and R only use the
two endpoints sL and sR. There is no prescribed entry from sL to sR.
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

lemma coord_ne_of_setAside {i j : Fin 7} (hij : i ≠ j) :
    I.coords.setAside i ≠ I.coords.setAside j :=
  fun h ↦ hij (I.coords.setAside_inj h)


/-- Only these five coordinates participate in the chains. On the complement
the inverse just permutes the copies and labels. -/
def chainCoord (z : CoordIndex I.m) : Prop :=
  z = SpecialCoords.tIdx ∨ z = I.coords.exchIdx ∨ z = I.coords.xIdx ∨
    z = I.coords.sLIdx ∨ z = I.coords.sRIdx

lemma chainCoord.disjoint {z : CoordIndex I.m} (hz : I.chainCoord z) :
    z ≠ I.coords.bLIdx ∧ z ≠ I.coords.bRIdx ∧ ∀ d, z ≠ I.coords.dIdx d := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : Fin 7, i.val < 5 ∧ z = I.coords.setAside i := by
    rcases hz with h|h|h|h|h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
  exact ⟨I.coord_ne_of_setAside (j := 5) (by omega),
    I.coord_ne_of_setAside (j := 6) (by omega), I.coords.setAside_ne_dIdx i⟩

/-- The inverse cannot connect the chains to the other coordinates. -/
lemma PInv_chainCoord (σ τ : (CommonSpec I.m I.BFinal).Idx)
    (h : I.PInvMat.entry σ τ ≠ 0) : I.chainCoord σ.2.2.2 ↔ I.chainCoord τ.2.2.2 := by
  by_cases hboth : I.chainCoord σ.2.2.2 ∧ I.chainCoord τ.2.2.2
  · exact iff_of_true hboth.1 hboth.2
  rw [I.PInvMat_entry_outside_five] at h
  · have e : τ = I.invPerm σ := by
      by_contra ne
      simp [PInvolutionMat, ne] at h
    constructor
    · intro hσ
      rwa [e, I.invPerm_eq_self_of_five _ hσ]
    · intro hτ
      have h' := I.invPerm_eq_self_of_five _ hτ
      rw [e, I.invPerm_involutive] at h'
      rwa [h', ← e]
  · simpa only [chainCoord, not_and_or, not_or] using hboth

/-- Off the source and target blocks and away from interior nodes, the
corresponding row or column of the geometric series is that of the identity. -/
lemma PInv_off_blocks (σ τ : (CommonSpec I.m I.BFinal).Idx)
    (hne : τ ≠ I.invPerm σ)
    (h : (¬I.isSourcePos σ.1.val σ.2.2.2) ∧ σ.2.2.2 ≠ I.coords.xIdx ∨
         (¬I.isTargetPos τ.1.val τ.2.2.2) ∧ τ.2.2.2 ≠ I.coords.xIdx) :
    I.PInvMat.entry σ τ = 0 := by
  have hid : I.deltaNeumannFinal.entry σ τ = (ProjMat.id (E := I.idemp) _).entry σ τ := by
    rcases h with ⟨hs,hx⟩|⟨ht,hx⟩
    · exact I.deltaNeumannFinal_row_id_of_row_zero σ
        (I.deltaCommonFinal_row_zero_of_not_source_not_x σ hs hx) τ
    · exact I.deltaNeumannFinal_col_id_of_col_zero τ
        (I.deltaCommonFinal_col_zero_of_not_target_not_x τ ht hx) σ
  change I.PInvolutionMat.entry σ τ + (I.deltaNeumannFinal.entry σ τ +
    -(ProjMat.id (E := I.idemp) _).entry σ τ) = 0
  simp [hid, PInvolutionMat, hne]

/-- Restricted to the chains, L is the inclusion at sL. -/
lemma L_PInv (x : (WPlusSpec I.BFinal).Idx) (τ : (CommonSpec I.m I.BFinal).Idx)
    (hτ : I.chainCoord τ.2.2.2) :
    (I.LMat.mul I.PInvMat).entry x τ =
      I.PInvMat.entry (x.1, Vertex.p, x.2.1, I.coords.sLIdx) τ := by
  let σ : (CommonSpec I.m I.BFinal).Idx := (x.1, Vertex.p, x.2.1, I.coords.sLIdx)
  have hl (c : (CommonSpec I.m I.BFinal).Idx) (hc : I.chainCoord c.2.2.2) :
      I.LMat.entry x c = if c = σ then I.idemp.ePair Vertex.p x.2.1 else 0 := by
    rcases c with ⟨w,a,b,z⟩
    change I.chainCoord z at hc
    obtain ⟨hl, hr, hd⟩ := chainCoord.disjoint I hc
    by_cases ha : a = Vertex.p
    · subst a
      simp [LMat, I.F_lMat_physPos_p, hl, hr, hd, σ, VertexIdempotents.ePair, Prod.mk.injEq, ite_and, eq_comm (a := x.1)]
      split_ifs <;> simp_all
    · simp [LMat, I.F_lMat_physPos_p, hl, hr, hd, σ, ha, I.idemp.e_mul_of_ne (Ne.symm ha)]
  rw [ProjMat.mul_entry, Fintype.sum_eq_single σ]
  · rw [hl _ (.inr (.inr (.inr (.inl rfl)))), ite_eq_left rfl]
    exact I.PInvMat.corner_left σ τ
  · intro c hne
    by_cases h : I.PInvMat.entry c τ = 0
    · rw [h, mul_zero]
    rw [hl _ ((I.PInv_chainCoord _ _ h).mpr hτ), ite_eq_right hne, zero_mul]

/-- Restricted to the chains, R is the projection at sR. -/
lemma PInv_R (σ : (CommonSpec I.m I.BFinal).Idx) (y : (HPlusSpec I.BFinal).Idx)
    (hσ : I.chainCoord σ.2.2.2) :
    (I.PInvMat.mul I.RMat).entry σ y =
      I.PInvMat.entry σ (y.1, y.2.1, Vertex.p, I.coords.sRIdx) := by
  let τ : (CommonSpec I.m I.BFinal).Idx := (y.1, y.2.1, Vertex.p, I.coords.sRIdx)
  have hr (c : (CommonSpec I.m I.BFinal).Idx) (hc : I.chainCoord c.2.2.2) :
      I.RMat.entry c y = if c = τ then I.idemp.ePair y.2.1 Vertex.p else 0 := by
    rcases c with ⟨w,a,b,z⟩
    change I.chainCoord z at hc
    obtain ⟨hl, hr, hd⟩ := chainCoord.disjoint I hc
    by_cases hb : b = Vertex.p
    · subst b
      simp [RMat, I.F_rMat_physPos_p, hl, hr, hd, τ, VertexIdempotents.ePair, Prod.mk.injEq, ite_and]
      split_ifs <;> simp_all
    · simp [RMat, I.F_rMat_physPos_p, hl, hr, hd, τ, hb, I.idemp.e_mul_of_ne (Ne.symm hb)]
  rw [ProjMat.mul_entry, Fintype.sum_eq_single τ]
  · rw [hr _ (.inr (.inr (.inr (.inr rfl)))), ite_eq_left rfl]
    exact I.PInvMat.corner_right σ τ
  · intro c hne
    by_cases h : I.PInvMat.entry σ c = 0
    · rw [h, zero_mul]
    rw [hr _ ((I.PInv_chainCoord _ _ h).mp hσ), ite_eq_right hne, mul_zero]

lemma PInvMat_mul_RMat_sL_zero (w : Fin I.BFinal) (a' b' : Vertex) (y : (HPlusSpec I.BFinal).Idx) :
    (I.PInvMat.mul I.RMat).entry (w, a', b', I.coords.sLIdx) y = 0 := by
  let σ : (CommonSpec I.m I.BFinal).Idx := (w, a', b', I.coords.sLIdx)
  let τ : (CommonSpec I.m I.BFinal).Idx := (y.1, y.2.1, Vertex.p, I.coords.sRIdx)
  have hc : I.chainCoord σ.2.2.2 := .inr (.inr (.inr (.inl rfl)))
  rw [I.PInv_R σ y hc]
  by_cases h : I.isSourcePos σ.1.val σ.2.2.2 ∧ I.isTargetPos τ.1.val τ.2.2.2
  · rw [I.PInvMat_entry_src_to_tgt σ τ h.1 h.2]
    exact I.targetMat_sL_to_sR_zero _ _ rfl rfl
  apply I.PInv_off_blocks σ τ
  · rw [I.invPerm_eq_self_of_five σ hc]
    exact fun e ↦ I.coord_ne_of_setAside (i := 4) (j := 3) (by decide)
      (congrArg (fun c : (CommonSpec I.m I.BFinal).Idx ↦ c.2.2.2) e)
  rcases not_and_or.mp h with hs|ht
  · exact .inl ⟨hs, I.coord_ne_of_setAside (i := 3) (j := 2) (by decide)⟩
  · exact .inr ⟨ht, I.coord_ne_of_setAside (i := 4) (j := 2) (by decide)⟩

end BlockElimInput

end GorensteinSymmetry.Part23
