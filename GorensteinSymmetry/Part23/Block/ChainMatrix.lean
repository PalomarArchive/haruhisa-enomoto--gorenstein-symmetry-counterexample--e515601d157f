module

public import GorensteinSymmetry.Part23.Block.Units
public import GorensteinSymmetry.Part23.Block.ChainSteps

/-! # The matrix supported on a list of disjoint chains
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Predicate characterizing the source block `Block_A ∪ Block_sL` in `CommonSpec I.m B`. -/
def isSourcePos (u : ℕ) (y : CoordIndex I.m) : Prop :=
  (u < I.nA ∧ (y = SpecialCoords.tIdx ∨ y = I.coords.exchIdx)) ∨
  (I.nA ≤ u ∧ u < I.nA + I.nB ∧ y = I.coords.sLIdx)

/-- Predicate characterizing the target block `Block_B ∪ Block_sR` in `CommonSpec I.m B`. -/
def isTargetPos (v : ℕ) (y : CoordIndex I.m) : Prop :=
  (I.nA ≤ v ∧ v < I.nA + I.nB ∧ (y = SpecialCoords.tIdx ∨ y = I.coords.exchIdx)) ∨
  (v < I.nA ∧ y = I.coords.sRIdx)

lemma isSourcePos_lt (u : ℕ) (y : CoordIndex I.m) (h : I.isSourcePos u y) : u < I.nA + I.nB := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega

lemma isTargetPos_lt (v : ℕ) (y : CoordIndex I.m) (h : I.isTargetPos v y) : v < I.nA + I.nB := by
  rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ <;> omega

lemma not_isSourcePos_and_isTargetPos (u : ℕ) (y : CoordIndex I.m) :
    ¬(I.isSourcePos u y ∧ I.isTargetPos u y) := by
  rintro ⟨hs, ht⟩
  rcases hs with ⟨huA, hy⟩ | ⟨huA, _, hy⟩ <;> rcases ht with ⟨huA', _, hy'⟩ | ⟨huA', hy'⟩
  · omega
  · rcases hy with rfl | rfl
    · have := I.coords.setAside_inj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨4, by decide⟩) hy'
      exact absurd this (by decide)
    · have := I.coords.setAside_inj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨4, by decide⟩) hy'
      exact absurd this (by decide)
  · rcases hy' with rfl | rfl
    · have := I.coords.setAside_inj (a₁ := ⟨3, by decide⟩) (a₂ := ⟨0, by decide⟩) hy.symm
      exact absurd this (by decide)
    · have := I.coords.setAside_inj (a₁ := ⟨3, by decide⟩) (a₂ := ⟨1, by decide⟩) hy.symm
      exact absurd this (by decide)
  · omega

/-- A list of `ChainSpec`s is valid if every chain starts in `isSourcePos` and ends in `isTargetPos`. -/
def ValidChains (chains : List I.ChainSpec) : Prop :=
  ∀ ch ∈ chains, I.isSourcePos ch.uSrc ch.ySrc ∧ I.isTargetPos ch.vTgt ch.yTgt

/-- Global index of intermediate nodes across all chains. -/
abbrev InterIdx (chains : List I.ChainSpec) : Type :=
  Σ idx : Fin chains.length, Fin ((I.chainSteps (chains[idx.val])).length - 1)

/-- Number of fresh intermediate copies needed for `chains`. -/
def nInter (chains : List I.ChainSpec) : ℕ := Fintype.card (I.InterIdx chains)

/-- Bijection numbering intermediate nodes `0 .. nInter - 1`. -/
def eInter (chains : List I.ChainSpec) : I.InterIdx chains ≃ Fin (I.nInter chains) :=
  Fintype.equivFin _

/-- Global index of edges across all chains. -/
abbrev EdgeIdx (chains : List I.ChainSpec) : Type :=
  Σ idx : Fin chains.length, Fin (I.chainSteps (chains[idx.val])).length

/-- Total number of rank-1 terms in `Δ`. -/
def nDelta (chains : List I.ChainSpec) : ℕ := Fintype.card (I.EdgeIdx chains)

/-- Maximum chain length in `chains`. -/
def maxChainLen (chains : List I.ChainSpec) : ℕ :=
  Finset.univ.sup fun i : Fin chains.length ↦ (I.chainSteps chains[i.val]).length

lemma len_le_maxChainLen (chains : List I.ChainSpec) (idx : Fin chains.length) :
    (I.chainSteps chains[idx.val]).length ≤ I.maxChainLen chains :=
  Finset.le_sup (f := fun i : Fin chains.length ↦ (I.chainSteps chains[i.val]).length)
    (Finset.mem_univ idx)

/-- Intermediate copy number `nA + nB + eInter(idx, r)` inside `Fin B`. -/
def interCopy (chains : List I.ChainSpec) (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B)
    (idx : Fin chains.length) (r : Fin ((I.chainSteps (chains[idx.val])).length - 1)) : Fin B :=
  ⟨I.nA + I.nB + (I.eInter chains ⟨idx, r⟩).val,
    by have := (I.eInter chains ⟨idx, r⟩).isLt; omega⟩

/-- Start copy of edge `e = ⟨idx, step⟩` in `Fin B`. -/
def edgeStartCopy (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) (e : I.EdgeIdx chains) : Fin B :=
  if h : e.2.val = 0 then
    ⟨(chains[e.1.val]).uSrc, by
      have hv := (hvalid _ (List.getElem_mem e.1.isLt)).1
      have := I.isSourcePos_lt _ _ hv
      omega⟩
  else
    I.interCopy chains B hB e.1 ⟨e.2.val - 1, by omega⟩

/-- End copy of edge `e = ⟨idx, step⟩` in `Fin B`. -/
def edgeEndCopy (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) (e : I.EdgeIdx chains) : Fin B :=
  if h : e.2.val + 1 = (I.chainSteps (chains[e.1.val])).length then
    ⟨(chains[e.1.val]).vTgt, by
      have hv := (hvalid _ (List.getElem_mem e.1.isLt)).2
      have := I.isTargetPos_lt _ _ hv
      omega⟩
  else
    I.interCopy chains B hB e.1 ⟨e.2.val, by omega⟩

/-- The `StepSpec` of edge `e = ⟨idx, step⟩`. -/
def edgeStep (chains : List I.ChainSpec) (e : I.EdgeIdx chains) : I.StepSpec :=
  (I.chainSteps (chains[e.1.val]))[e.2.val]

/-- The finite correction matrix `Δ : W₊(B) → H₊(B)` built from `chains`. -/
def deltaMat (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) :
    ProjMat I.idemp (WPlusSpec B) (HPlusSpec B) :=
  ∑ e : I.EdgeIdx chains,
    I.rankOneAt B (I.edgeStartCopy chains hvalid B hB e) (I.edgeEndCopy chains hvalid B hB e)
      (I.edgeStep chains e).γ (I.edgeStep chains e).δ
      (I.allowedSpan_corner (I.edgeStep chains e).hγ_mem).1
      (I.allowedSpan_corner (I.edgeStep chains e).hδ_mem).1

/-- Full common index `(copy, a, b, y)` for node `r` (`0 ≤ r ≤ len`) of chain `idx`. -/
def chainFullNode (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B)
    (idx : Fin chains.length) (r : ℕ) : (CommonSpec I.m B).Idx :=
  let copy : Fin B :=
    if h0 : r = 0 then
      ⟨(chains[idx.val]).uSrc,
        by have := I.isSourcePos_lt _ _ (hvalid _ (List.getElem_mem idx.isLt)).1; omega⟩
    else if hlt : r < (I.chainSteps (chains[idx.val])).length then
      I.interCopy chains B hB idx ⟨r - 1, by omega⟩
    else
      ⟨(chains[idx.val]).vTgt,
        by have := I.isTargetPos_lt _ _ (hvalid _ (List.getElem_mem idx.isLt)).2; omega⟩
  (copy, I.chainNode (chains[idx.val]) r)

lemma chainFullNode_eq_edgeStart (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) (e : I.EdgeIdx chains) :
    (I.edgeStartCopy chains hvalid B hB e,
      ((I.edgeStep chains e).aSrc, (I.edgeStep chains e).bSrc, (I.edgeStep chains e).ySrc)) =
    I.chainFullNode chains hvalid B hB e.1 e.2.val := by
  have hst := (I.chainSteps_src_tgt (chains[e.1.val]) e.2.val e.2.isLt).1
  refine Prod.ext ?_ hst
  unfold edgeStartCopy chainFullNode
  by_cases h0 : e.2.val = 0
  · simp [h0]
  · simp [h0, e.2.isLt]

lemma chainFullNode_eq_edgeEnd (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) (e : I.EdgeIdx chains) :
    (I.edgeEndCopy chains hvalid B hB e,
      ((I.edgeStep chains e).aTgt, (I.edgeStep chains e).bTgt, (I.edgeStep chains e).yTgt)) =
    I.chainFullNode chains hvalid B hB e.1 (e.2.val + 1) := by
  have hst := (I.chainSteps_src_tgt (chains[e.1.val]) e.2.val e.2.isLt).2
  refine Prod.ext ?_ hst
  unfold edgeEndCopy chainFullNode
  by_cases hlast : e.2.val + 1 = (I.chainSteps (chains[e.1.val])).length
  · have hge2 := I.chainSteps_length_ge_two (chains[e.1.val])
    have hne : (I.chainSteps (chains[e.1.val])).length ≠ 0 := by omega
    simp [hlast, hne]
  · have hlt : e.2.val + 1 < (I.chainSteps (chains[e.1.val])).length := by omega
    simp [hlast, hlt]

/-- The common-to-common block `N = Γ_common(Δ)` in `ProjMat I.idemp (CommonSpec I.m B) (CommonSpec I.m B)`. -/
def deltaCommonMat (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) :
    ProjMat I.idemp (CommonSpec I.m B) (CommonSpec I.m B) where
  entry c₁ c₂ :=
    ∑ e : I.EdgeIdx chains,
      if c₁ = I.chainFullNode chains hvalid B hB e.1 e.2.val ∧
          c₂ = I.chainFullNode chains hvalid B hB e.1 (e.2.val + 1)
      then (I.edgeStep chains e).val else 0
  corner c₁ c₂ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have hs := (I.chainSteps_src_tgt (chains[e.1.val]) e.2.val e.2.isLt).1
      have ht := (I.chainSteps_src_tgt (chains[e.1.val]) e.2.val e.2.isLt).2
      have hv := (I.edgeStep chains e).hgamma_common (I.edgeStep chains e).aSrc
        (I.edgeStep chains e).bSrc (I.edgeStep chains e).aTgt (I.edgeStep chains e).bTgt
        (I.edgeStep chains e).ySrc (I.edgeStep chains e).yTgt
      simp only [and_self, ↓reduceIte] at hv
      have hc := I.subst.gammaEnv_corner
        ((I.edgeStep chains e).γ ⊗ₜ[k] MulOpposite.op (I.edgeStep chains e).δ)
        (pPos I.m (I.edgeStep chains e).aSrc,
          I.coords.physPos (I.edgeStep chains e).bSrc (I.edgeStep chains e).ySrc)
        (I.coords.physPos (I.edgeStep chains e).aTgt (I.edgeStep chains e).yTgt,
          pPos I.m (I.edgeStep chains e).bTgt)
      simp only [I.subst.gammaEnv_tmul, SpecialCoords.physPos_label] at hc
      change I.idemp.ePair (I.edgeStep chains e).aSrc (I.edgeStep chains e).bSrc *
          (I.subst.F (I.edgeStep chains e).γ (pPos I.m (I.edgeStep chains e).aSrc)
              (I.coords.physPos (I.edgeStep chains e).aTgt (I.edgeStep chains e).yTgt) ⊗ₜ[k]
            MulOpposite.op (I.subst.F (I.edgeStep chains e).δ (pPos I.m (I.edgeStep chains e).bTgt)
              (I.coords.physPos (I.edgeStep chains e).bSrc (I.edgeStep chains e).ySrc))) *
          I.idemp.ePair (I.edgeStep chains e).aTgt (I.edgeStep chains e).bTgt = _ at hc
      rw [hv] at hc
      have hsrc1 : (I.chainFullNode chains hvalid B hB e.1 e.2.val).2.1 = (I.edgeStep chains e).aSrc :=
        (congrArg Prod.fst hs).symm
      have hsrc2 : (I.chainFullNode chains hvalid B hB e.1 e.2.val).2.2.1 = (I.edgeStep chains e).bSrc :=
        (congrArg (fun p ↦ p.2.1) hs).symm
      have htgt1 : (I.chainFullNode chains hvalid B hB e.1 (e.2.val + 1)).2.1 = (I.edgeStep chains e).aTgt :=
        (congrArg Prod.fst ht).symm
      have htgt2 : (I.chainFullNode chains hvalid B hB e.1 (e.2.val + 1)).2.2.1 = (I.edgeStep chains e).bTgt :=
        (congrArg (fun p ↦ p.2.1) ht).symm
      simpa [CommonSpec, hsrc1, hsrc2, htgt1, htgt2] using hc
    · simp

lemma gamma_deltaMat_common (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) (c₁ c₂ : (CommonSpec I.m B).Idx) :
    (I.subst.gammaMat (I.deltaMat chains hvalid B hB)).entry
        ((I.splitGammaWPlus B).symm (.inr (.inl c₁)))
        ((I.splitGammaHPlus B).symm (.inr (.inl c₂))) =
      (I.deltaCommonMat chains hvalid B hB).entry c₁ c₂ := by
  rcases c₁ with ⟨u, a, b, y⟩
  rcases c₂ with ⟨v, c, d, z⟩
  simp only [MatrixSubst.gammaMat, deltaMat, ProjMat.sum_entry, map_sum, Matrix.sum_apply,
    deltaCommonMat]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 := I.gammaMat_rankOneAt B (I.edgeStartCopy chains hvalid B hB e)
    (I.edgeEndCopy chains hvalid B hB e) (I.edgeStep chains e).γ (I.edgeStep chains e).δ
    (I.allowedSpan_corner (I.edgeStep chains e).hγ_mem).1
    (I.allowedSpan_corner (I.edgeStep chains e).hδ_mem).1
    ((I.splitGammaWPlus B).symm (.inr (.inl (u, a, b, y))))
    ((I.splitGammaHPlus B).symm (.inr (.inl (v, c, d, z))))
  change (I.subst.gammaMat _).entry _ _ = _
  rw [h1, I.splitGammaWPlus_symm_coord_common, I.splitGammaHPlus_symm_coord_common]
  rw [(I.edgeStep chains e).hgamma_common]
  have hu : ((I.splitGammaWPlus B).symm (.inr (.inl (u, a, b, y)))).1.1 = u := rfl
  have hv : ((I.splitGammaHPlus B).symm (.inr (.inl (v, c, d, z)))).1.1 = v := rfl
  rw [hu, hv, ← I.chainFullNode_eq_edgeStart chains hvalid B hB e,
    ← I.chainFullNode_eq_edgeEnd chains hvalid B hB e]
  by_cases h : (u, a, b, y) = (I.edgeStartCopy chains hvalid B hB e,
      ((I.edgeStep chains e).aSrc, (I.edgeStep chains e).bSrc, (I.edgeStep chains e).ySrc)) ∧
      (v, c, d, z) = (I.edgeEndCopy chains hvalid B hB e,
      ((I.edgeStep chains e).aTgt, (I.edgeStep chains e).bTgt, (I.edgeStep chains e).yTgt))
  · rcases h with ⟨hL, hR⟩
    have h1' : u = I.edgeStartCopy chains hvalid B hB e ∧ v = I.edgeEndCopy chains hvalid B hB e :=
      ⟨congrArg Prod.fst hL, congrArg Prod.fst hR⟩
    have h2' : (a, b, y) = ((I.edgeStep chains e).aSrc, (I.edgeStep chains e).bSrc,
          (I.edgeStep chains e).ySrc) ∧
        (c, d, z) = ((I.edgeStep chains e).aTgt, (I.edgeStep chains e).bTgt,
          (I.edgeStep chains e).yTgt) :=
      ⟨congrArg Prod.snd hL, congrArg Prod.snd hR⟩
    simp [h1', h2']
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    split_ifs with h1' h2'
    · exfalso; exact h ⟨Prod.ext h1'.1 h2'.1, Prod.ext h1'.2 h2'.2⟩
    · rfl
    · rfl

lemma gamma_deltaMat_nonCommon_row (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B)
    (x : ((WPlusSpec B).gamma I.m).Idx) (y : ((HPlusSpec B).gamma I.m).Idx)
    (hx : ∃ (b : Vertex) (hb : b ≠ Vertex.p), (MatrixSubst.gammaCoord x).2 = I.coords.extraPos b hb) :
    (I.subst.gammaMat (I.deltaMat chains hvalid B hB)).entry x y = 0 := by
  rcases hx with ⟨b, hb, hxb⟩
  simp only [MatrixSubst.gammaMat, deltaMat, ProjMat.sum_entry, map_sum, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  have h1 := I.gammaMat_rankOneAt B (I.edgeStartCopy chains hvalid B hB e)
    (I.edgeEndCopy chains hvalid B hB e) (I.edgeStep chains e).γ (I.edgeStep chains e).δ
    (I.allowedSpan_corner (I.edgeStep chains e).hγ_mem).1
    (I.allowedSpan_corner (I.edgeStep chains e).hδ_mem).1 x y
  change (I.subst.gammaMat _).entry x y = 0
  rw [h1, hxb]
  have hy2 : (MatrixSubst.gammaCoord y).2 = pPos I.m y.2.2.1 := by
    have hβ := coordIdx_p_eq y.2.2.2.2
    simp [MatrixSubst.gammaCoord, pPos, hβ]
  rw [hy2, (I.edgeStep chains e).hgamma_extra_right]
  simp

lemma gamma_deltaMat_nonCommon_col (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B)
    (x : ((WPlusSpec B).gamma I.m).Idx) (y : ((HPlusSpec B).gamma I.m).Idx)
    (hy : ∃ (c : Vertex) (hc : c ≠ Vertex.p), (MatrixSubst.gammaCoord y).1 = I.coords.extraPos c hc) :
    (I.subst.gammaMat (I.deltaMat chains hvalid B hB)).entry x y = 0 := by
  rcases hy with ⟨c, hc, hyc⟩
  simp only [MatrixSubst.gammaMat, deltaMat, ProjMat.sum_entry, map_sum, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  have h1 := I.gammaMat_rankOneAt B (I.edgeStartCopy chains hvalid B hB e)
    (I.edgeEndCopy chains hvalid B hB e) (I.edgeStep chains e).γ (I.edgeStep chains e).δ
    (I.allowedSpan_corner (I.edgeStep chains e).hγ_mem).1
    (I.allowedSpan_corner (I.edgeStep chains e).hδ_mem).1 x y
  change (I.subst.gammaMat _).entry x y = 0
  rw [h1, hyc]
  have hx1 : (MatrixSubst.gammaCoord x).1 = pPos I.m x.2.1 := by
    have hα := coordIdx_p_eq x.2.2.2.1
    simp [MatrixSubst.gammaCoord, pPos, hα]
  rw [hx1, (I.edgeStep chains e).hgamma_extra_left]
  simp

end BlockElimInput

end GorensteinSymmetry.Part23
