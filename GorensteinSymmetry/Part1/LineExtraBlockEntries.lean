module

public import GorensteinSymmetry.Part1.LineWordCoordinates
public import GorensteinSymmetry.Part1.LineSplitWordPaths

/-! # Reading the extra step at either end of a line-block value -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

theorem evalIntervalEntry_eq_evalPath (Z : ARep k) (J : StepInterval) (i j : Vertex)
    (hi : i = J.src) (hj : j = J.tgt) (x z : PosVec m₀) (hs : J.Supports x z)
    (p : CPath m₀ i j) (hp : HEq (J.wordPath (posToWord J z)) p) :
    Z.toCRep.evalCommonOp (substTagOp k (tagStep J)) i j x z = Z.toCRep.evalPath p := by
  subst i j
  rw [evalIntervalEntry_supported k Z J x z hs, eq_of_heq hp]

theorem extraStepValue_supports (hΦ : IsStructuralClean k X Y Φ) (t : ExtraStepTest) (i j : Vertex)
    (x z : PosVec m₀) (hn : longOp k Φ t.slot i j x z ≠ 0) : t.interval.Supports x z := by
  rw [extraStepTest_read_array k hΦ] at hn
  have h : t.Supports x z := by
    by_contra hh
    split at hn <;> try exact hn rfl
    split at hn <;> exact hn rfl
  exact (t.supports_interval x z).mp h

theorem extraStepValue_wordEntry (hΦ : IsStructuralClean k X Y Φ) (t : ExtraStepTest)
    (x z : PosVec m₀) (hs : t.interval.Supports x z) :
    longOp k Φ t.slot t.src t.tgt x z =
      readExtraStepRelation k (Φ := Φ) t (z (slotPos1 t.step), z (slotPos2 t.step)) := by
  rw [extraStepTest_read_array k hΦ, dite_eq_left rfl, dite_eq_left rfl,
    ite_eq_left ((t.supports_interval x z).mpr hs)]

/-- The extractor applies the ordinary line coefficients to a value with
the full interval's position support. -/
theorem HomOp.blockQ_wordSum (M : HomOp k X.X Y.X) (r : LineRelIdx) (i j : Vertex)
    (x z : PosVec m₀) (hz : lineBlockCond r.block x z) (hr : rowTagOfPos r.block z = r.blockCoord.2)
    (hM : ∀ y, M i j x y ≠ 0 → r.interval.Supports x y) :
    HomOp.lmul (evalTagList k Y.toCRep [tagBlockQ r.block r.blockCoord.1]) M i j x z =
      ∑ w : Fin r.interval.len → Tag m₀, (r.wordLaw w).toField k •
        M i j x (wordToPos r.interval x w) := by
  rw [evalBlockQ k, EndOp.ofUniformPosMat, HomOp.ofPosMat_lmul]
  rw [StepInterval.sum_wordToPos r.interval x _ (fun y hy ↦ by
    have h : M i j x y = 0 := by by_contra hn; exact hy (hM y hn).2
    rw [h, smul_zero])]
  apply Finset.sum_congr rfl
  intro w _
  rw [r.blockQMat_wordEntry k x _ z hz hr (fun p hp ↦ wordToPos_apply_off r.interval x w hp),
    posToWord_wordToPos]

/-- Reading the two adjacent factors after splitting off the first step. -/
theorem extraIncoming_splitEntry (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (v : InOutsideVertex)
    (x z : PosVec m₀) :
    let B := splitLater I.asMulti I.firstCut
    HomOp.lmul (evalTagList k Y.toCRep [tagStep B])
        (longOp k Φ (ExtraStepTest.incoming I.1.start v).slot) v.1 I.1.tgt x z =
      if I.1.Supports x z then
        (Y.toCRep.evalPath (wordPathTail I.1 (posToWord I.1 z))).comp
          (readExtraStepRelation k (Φ := Φ) (.incoming I.1.start v)
            (posToWord I.1 z ⟨0, I.1.hpos⟩))
      else 0 := by
  dsimp only
  let B := splitLater I.asMulti I.firstCut
  let t := ExtraStepTest.incoming I.1.start v
  let y := splitMiddlePos B z
  simp only [evalTagList_cons, evalTagList_nil, mul_one]
  have hm (j : Vertex) (u : PosVec m₀) (hn : longOp k Φ t.slot v.1 j x u ≠ 0) :
      (splitEarlier I.asMulti I.firstCut).Supports x u := by
    rw [I.firstCut_earlier]
    exact extraStepValue_supports k hΦ t v.1 j x u hn
  refine (HomOp.lmul_splitEntry k _ I.asMulti I.firstCut v.1 x z hm).trans ?_
  by_cases hs : I.1.Supports x z
  · simp only [ite_eq_left hs]
    change LinearMap.comp (Y.toCRep.evalCommonOp (substTagOp k (tagStep B)) B.src I.1.tgt y z)
      (longOp k Φ t.slot v.1 B.src x y) = _
    obtain ⟨ha, hb⟩ := (split_supports I.asMulti I.firstCut x y z).mpr ⟨hs, rfl⟩
    rw [I.firstCut_earlier] at ha
    have ht : B.src = t.tgt := I.firstLater_src
    have hbt : I.1.tgt = B.tgt := (splitLater_tgt I.asMulti I.firstCut).symm
    have hleft : Y.toCRep.evalCommonOp (substTagOp k (tagStep B)) B.src I.1.tgt y z =
        ht.symm ▸ Y.toCRep.evalPath (wordPathTail I.1 (posToWord I.1 z)) := by
      apply evalIntervalEntry_eq_evalPath k Y B _ _ rfl hbt _ _ hb
      have hh := I.firstLater_wordPath z
      have hr {i j l : Vertex} (h : i = j) (p : CPath m₀ j l) : HEq p (h.symm ▸ p : CPath m₀ i l) := by
        cases h
        exact HEq.rfl
      exact hh.trans (hr ht _)
    have hright : longOp k Φ t.slot v.1 B.src x y = ht.symm ▸
        readExtraStepRelation k (Φ := Φ) t (posToWord I.1 z ⟨0, I.1.hpos⟩) := by
      have hv := extraStepValue_wordEntry k hΦ t x y ha
      change _ = readExtraStepRelation k (Φ := Φ) t (y (slotPos1 I.1.start), y (slotPos2 I.1.start)) at hv
      rw [I.firstEntryTag z] at hv
      have hcast {j₁ j₂ : Vertex} (h : j₁ = j₂) (M : (j : Vertex) → X.X v.1 →ₗ[k] Y.X j)
          (N : X.X v.1 →ₗ[k] Y.X j₂) (hN : M j₂ = N) : M j₁ = h.symm ▸ N := by
        cases h
        exact hN
      exact hcast ht (fun j ↦ longOp k Φ t.slot v.1 j x y) _ hv
    rw [hleft, hright]
    have hcomp {j₁ j₂ : Vertex} (h : j₁ = j₂) (f : Y.X j₂ →ₗ[k] Y.X I.1.tgt) (g : X.X v.1 →ₗ[k] Y.X j₂) :
        LinearMap.comp (h.symm ▸ f : Y.X j₁ →ₗ[k] Y.X I.1.tgt) (h.symm ▸ g) = f.comp g := by
      cases h
      rfl
    exact hcomp ht _ _
  · simp only [ite_eq_right hs]

/-- Reading the two adjacent factors after splitting off the last step. -/
theorem extraOutgoing_splitEntry (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (w : OutOutsideVertex)
    (x z : PosVec m₀) :
    let A := splitEarlier I.asMulti I.lastCut
    HomOp.rmul (longOp k Φ (ExtraStepTest.outgoing I.lastStep w).slot)
        (evalTagList k X.toCRep [tagStep A]) I.1.src w.1 x z =
      if I.1.Supports x z then
        (readExtraStepRelation k (Φ := Φ) (.outgoing I.lastStep w)
          (posToWord I.1 z ⟨I.1.len - 1, by have := I.1.hpos; omega⟩)).comp
          (X.toCRep.evalPath (wordPathInit I.1 (posToWord I.1 z)))
      else 0 := by
  dsimp only
  let A := splitEarlier I.asMulti I.lastCut
  let B := splitLater I.asMulti I.lastCut
  let t := ExtraStepTest.outgoing I.lastStep w
  let y := splitMiddlePos B z
  simp only [evalTagList_cons, evalTagList_nil, mul_one]
  have hm (i : Vertex) (u : PosVec m₀) (hn : longOp k Φ t.slot i w.1 u z ≠ 0) :
      B.Supports u z := by
    change (splitLater I.asMulti I.lastCut).Supports u z
    rw [I.lastCut_later]
    exact extraStepValue_supports k hΦ t i w.1 u z hn
  refine (HomOp.rmul_splitEntry k _ I.asMulti I.lastCut w.1 x z hm).trans ?_
  by_cases hs : I.1.Supports x z
  · simp only [ite_eq_left hs]
    change LinearMap.comp (longOp k Φ t.slot A.tgt w.1 y z)
      (X.toCRep.evalCommonOp (substTagOp k (tagStep A)) I.1.src A.tgt x y) = _
    obtain ⟨ha, hb⟩ := (split_supports I.asMulti I.lastCut x y z).mpr ⟨hs, rfl⟩
    rw [I.lastCut_later] at hb
    have ht : A.tgt = t.src := I.lastEarlier_tgt
    have hleft : longOp k Φ t.slot A.tgt w.1 y z = ht.symm ▸
        readExtraStepRelation k (Φ := Φ) t (posToWord I.1 z ⟨I.1.len - 1, by have := I.1.hpos; omega⟩) := by
      have hv := extraStepValue_wordEntry k hΦ t y z hb
      change _ = readExtraStepRelation k (Φ := Φ) t (z (slotPos1 I.lastStep), z (slotPos2 I.lastStep)) at hv
      rw [I.lastEntryTag z] at hv
      have hcast {j₁ j₂ : Vertex} (h : j₁ = j₂) (M : (j : Vertex) → X.X j →ₗ[k] Y.X w.1)
          (N : X.X j₂ →ₗ[k] Y.X w.1) (hN : M j₂ = N) : M j₁ = h.symm ▸ N := by
        cases h
        exact hN
      exact hcast ht (fun j ↦ longOp k Φ t.slot j w.1 y z) _ hv
    have hright : X.toCRep.evalCommonOp (substTagOp k (tagStep A)) I.1.src A.tgt x y =
        ht.symm ▸ X.toCRep.evalPath (wordPathInit I.1 (posToWord I.1 z)) := by
      let p := wordPathInit I.1 (posToWord I.1 z)
      have hr {i j l : Vertex} (h : j = l) (p' : CPath m₀ i l) : HEq p' (h.symm ▸ p' : CPath m₀ i j) := by
        cases h
        exact HEq.rfl
      have hcast {i j l : Vertex} (h : j = l) (p' : CPath m₀ i l) :
          X.toCRep.evalPath (h.symm ▸ p' : CPath m₀ i j) = h.symm ▸ X.toCRep.evalPath p' := by
        cases h
        rfl
      exact (evalIntervalEntry_eq_evalPath k X A I.1.src A.tgt
        (splitEarlier_src I.asMulti I.lastCut).symm rfl x y ha (ht.symm ▸ p)
        ((I.lastEarlier_wordPath z).trans (hr ht p))).trans (hcast ht p)
    rw [hleft, hright]
    have hcomp {j₁ j₂ : Vertex} (h : j₁ = j₂) (f : X.X j₂ →ₗ[k] Y.X w.1) (g : X.X I.1.src →ₗ[k] X.X j₂) :
        LinearMap.comp (h.symm ▸ f : X.X j₁ →ₗ[k] Y.X w.1) (h.symm ▸ g) = f.comp g := by
      cases h
      rfl
    exact hcomp ht _ _
  · simp only [ite_eq_right hs]

end GorensteinSymmetry.Part1
