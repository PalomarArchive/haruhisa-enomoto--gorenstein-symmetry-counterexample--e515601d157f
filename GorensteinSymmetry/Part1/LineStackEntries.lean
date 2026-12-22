module

public import GorensteinSymmetry.Part1.LineStackRows
public import GorensteinSymmetry.Part1.LineStackRowRelations
public import GorensteinSymmetry.Part1.LineSplitEntryActions

/-! # Entries of a stacked block value at a framed row

The value of a block test inside the stack of an interval `J` is the block
value multiplied by the earlier and later remainders of `J`. At the first
input vector and a framed row, its entry is the recovered line relation
between the evaluations of the two surrounding words.
-/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

theorem StepInterval.supports_splitMiddlePos (K : StepInterval) (z : PosVec m₀) :
    K.Supports (splitMiddlePos K z) z := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact ite_eq_left hp
  · exact (ite_eq_right hp).symm

/-- A path between line vertices whose step word is the word of an interval
with the same endpoints is the word path of that interval. -/
theorem CPath.heq_wordPath_of_stepTags {c d : Fin 13} (p : CPath m₀ (.line c) (.line d))
    (K : StepInterval) (hc : K.src = .line c) (hd : K.tgt = .line d) (w : Fin K.len → Tag m₀)
    (hp : p.stepTags = List.ofFn w) : HEq p (K.wordPath w) := by
  have key : ∀ (u v : Vertex) (hu : u = .line c) (hv : v = .line d) (q : CPath m₀ u v),
      q.stepTags = List.ofFn w → HEq p q := by
    intro u v hu hv q hq
    subst hu hv
    rw [CPath.line_stepTags_injective (hp.trans hq.symm)]
  exact key _ _ hc hd _ (K.wordPath_stepTags w)

/-- Left multiplication by an interval operator at a target of that interval. -/
theorem HomOp.lmul_step_entry (M : HomOp k X.X Y.X) (K : StepInterval) (i : Vertex)
    (x z : PosVec m₀) :
    HomOp.lmul (evalTagList k Y.toCRep [tagStep K]) M i K.tgt x z =
      (Y.toCRep.evalPath (K.wordPath (posToWord K z))).comp (M i K.src x (splitMiddlePos K z)) := by
  rw [evalTagList_cons, evalTagList_nil, mul_one]
  let T := Y.toCRep.evalCommonOp (substTagOp k (tagStep K))
  have hterm (j : Vertex) (y : PosVec m₀) (h : (T j K.tgt y z).comp (M i j x y) ≠ 0) :
      j = K.src ∧ y = splitMiddlePos K z := by
    have hnT : T j K.tgt y z ≠ 0 := fun h₀ ↦ h (by rw [h₀, LinearMap.zero_comp])
    obtain ⟨hj, _, hy⟩ := evalIntervalEntry_labels k Y K j K.tgt y z hnT
    exact ⟨hj, K.supports_middle_eq hy⟩
  change HomOp.lmul T M i K.tgt x z = _
  unfold HomOp.lmul
  rw [Finset.sum_eq_single K.src]
  · rw [Finset.sum_eq_single (splitMiddlePos K z)]
    · exact congrArg (fun N ↦ N.comp (M i K.src x (splitMiddlePos K z)))
        (evalIntervalEntry_supported k Y K _ _ (K.supports_splitMiddlePos z))
    · intro y _ hn
      by_contra h
      exact hn (hterm _ _ h).2
    · simp
  · intro j _ hn
    apply Finset.sum_eq_zero
    intro y _
    by_contra h
    exact hn (hterm _ _ h).1
  · simp

/-- Right multiplication by an interval operator at a source of that interval,
when only one intermediate vector can contribute. -/
theorem HomOp.rmul_step_entry (M : HomOp k X.X Y.X) (K : StepInterval) (j : Vertex)
    (x z y₀ : PosVec m₀) (hy₀ : K.Supports x y₀)
    (hM : ∀ y, K.Supports x y → y ≠ y₀ → M K.tgt j y z = 0) :
    HomOp.rmul M (evalTagList k X.toCRep [tagStep K]) K.src j x z =
      (M K.tgt j y₀ z).comp (X.toCRep.evalPath (K.wordPath (posToWord K y₀))) := by
  rw [evalTagList_cons, evalTagList_nil, mul_one]
  let T := X.toCRep.evalCommonOp (substTagOp k (tagStep K))
  have hterm (i : Vertex) (y : PosVec m₀) (h : (M i j y z).comp (T K.src i x y) ≠ 0) :
      i = K.tgt ∧ y = y₀ := by
    have hnT : T K.src i x y ≠ 0 := fun h₀ ↦ h (by rw [h₀, LinearMap.comp_zero])
    obtain ⟨_, hi, hy⟩ := evalIntervalEntry_labels k X K K.src i x y hnT
    subst hi
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact h (by rw [hM y hy hne, LinearMap.zero_comp])
  change HomOp.rmul M T K.src j x z = _
  unfold HomOp.rmul
  rw [Finset.sum_eq_single K.tgt]
  · rw [Finset.sum_eq_single y₀]
    · exact congrArg (fun N ↦ (M K.tgt j y₀ z).comp N) (evalIntervalEntry_supported k X K _ _ hy₀)
    · intro y _ hn
      by_contra h
      exact hn (hterm _ _ h).2
    · simp
  · intro i _ hn
    apply Finset.sum_eq_zero
    intro y _
    by_contra h
    exact hn (hterm _ _ h).1
  · simp

/-- The step word read on an optional factor, empty when the factor is absent. -/
@[expose] def factorTags : Option StepInterval → PosVec m₀ → List (Tag m₀)
  | none, _ => []
  | some K, z => List.ofFn (posToWord K z)

/-- The coordinates before an optional left factor acts. -/
@[expose] def factorMid : Option StepInterval → PosVec m₀ → PosVec m₀
  | none, z => z
  | some K, z => splitMiddlePos K z

/-- The endpoint condition of an optional factor between two line vertices. -/
@[expose] def FactorEnds (c d : Fin 13) : Option StepInterval → Prop
  | none => True
  | some K => K.src = .line c ∧ K.tgt = .line d

theorem CPath.eq_nil_of_stepTags_nil {c d : Fin 13} (p : CPath m₀ (.line c) (.line d))
    (hp : p.stepTags = []) : ∃ h : c = d, HEq p (CPath.nil : CPath m₀ (.line c) (.line c)) ∧ h = h := by
  have hl := CPath.line_stepTags_length p
  have hle := CPath.line_start_le p
  rw [hp, List.length_nil] at hl
  have hcd : c = d := Fin.ext (by omega)
  subst hcd
  refine ⟨rfl, ?_, rfl⟩
  have h : p = CPath.nil := CPath.line_stepTags_injective (by rw [hp]; rfl)
  rw [h]

/-- Left multiplication by an optional later factor, read through a path. -/
theorem HomOp.lmul_factorWord_entry (M : HomOp k X.X Y.X) (K : Option StepInterval)
    (i : Vertex) {c d : Fin 13} (p : CPath m₀ (.line c) (.line d)) (hK : FactorEnds c d K)
    (x z : PosVec m₀) (hp : p.stepTags = factorTags K z) :
    HomOp.lmul (evalTagList k Y.toCRep (StackSub.factorWord K)) M i (.line d) x z =
      (Y.toCRep.evalPath p).comp (M i (.line c) x (factorMid K z)) := by
  cases K with
  | none =>
    obtain ⟨hcd, hn, -⟩ := CPath.eq_nil_of_stepTags_nil p hp
    subst hcd
    rw [eq_of_heq hn]
    simp only [StackSub.factorWord, Option.toList_none, List.map_nil, evalTagList_nil,
      HomOp.one_lmul, factorMid, CRep.evalPath, LinearMap.id_comp]
  | some K =>
    obtain ⟨hc, hd⟩ := hK
    have hh := CPath.heq_wordPath_of_stepTags p K hc hd (posToWord K z) hp
    have key : ∀ (u v : Vertex) (hu : u = K.src) (hv : v = K.tgt) (q : CPath m₀ u v),
        HEq q (K.wordPath (posToWord K z)) →
        HomOp.lmul (evalTagList k Y.toCRep [tagStep K]) M i v x z =
          (Y.toCRep.evalPath q).comp (M i u x (splitMiddlePos K z)) := by
      intro u v hu hv q hq
      subst hu hv
      rw [eq_of_heq hq]
      exact HomOp.lmul_step_entry k M K i x z
    exact key _ _ hc.symm hd.symm p hh

/-- The intermediate vector at which an optional earlier factor meets `M`
is unique. -/
@[expose] def RightFactorUnique (M : HomOp k X.X Y.X) (d j : Vertex) (x z y₀ : PosVec m₀) :
    Option StepInterval → Prop
  | none => y₀ = x
  | some K => K.Supports x y₀ ∧ ∀ y, K.Supports x y → y ≠ y₀ → M d j y z = 0

/-- Right multiplication by an optional earlier factor, read through a path. -/
theorem HomOp.rmul_factorWord_entry (M : HomOp k X.X Y.X) (K : Option StepInterval)
    (j : Vertex) {c d : Fin 13} (p : CPath m₀ (.line c) (.line d)) (hK : FactorEnds c d K)
    (x z y₀ : PosVec m₀) (hy₀ : RightFactorUnique k M (.line d) j x z y₀ K)
    (hp : p.stepTags = factorTags K y₀) :
    HomOp.rmul M (evalTagList k X.toCRep (StackSub.factorWord K)) (.line c) j x z =
      (M (.line d) j y₀ z).comp (X.toCRep.evalPath p) := by
  cases K with
  | none =>
    obtain ⟨hcd, hn, -⟩ := CPath.eq_nil_of_stepTags_nil p hp
    subst hcd
    rw [eq_of_heq hn]
    change y₀ = x at hy₀
    subst hy₀
    simp only [StackSub.factorWord, Option.toList_none, List.map_nil, evalTagList_nil,
      HomOp.rmul_one, CRep.evalPath, LinearMap.comp_id]
  | some K =>
    obtain ⟨hc, hd⟩ := hK
    obtain ⟨hs, hM⟩ := hy₀
    have hh := CPath.heq_wordPath_of_stepTags p K hc hd (posToWord K y₀) hp
    have key : ∀ (u v : Vertex) (hu : u = K.src) (hv : v = K.tgt) (q : CPath m₀ u v),
        HEq q (K.wordPath (posToWord K y₀)) →
        (∀ y, K.Supports x y → y ≠ y₀ → M v j y z = 0) →
        HomOp.rmul M (evalTagList k X.toCRep [tagStep K]) u j x z =
          (M v j y₀ z).comp (X.toCRep.evalPath q) := by
      intro u v hu hv q hq hM'
      subst hu hv
      rw [eq_of_heq hq]
      exact HomOp.rmul_step_entry k M K j x z y₀ hs hM'
    exact key _ _ hc.symm hd.symm p hh hM


theorem StepInterval.mem_activePos_iff (J : StepInterval) (p : Fin 26) :
    p ∈ J.activePos ↔ 2 * J.start.val ≤ p.val ∧ p.val < 2 * (J.start.val + J.len) := by
  simp [StepInterval.activePos]

/-- Reading a subinterval of a filled word. -/
theorem posToWord_wordToPos_sub (J K : StepInterval) (x : PosVec m₀) (W : Fin J.len → Tag m₀)
    (h₁ : J.start.val ≤ K.start.val) (h₂ : K.start.val + K.len ≤ J.start.val + J.len)
    (i : Fin K.len) :
    posToWord K (wordToPos J x W) i =
      W ⟨K.start.val - J.start.val + i.val, by have := i.isLt; omega⟩ := by
  have hi := i.isLt
  have r1 : 2 * J.start.val ≤ (slotPos1 ⟨K.start.val + i.val, by have := K.hbound; omega⟩).val ∧
      (slotPos1 ⟨K.start.val + i.val, by have := K.hbound; omega⟩).val < 2 * (J.start.val + J.len) := by
    simp only [slotPos1]; omega
  have r2 : 2 * J.start.val ≤ (slotPos2 ⟨K.start.val + i.val, by have := K.hbound; omega⟩).val ∧
      (slotPos2 ⟨K.start.val + i.val, by have := K.hbound; omega⟩).val < 2 * (J.start.val + J.len) := by
    simp only [slotPos2]; omega
  have q1 : ((slotPos1 ⟨K.start.val + i.val, by have := K.hbound; omega⟩).val - 2 * J.start.val) % 2 = 0 := by
    simp only [slotPos1]; omega
  have q2 : ¬ ((slotPos2 ⟨K.start.val + i.val, by have := K.hbound; omega⟩).val - 2 * J.start.val) % 2 = 0 := by
    simp only [slotPos2]; omega
  apply Prod.ext
  · dsimp only [posToWord, wordToPos]
    simp only [r1, q1, ↓reduceIte]
    exact congrArg (fun idx : Fin J.len ↦ (W idx).1) (Fin.ext (by simp only [slotPos1]; omega))
  · dsimp only [posToWord, wordToPos]
    simp only [r2, q2, ↓reduceIte]
    exact congrArg (fun idx : Fin J.len ↦ (W idx).2) (Fin.ext (by simp only [slotPos2]; omega))

theorem List.ofFn_eq_ofFn_of_val {α : Type*} {n n' : ℕ} (h : n = n') (f : Fin n → α) (g : Fin n' → α)
    (hfg : ∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) : List.ofFn f = List.ofFn g := by
  subst h
  congr 1
  funext i
  exact hfg i.val i.isLt

namespace StackWordFrame

variable {J : MultiInterval} {I : StackSub J} (f : StackWordFrame I)

/-- The word of a frame on its earlier remainder. -/
theorem posToWord_before (w : Fin I.1.1.len → Tag m₀) (K : StepInterval) (hK : I.before = some K) :
    List.ofFn (posToWord K (f.pos w)) = List.ofFn f.before := by
  obtain ⟨hs, hl⟩ := I.before_some K hK
  have hb := I.bounds
  have hlen := I.length_eq
  have hbl : I.beforeLength = I.1.1.start.val - J.1.start.val := rfl
  have hs' : K.start.val = J.1.start.val := by rw [hs]
  refine List.ofFn_eq_ofFn_of_val hl _ _ fun i hi ↦ ?_
  rw [pos, posToWord_wordToPos_sub J.1 K _ _ (by omega) (by omega)]
  have he : (⟨K.start.val - J.1.start.val + i, by omega⟩ : Fin J.1.len) = ⟨i, by omega⟩ :=
    Fin.ext (show K.start.val - J.1.start.val + i = i by omega)
  rw [he, f.word_before w _ (show i < I.beforeLength by omega)]

/-- The word of a frame on its later remainder. -/
theorem posToWord_after (w : Fin I.1.1.len → Tag m₀) (K : StepInterval) (hK : I.after = some K) :
    List.ofFn (posToWord K (f.pos w)) = List.ofFn f.after := by
  obtain ⟨hs, hl⟩ := I.after_some K hK
  have hb := I.bounds
  have hlen := I.length_eq
  have hbl : I.beforeLength = I.1.1.start.val - J.1.start.val := rfl
  have hal : I.afterLength = J.1.start.val + J.1.len - (I.1.1.start.val + I.1.1.len) := rfl
  refine List.ofFn_eq_ofFn_of_val hl _ _ fun i hi ↦ ?_
  rw [pos, posToWord_wordToPos_sub J.1 K _ _ (by omega) (by omega)]
  have he : (⟨K.start.val - J.1.start.val + i, by omega⟩ : Fin J.1.len) =
      ⟨I.beforeLength + I.1.1.len + (⟨i, by omega⟩ : Fin I.afterLength).val, by omega⟩ :=
    Fin.ext (show K.start.val - J.1.start.val + i = I.beforeLength + I.1.1.len + i by omega)
  rw [he, f.word_after w]

end StackWordFrame

/-- At the first input and a framed row, the stacked block value is the
recovered line relation between the evaluations of the two frame words. -/
theorem stackTestValue_frameEntry (hΦ : IsStructuralClean k X Y Φ) {J : MultiInterval}
    (r : LineRelIdx) (hsub : r.block.1.isSubinterval J.1 = true)
    (f : StackWordFrame (⟨r.block, hsub⟩ : StackSub J))
    (pL : CPath m₀ r.interval.tgt J.1.tgt) (pR : CPath m₀ J.1.src r.interval.src)
    (hL : pL.stepTags = List.ofFn f.after) (hR : pR.stepTags = List.ofFn f.before) :
    stackTestValue k (Φ := Φ) (⟨r.block, hsub⟩ : StackSub J) r.blockCoord.1 J.1.src J.1.tgt
        (posZero m₀_pos) (f.rowPos r.blockCoord.2) =
      (Y.toCRep.evalPath pL).comp ((readLineRelation k (Φ := Φ) r).comp (X.toCRep.evalPath pR)) := by
  let I : StackSub J := ⟨r.block, hsub⟩
  let z := f.rowPos r.blockCoord.2
  let z₁ := factorMid I.after z
  let y₀ := splitMiddlePos r.interval z₁
  have hb : J.1.start.val ≤ r.interval.start.val ∧
      r.interval.start.val + r.interval.len ≤ J.1.start.val + J.1.len := I.bounds
  have hbl : I.beforeLength = r.interval.start.val - J.1.start.val := rfl
  have hal : I.afterLength = J.1.start.val + J.1.len - (r.interval.start.val + r.interval.len) := rfl
  have hIs : r.interval = r.interval := rfl
  have hIlen : 2 ≤ r.interval.len := by
    have h : r.interval.len = 2 ∨ r.interval.len = 6 := r.block.2
    omega
  have hzoff (p : Fin 26) (hp : p ∉ J.1.activePos) : z p = positionZero := f.pos_off _ p hp
  -- the later factor only clears its own coordinates
  have hz₁ (p : Fin 26) (hp : ¬ (2 * (r.interval.start.val + r.interval.len) ≤ p.val ∧
      p.val < 2 * (J.1.start.val + J.1.len))) : z₁ p = z p := by
    change factorMid I.after z p = z p
    cases hA : I.after with
    | none => rfl
    | some K =>
      have hs : K.start.val = r.interval.start.val + r.interval.len := (I.after_some K hA).1
      change (if p ∈ K.activePos then positionZero else z p) = z p
      rw [ite_eq_right]
      intro hm
      rw [StepInterval.mem_activePos_iff] at hm
      have hl : K.len = I.afterLength := (I.after_some K hA).2
      exact hp (by omega)
  have hz₁z (p : Fin 26) (hp : 2 * (r.interval.start.val + r.interval.len) ≤ p.val) :
      z₁ p = positionZero := by
    change factorMid I.after z p = positionZero
    cases hA : I.after with
    | none =>
      have hn := I.after_none hA
      apply hzoff
      rw [StepInterval.mem_activePos_iff]
      rw [hal] at hn
      change ¬ (_ ∧ _)
      change 2 * (r.interval.start.val + r.interval.len) ≤ p.val at hp
      omega
    | some K =>
      have hs : K.start.val = r.interval.start.val + r.interval.len := (I.after_some K hA).1
      have hl : K.len = I.afterLength := (I.after_some K hA).2
      change (if p ∈ K.activePos then positionZero else z p) = positionZero
      by_cases hm : p ∈ K.activePos
      · exact ite_eq_left hm
      · rw [ite_eq_right hm]
        apply hzoff
        rw [StepInterval.mem_activePos_iff] at hm ⊢
        rw [hal] at hl
        change 2 * (r.interval.start.val + r.interval.len) ≤ p.val at hp
        omega
  have hcond : lineBlockCond r.block y₀ z₁ := by
    have ha₁ := J.1.auxPos1_notMem_active
    have ha₂ := J.1.auxPos2_notMem_active
    have hI₁ : auxPos1 ∉ r.block.1.activePos := r.interval.auxPos1_notMem_active
    have hI₂ : auxPos2 ∉ r.block.1.activePos := r.interval.auxPos2_notMem_active
    have hz₁a₁ : z₁ auxPos1 = positionZero := by
      rw [hz₁ _ (by simp only [auxPos1]; have := J.1.hbound; omega)]
      exact hzoff _ ha₁
    have hz₁a₂ : z₁ auxPos2 = positionZero := by
      rw [hz₁ _ (by simp only [auxPos2]; have := J.1.hbound; omega)]
      exact hzoff _ ha₂
    refine ⟨fun p hp ↦ ite_eq_left hp, ?_, ?_, hz₁a₁, hz₁a₂, fun p hp ↦ (ite_eq_right hp).symm,
      fun p hp hp₁ hp₂ ↦ ?_⟩
    · exact (ite_eq_right hI₁).trans hz₁a₁
    · exact (ite_eq_right hI₂).trans hz₁a₂
    · have hp' : p ∈ r.interval.activePos := hp
      rw [StepInterval.mem_activePos_iff] at hp'
      rw [hz₁ p (by omega)]
      change f.rowPos r.blockCoord.2 p = positionZero
      rw [f.rowPos_eq_slotOnly r.blockCoord.2 p hp]
      simp [slotOnlyPosVec, hp₁, hp₂, posZero, positionZero]
  have hrow : rowTagOfPos r.block z₁ = r.blockCoord.2 := by
    have h₁ : z₁ (slotPos1 r.interval.start) = z (slotPos1 r.interval.start) :=
      hz₁ _ (by simp only [slotPos1]; omega)
    have h₂ : z₁ (slotPos2 r.interval.start) = z (slotPos2 r.interval.start) :=
      hz₁ _ (by simp only [slotPos2]; omega)
    have h := f.rowTagOfPos_rowPos r.blockCoord.2
    simp only [rowTagOfPos] at h ⊢
    rw [h₁, h₂]
    exact h
  have huniq (i j : Vertex) (y : PosVec m₀)
      (hn : longOp k Φ (lineBlockTestSlot r.block r.blockCoord.1) i j y z₁ ≠ 0) : y = y₀ := by
    obtain ⟨_, _, hc⟩ := lineBlockTest_entry_support k hΦ r.block r.blockCoord.1 i j y z₁ hn
    exact StepInterval.supports_middle_eq r.interval ⟨hc.1, hc.2.2.2.2.2.1⟩
  -- the stacked value
  change HomOp.lmul (evalTagList k Y.toCRep (StackSub.factorWord I.after))
    (HomOp.rmul (longOp k Φ (lineBlockTestSlot r.block r.blockCoord.1))
      (evalTagList k X.toCRep (StackSub.factorWord I.before))) J.1.src J.1.tgt (posZero m₀_pos) z = _
  have hendsA : FactorEnds ⟨r.interval.start.val + r.interval.len, by have := r.interval.hbound; omega⟩
      ⟨J.1.start.val + J.1.len, by have := J.1.hbound; omega⟩ I.after := by
    cases hA : I.after with
    | none => trivial
    | some K =>
      have hs : K.start.val = r.interval.start.val + r.interval.len := (I.after_some K hA).1
      have hl : K.len = I.afterLength := (I.after_some K hA).2
      rw [hal] at hl
      exact ⟨congrArg Vertex.line (Fin.ext hs), congrArg Vertex.line (Fin.ext (by
        show K.start.val + K.len = J.1.start.val + J.1.len; omega))⟩
  have htagsA : pL.stepTags = factorTags I.after z := by
    rw [hL]
    cases hA : I.after with
    | none =>
      have hn := I.after_none hA
      change List.ofFn f.after = []
      exact List.ofFn_eq_nil_iff.mpr hn
    | some K => exact (f.posToWord_after _ K hA).symm
  refine (HomOp.lmul_factorWord_entry k _ I.after J.1.src pL hendsA (posZero m₀_pos) z htagsA).trans ?_
  congr 1
  have hendsB : FactorEnds ⟨J.1.start.val, by have := J.1.hbound; omega⟩
      ⟨r.interval.start.val, by have := r.interval.hbound; omega⟩ I.before := by
    cases hB : I.before with
    | none => trivial
    | some K =>
      obtain ⟨hs, hl⟩ := I.before_some K hB
      rw [hbl] at hl
      have hs' : K.start.val = J.1.start.val := by rw [hs]
      exact ⟨congrArg Vertex.line (Fin.ext (show K.start.val = J.1.start.val from hs')),
        congrArg Vertex.line (Fin.ext (show K.start.val + K.len = r.interval.start.val by omega))⟩
  have hy₀z (p : Fin 26) (hp : p ∉ r.interval.activePos)
      (hp' : ¬ (2 * J.1.start.val ≤ p.val ∧ p.val < 2 * r.interval.start.val)) :
      y₀ p = positionZero := by
    change (if p ∈ r.interval.activePos then positionZero else z₁ p) = positionZero
    rw [ite_eq_right hp]
    rw [StepInterval.mem_activePos_iff] at hp
    by_cases hge : 2 * (r.interval.start.val + r.interval.len) ≤ p.val
    · exact hz₁z p hge
    · rw [hz₁ p (fun h ↦ hge h.1)]
      apply hzoff
      rw [StepInterval.mem_activePos_iff]
      change ¬ (2 * J.1.start.val ≤ p.val ∧ p.val < 2 * (J.1.start.val + J.1.len))
      change ¬ (2 * r.interval.start.val ≤ p.val ∧ p.val < 2 * (r.interval.start.val + r.interval.len)) at hp
      change ¬ (2 * J.1.start.val ≤ p.val ∧ p.val < 2 * r.interval.start.val) at hp'
      change ¬ 2 * (r.interval.start.val + r.interval.len) ≤ p.val at hge
      omega
  have hy₀B : RightFactorUnique k (longOp k Φ (lineBlockTestSlot r.block r.blockCoord.1))
      (.line ⟨r.interval.start.val, by have := r.interval.hbound; omega⟩) r.interval.tgt
      (posZero m₀_pos) z₁ y₀ I.before := by
    cases hB : I.before with
    | none =>
      change y₀ = posZero m₀_pos
      have hn := I.before_none hB
      rw [hbl] at hn
      funext p
      by_cases hp : p ∈ r.interval.activePos
      · exact ite_eq_left hp
      · exact hy₀z p hp (by change ¬ (_ ∧ p.val < 2 * r.interval.start.val); omega)
    | some K =>
      obtain ⟨hs, hl⟩ := I.before_some K hB
      rw [hbl] at hl
      change K.Supports _ y₀ ∧ _
      refine ⟨⟨fun _ _ ↦ rfl, fun p hp ↦ ?_⟩, fun y _ hne ↦ ?_⟩
      · rw [StepInterval.mem_activePos_iff, hs, hl] at hp
        by_cases hpI : p ∈ r.interval.activePos
        · exact ite_eq_left hpI
        · exact hy₀z p hpI (by change ¬ (_ ∧ p.val < 2 * r.interval.start.val); omega)
      · by_contra hn
        exact hne (huniq _ _ _ hn)
  have htagsB : pR.stepTags = factorTags I.before y₀ := by
    rw [hR]
    cases hB : I.before with
    | none =>
      have hn := I.before_none hB
      change List.ofFn f.before = []
      exact List.ofFn_eq_nil_iff.mpr hn
    | some K =>
      obtain ⟨hs, hl⟩ := I.before_some K hB
      rw [hbl] at hl
      change List.ofFn f.before = List.ofFn (posToWord K y₀)
      rw [← f.posToWord_before _ K hB]
      congr 1
      funext i
      have hi := i.isLt
      simp only [posToWord]
      have e₁ : y₀ (slotPos1 ⟨K.start.val + i.val, by have := K.hbound; omega⟩) =
          z (slotPos1 ⟨K.start.val + i.val, by have := K.hbound; omega⟩) := by
        change (if _ ∈ r.interval.activePos then positionZero else z₁ _) = _
        rw [ite_eq_right (by rw [StepInterval.mem_activePos_iff]; simp only [slotPos1, hs]; omega)]
        exact hz₁ _ (by simp only [slotPos1, hs]; omega)
      have e₂ : y₀ (slotPos2 ⟨K.start.val + i.val, by have := K.hbound; omega⟩) =
          z (slotPos2 ⟨K.start.val + i.val, by have := K.hbound; omega⟩) := by
        change (if _ ∈ r.interval.activePos then positionZero else z₁ _) = _
        rw [ite_eq_right (by rw [StepInterval.mem_activePos_iff]; simp only [slotPos2, hs]; omega)]
        exact hz₁ _ (by simp only [slotPos2, hs]; omega)
      rw [e₁, e₂]
      rfl
  refine (HomOp.rmul_factorWord_entry k _ I.before r.interval.tgt pR hendsB (posZero m₀_pos) z₁ y₀
    hy₀B htagsB).trans ?_
  congr 1
  rw [lineBlockTest_entry_read k hΦ r.block r.blockCoord.1 _ _ y₀ z₁ hcond, hrow]
  exact (readLineRelation_blockEntry k r).symm

end GorensteinSymmetry.Part1
