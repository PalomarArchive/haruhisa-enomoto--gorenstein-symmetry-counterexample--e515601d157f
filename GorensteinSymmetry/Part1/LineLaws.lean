module

public import GorensteinSymmetry.Part1.MatrixUnits

/-! # Short and long laws and their masks -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! ### Step 1: Short laws (`WordLaw 2 m₀`) and short masks -/

/-- Two-letter chronological word for composition `a ∘ b`. -/
noncomputable def word2 (a b : Tag m₀) : Fin 2 → Tag m₀ :=
  padRightWord m₀_pos 2 [a, b]

/-- One-letter short word for `a` padded on the right with `u` (`a ∘ u`). -/
noncomputable def word2_1 (a : Tag m₀) : Fin 2 → Tag m₀ :=
  padRightWord m₀_pos 2 [a]

/-- Six-letter chronological word for a composition-order list of length `≤ 6`. -/
noncomputable def word6 (letters : List (Tag m₀)) : Fin 6 → Tag m₀ :=
  padRightWord m₀_pos 6 letters

lemma word2_apply_0 (a b : Tag m₀) : word2 a b ⟨0, by decide⟩ = b := rfl
lemma word2_apply_1 (a b : Tag m₀) : word2 a b ⟨1, by decide⟩ = a := rfl
lemma word2_1_apply_0 (a : Tag m₀) : word2_1 a ⟨0, by decide⟩ = tagU := rfl
lemma word2_1_apply_1 (a : Tag m₀) : word2_1 a ⟨1, by decide⟩ = a := rfl

lemma word2_ne_of_left {a b c d : Tag m₀} (h : a ≠ c) : word2 a b ≠ word2 c d := fun heq ↦
  h (congrFun heq ⟨1, by decide⟩)

lemma word2_ne_of_right {a b c d : Tag m₀} (h : b ≠ d) : word2 a b ≠ word2 c d := fun heq ↦
  h (congrFun heq ⟨0, by decide⟩)

lemma word2_1_ne_word2_of_left {a c d : Tag m₀} (h : a ≠ c) : word2_1 a ≠ word2 c d := fun heq ↦
  h (congrFun heq ⟨1, by decide⟩)

lemma word2_1_ne_word2_of_right {a c d : Tag m₀} (h : tagU ≠ d) : word2_1 a ≠ word2 c d := fun heq ↦
  h (congrFun heq ⟨0, by decide⟩)

lemma word2_1_injective : Function.Injective word2_1 := fun _ _ h ↦
  congrFun h ⟨1, by decide⟩

/-- Product table for two named position units at the same position:
`some (some u₃)` if `u₁ * u₂ = u₃`, `some none` if `u₁ * u₂ = 0`, `none` if not a named unit (`x_i * f_j`). -/
def posUnitProd? {m : ℕ} (hm : 0 < m) : PosUnitKind m → PosUnitKind m → Option (Option (PosUnitKind m))
  | .d i, .d j => if i = j then some (some (.d i)) else some none
  | .d i, .x j => if i = j.1 then some (some (.x j)) else some none
  | .d i, .f j => if i.val = 0 then some (some (.f j)) else some none
  | .x i, .d j => if j.val = 0 then some (some (.x i)) else some none
  | .x _, .x _ => some none
  | .x _, .f _ => none
  | .f i, .d j => if i.1 = j then some (some (.f i)) else some none
  | .f i, .x j => if i.1 = j.1 then some (some (.d ⟨0, hm⟩)) else some none
  | .f _, .f _ => some none

/-- Zero word law (used for inactive slots). -/
def zeroWordLaw (len m : ℕ) : WordLaw len m := fun _ ↦ .zero

/-- Active short law attached to each `ShortLawM2 m₀` slot. -/
noncomputable def shortLawM2Word : ShortLawM2 m₀ → WordLaw 2 m₀
  | .slide y =>
      if y = tagU then zeroWordLaw 2 m₀
      else WordLaw.sub (word2 y tagU) (word2 tagU y)
  | .unusedZero y =>
      if isUnusedTag y then WordLaw.singlePos (word2_1 y)
      else zeroWordLaw 2 m₀
  | .samePosProd p u₁ u₂ =>
      match posUnitProd? m₀_pos u₁ u₂ with
      | none => zeroWordLaw 2 m₀
      | some none => WordLaw.singlePos (word2 (tagPosUnit p u₁) (tagPosUnit p u₂))
      | some (some u₃) => WordLaw.sub (word2 (tagPosUnit p u₁) (tagPosUnit p u₂)) (word2_1 (tagPosUnit p u₃))
  | .diffPosComm p u₁ u₂ =>
      WordLaw.sub (word2 (tagPosUnit p.1.1 u₁) (tagPosUnit p.1.2 u₂))
        (word2 (tagPosUnit p.1.2 u₂) (tagPosUnit p.1.1 u₁))
  | .labelProjComm v y =>
      if isUniformConstTag y then
        WordLaw.sub (word2 (tagLabelProj v) y) (word2 y (tagLabelProj v))
      else zeroWordLaw 2 m₀

/-- Active short law attached to each `ShortLawLinM b₀ m₀` slot. -/
noncomputable def shortLawLinMWord : ShortLawLinM b₀ m₀ → WordLaw 2 m₀
  | .projCommUnit P p u =>
      if p ∉ P.support then
        WordLaw.sub (word2 (tagProj P) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagProj P))
      else zeroWordLaw 2 m₀
  | .opLCommUnit j p u =>
      if p.val ≠ j.val then
        WordLaw.sub (word2 (tagOpL j) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagOpL j))
      else zeroWordLaw 2 m₀
  | .opRCommUnit c p u =>
      let pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      if p ≠ pAux then
        WordLaw.sub (word2 (tagOpR c) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagOpR c))
      else zeroWordLaw 2 m₀
  | .opRFullCommUnit p u =>
      if p ≠ auxPos1 ∧ p ≠ auxPos2 then
        WordLaw.sub (word2 tagOpRFull (tagPosUnit p u)) (word2 (tagPosUnit p u) tagOpRFull)
      else zeroWordLaw 2 m₀
  | .opUCommUnit a c p u =>
      let pAct : Fin 26 := if c.val = 0 then slotPos1 a else slotPos2 a
      let pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      if p ≠ pAct ∧ p ≠ pAux then
        WordLaw.sub (word2 (tagOpU a c) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagOpU a c))
      else zeroWordLaw 2 m₀
  | .opUSlotCommUnit a p u =>
      if p ≠ slotPos1 a ∧ p ≠ slotPos2 a ∧ p ≠ auxPos1 ∧ p ≠ auxPos2 then
        WordLaw.sub (word2 (tagOpUSlot a) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagOpUSlot a))
      else zeroWordLaw 2 m₀
  | .opLPrefixCommUnit I k p u =>
      if ¬ (2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + k.val + 1) then
        WordLaw.sub (word2 (tagOpLPrefix I k) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagOpLPrefix I k))
      else zeroWordLaw 2 m₀
  | .opLMulD j i =>
      let p : Fin 26 := ⟨j.val, by omega⟩
      WordLaw.sub (word2 (tagOpL j) (tagD p i)) (word2_1 (tagF p i))
  | .posFMulU a c i =>
      let pAct : Fin 26 := if c.val = 0 then slotPos1 a else slotPos2 a
      let pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      WordLaw.sub (word2 (tagF pAct i) (tagOpU a c)) (word2 (tagD pAct ⟨0, m₀_pos⟩) (tagF pAux i))
  | .posFMulR c i =>
      let pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      WordLaw.sub (word2 (tagF pAux i) (tagOpR c)) (word2_1 (tagD pAux ⟨0, m₀_pos⟩))
  | .maskZCommD I r s p i =>
      WordLaw.sub (word2 (tagMaskZ I r s) (tagD p i)) (word2 (tagD p i) (tagMaskZ I r s))
  | .maskZCommOff I r s p u =>
      if p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2 then
        WordLaw.sub (word2 (tagMaskZ I r s) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagMaskZ I r s))
      else zeroWordLaw 2 m₀
  | .blockQCommOff I r p u =>
      if p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2 then
        WordLaw.sub (word2 (tagBlockQ I r) (tagPosUnit p u)) (word2 (tagPosUnit p u) (tagBlockQ I r))
      else zeroWordLaw 2 m₀
  | .minorR0CommD J p i =>
      WordLaw.sub (word2 (tagMinorR0 J) (tagD p i)) (word2 (tagD p i) (tagMinorR0 J))
  | .minorPCommD J sub r p i =>
      WordLaw.sub (word2 (tagMinor J sub r .P) (tagD p i)) (word2 (tagD p i) (tagMinor J sub r .P))

/-- Active short law attached to each `ShortLawConst b₀` slot. -/
noncomputable def shortLawConstWord : ShortLawConst b₀ → WordLaw 2 m₀
  | .diagSum p =>
      WordLaw.subSum (word2_1 tagU) (fun i : Fin m₀ ↦ word2_1 (tagD p i))
  | .projDef P =>
      match P with
      | .slot a => WordLaw.sub (word2_1 (tagProj (.slot a)))
          (word2 (tagD (slotPos1 a) ⟨0, m₀_pos⟩) (tagD (slotPos2 a) ⟨0, m₀_pos⟩))
      | .aux => WordLaw.sub (word2_1 (tagProj .aux))
          (word2 (tagD auxPos1 ⟨0, m₀_pos⟩) (tagD auxPos2 ⟨0, m₀_pos⟩))
      | .slotPrefix k =>
          if hk : k.val = 0 then
            WordLaw.sub (word2_1 (tagProj (.slotPrefix k)))
              (word2 (tagProj (.slot ⟨0, by decide⟩)) (tagProj (.slot ⟨1, by decide⟩)))
          else
            WordLaw.sub (word2_1 (tagProj (.slotPrefix k)))
              (word2 (tagProj (.slotPrefix ⟨k.val - 1, by omega⟩)) (tagProj (.slot ⟨k.val + 1, by omega⟩)))
      | .star => WordLaw.sub (word2_1 (tagProj .star))
          (word2 (tagProj (.slotPrefix ⟨10, by decide⟩)) (tagProj .aux))
  | .projIdem P =>
      WordLaw.sub (word2 (tagAllProj P) (tagAllProj P)) (word2_1 (tagAllProj P))
  | .projComm P₁ P₂ =>
      if P₁ ≠ P₂ then
        WordLaw.sub (word2 (tagAllProj P₁) (tagAllProj P₂)) (word2 (tagAllProj P₂) (tagAllProj P₁))
      else zeroWordLaw 2 m₀
  | .projAbsorbL P₁ P₂ =>
      if P₁.support ⊆ P₂.support ∧ P₁ ≠ P₂ then
        WordLaw.sub (word2 (tagAllProj P₂) (tagAllProj P₁)) (word2_1 (tagAllProj P₂))
      else zeroWordLaw 2 m₀
  | .projAbsorbR P₁ P₂ =>
      if P₁.support ⊆ P₂.support ∧ P₁ ≠ P₂ then
        WordLaw.sub (word2 (tagAllProj P₁) (tagAllProj P₂)) (word2_1 (tagAllProj P₂))
      else zeroWordLaw 2 m₀
  | .moveOpDef idx k =>
      let bit : Tag m₀ :=
        if idx.val.testBit k.val then tagX ⟨k.val, by omega⟩ ⟨1, two_le_m₀⟩ else tagU
      if hk : k.val = 0 then
        WordLaw.sub (word2_1 (tagMoveOpPre idx k)) (word2_1 bit)
      else
        WordLaw.sub (word2_1 (tagMoveOpPre idx k))
          (word2 (tagMoveOpPre idx ⟨k.val - 1, by omega⟩) bit)
  | .labelProjMul v w =>
      if v = w then WordLaw.sub (word2 (tagLabelProj v) (tagLabelProj w)) (word2_1 (tagLabelProj v))
      else WordLaw.singlePos (word2 (tagLabelProj v) (tagLabelProj w))
  | .labelProjSum =>
      WordLaw.subSum (word2_1 tagU) (fun v : Vertex ↦ word2_1 (tagLabelProj v))
  | .opLDef j =>
      WordLaw.subSum (word2_1 (tagOpL j)) (fun i : Fin m₀ ↦ word2_1 (tagF ⟨j.val, by omega⟩ i))
  | .opRDef c =>
      let pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      WordLaw.subSum (word2_1 (tagOpR c)) (fun i : Fin m₀ ↦ word2_1 (tagX pAux i))
  | .opRFullDef =>
      WordLaw.sub (word2_1 tagOpRFull) (word2 (tagOpR ⟨0, by decide⟩) (tagOpR ⟨1, by decide⟩))
  | .opUDef a c =>
      let pAct : Fin 26 := if c.val = 0 then slotPos1 a else slotPos2 a
      let pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      WordLaw.subSum (word2_1 (tagOpU a c)) (fun i : Fin m₀ ↦ word2 (tagX pAct i) (tagF pAux i))
  | .opUSlotDef a =>
      WordLaw.sub (word2_1 (tagOpUSlot a)) (word2 (tagOpU a ⟨0, by decide⟩) (tagOpU a ⟨1, by decide⟩))
  | .opLPrefixDef I k =>
      let j : Fin 24 := ⟨2 * I.1.start.val + k.val, by have := I.1.hbound; omega⟩
      if hk : k.val = 0 then
        WordLaw.sub (word2_1 (tagOpLPrefix I k)) (word2_1 (tagOpL j))
      else
        WordLaw.sub (word2_1 (tagOpLPrefix I k))
          (word2 (tagOpLPrefix I ⟨k.val - 1, by omega⟩) (tagOpL j))
  | .posDZeroMulL I k =>
      let p : Fin 26 := ⟨2 * I.1.start.val + k.val, by have := I.1.hbound; omega⟩
      WordLaw.sub (word2 (tagD p ⟨0, m₀_pos⟩) (tagOpLInterval I)) (word2_1 (tagOpLInterval I))
  | .maskZIdem I r s =>
      WordLaw.sub (word2 (tagMaskZ I r s) (tagMaskZ I r s)) (word2_1 (tagMaskZ I r s))
  | .zrDef I r s =>
      WordLaw.sub (word2_1 (tagBlock I r (.zr s))) (word2 (tagMaskZ I r s) tagOpRFull)
  | .lzrDef I r s =>
      WordLaw.sub (word2_1 (tagBlock I r (.lzr s))) (word2 (tagOpLInterval I) (tagBlock I r (.zr s)))
  | .ulzrDef I r s =>
      WordLaw.sub (word2_1 (tagBlock I r (.ulzr s))) (word2 (tagOpUSlot I.1.start) (tagBlock I r (.lzr s)))
  | .blockQDef I r =>
      fun w ↦
          if w = word2_1 (tagBlockQ I r) ∨ w = word2_1 (tagBlock I r (.ulzr false)) then .pos
          else if w = word2_1 (tagBlock I r (.ulzr true)) then .neg else .zero
  | .projAuxMulQ I r =>
      WordLaw.sub (word2 (tagProj .aux) (tagBlockQ I r)) (word2_1 (tagBlockQ I r))
  | .qMulProjAux I r =>
      WordLaw.sub (word2 (tagBlockQ I r) (tagProj .aux)) (word2_1 (tagBlockQ I r))
  | .minorR0Idem J =>
      WordLaw.sub (word2 (tagMinorR0 J) (tagMinorR0 J)) (word2_1 (tagMinorR0 J))
  | .minorPIdem J sub r =>
      WordLaw.sub (word2 (tagMinor J sub r .P) (tagMinor J sub r .P)) (word2_1 (tagMinor J sub r .P))
  | .minorBlkDef J sub r k =>
      match k with
      | ⟨0, _⟩ => WordLaw.sub (word2_1 (tagMinor J sub r .PQ)) (word2 (tagMinor J sub r .P) (tagBlockQ sub.1 r))
      | ⟨1, _⟩ => WordLaw.sub (word2_1 (tagMinor J sub r .C0)) (word2 (tagMinor J sub r .PQ) (tagMinorR0 J))
      | ⟨2, _⟩ => WordLaw.sub (word2_1 (tagMinor J sub r .RM)) (word2 (tagMinorR0 J) (tagMinor J sub r .M))
      | ⟨3, _⟩ => WordLaw.sub (word2_1 (tagMinor J sub r .M)) (word2 (tagMinor J sub r .RM) (tagMinor J sub r .P))
      | ⟨4, _⟩ => WordLaw.sub (word2_1 (tagMinor J sub r .MC)) (word2 (tagMinor J sub r .M) (tagMinor J sub r .C0))
      | ⟨5, _⟩ => WordLaw.sub (word2_1 (tagMinor J sub r .MQ)) (word2 (tagMinor J sub r .M) (tagBlockQ sub.1 r))
  | .minorSumMC J =>
      WordLaw.subSum (word2_1 (tagMinorR0 J)) (fun p : StackSub J × Fin b₀ ↦ word2_1 (tagMinor J p.1 p.2 .MC))
  | .minorNDef J =>
      WordLaw.subSum (word2_1 (tagMinorN J)) (fun p : StackSub J × Fin b₀ ↦ word2_1 (tagMinor J p.1 p.2 .MQ))
  | .minorQN J sub r =>
      WordLaw.sub (word2 (tagBlockQ sub.1 r) (tagMinorN J)) (word2_1 (tagBlockQ sub.1 r))
  | .minorC0M J sub₁ r₁ sub₂ r₂ =>
      if sub₁ = sub₂ ∧ r₁ = r₂ then
        WordLaw.sub (word2 (tagMinor J sub₁ r₁ .C0) (tagMinor J sub₂ r₂ .M)) (word2_1 (tagMinor J sub₁ r₁ .P))
      else
        WordLaw.singlePos (word2 (tagMinor J sub₁ r₁ .C0) (tagMinor J sub₂ r₂ .M))

/-- Complete short-law word table (`WordLaw 2 m₀`) for every `ShortLawSlot b₀ m₀`. -/
noncomputable def shortLawWord : ShortLawSlot b₀ m₀ → WordLaw 2 m₀
  | Sum.inl s => shortLawM2Word s
  | Sum.inr (Sum.inl s) => shortLawLinMWord s
  | Sum.inr (Sum.inr s) => shortLawConstWord s

/-- Extract the chronological active input word on `J` from a position vector `x : PosVec m₀`. -/
def posToWord (J : StepInterval) (x : PosVec m₀) : Fin J.len → Tag m₀ :=
  fun k ↦
    let a : Fin 12 := ⟨J.start.val + k.val, by have := J.hbound; omega⟩
    (x (slotPos1 a), x (slotPos2 a))

/-- Extract the auxiliary output tag `(x 24, x 25)` from a position vector `x : PosVec m₀`. -/
def posToAuxTag (x : PosVec m₀) : Tag m₀ := (x auxPos1, x auxPos2)

/-- Step 1 result: the 0-1 diagonal mask `N_{I, r, ±}` on every short interval `I`. -/
noncomputable def shortMask (I : ShortInterval) (r : Fin b₀) (s : Bool) (x : PosVec m₀) : Bool :=
  match decodeShortRow r (posToAuxTag x) with
  | none => false
  | some slot =>
      let w : Fin 2 → Tag m₀ := fun k ↦ posToWord I.1 x ⟨k.val, by rw [I.2]; exact k.isLt⟩
      let c := shortLawWord slot w
      if s then c.isPos else c.isNeg

lemma shortMask_indep (I : ShortInterval) (r : Fin b₀) (s : Bool) {p : Fin 26}
    (hp : p ∉ I.1.activePos) (hp1 : p ≠ auxPos1) (hp2 : p ≠ auxPos2) (x : PosVec m₀) (i : Fin m₀) :
    shortMask I r s (Function.update x p i) = shortMask I r s x := by
  have haux : posToAuxTag (Function.update x p i) = posToAuxTag x := by
    simp [posToAuxTag, Function.update_of_ne hp1.symm, Function.update_of_ne hp2.symm]
  have hword : posToWord I.1 (Function.update x p i) = posToWord I.1 x := by
    funext k
    have hne1 : slotPos1 ⟨I.1.start.val + k.val, by have := I.1.hbound; omega⟩ ≠ p := by
      intro h; apply hp; rw [← h]
      simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1]
      omega
    have hne2 : slotPos2 ⟨I.1.start.val + k.val, by have := I.1.hbound; omega⟩ ≠ p := by
      intro h; apply hp; rw [← h]
      simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos2]
      omega
    simp [posToWord, Function.update_of_ne hne1, Function.update_of_ne hne2]
  unfold shortMask
  rw [haux, hword]

/-! ### Step 2: Long laws (`WordLaw 6 m₀`, including law (4) and tests) and long masks -/

/-- Special indices in `Fin 22` reserved for Part 3 paths:
`0 = exch`, `1 = x`, `2 = s_L`, `3 = s_R`, `4 = b_L`, `5 = b_R`, `6..21 = D_0..D_{15}`. -/
def spExch : Fin 22 := ⟨0, by decide⟩
def spX : Fin 22 := ⟨1, by decide⟩
def spSL : Fin 22 := ⟨2, by decide⟩
def spSR : Fin 22 := ⟨3, by decide⟩
def spBL : Fin 22 := ⟨4, by decide⟩
def spBR : Fin 22 := ⟨5, by decide⟩
def spD (y : Fin 16) : Fin 22 := ⟨6 + y.val, by omega⟩

def spBSelf : Side → Fin 22 | .L => spBL | .R => spBR
def spBOther : Side → Fin 22 | .L => spBR | .R => spBL
def spSSelf : Side → Fin 22 | .L => spSL | .R => spSR

/-- Incoming `H`-family from `p` on label `i` at line vertex `a`. -/
@[reducible] def inFamFromP (i : Vertex) (a : Fin 13) : InFamIdx :=
  ⟨⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩, a⟩

/-- Split of a multi-step interval `J` at cut `k : Fin (J.1.len - 1)` into earlier `J₁` and later `J₂`. -/
def splitEarlier (J : MultiInterval) (k : Fin (J.1.len - 1)) : StepInterval :=
  ⟨J.1.start, k.val + 1, by omega, by have := J.1.hbound; omega⟩

def splitLater (J : MultiInterval) (k : Fin (J.1.len - 1)) : StepInterval :=
  ⟨⟨J.1.start.val + k.val + 1, by have := J.1.hbound; have := k.isLt; omega⟩, J.1.len - (k.val + 1),
    by have := k.isLt; omega,
    by change J.1.start.val + k.val + 1 + (J.1.len - (k.val + 1)) ≤ 12
       have := J.1.hbound; have := k.isLt; omega⟩

/-- Extra-definition `WordLaw 6 m₀` for each `ExtraDefIdx`. -/
noncomputable def extraDefWord (e : ExtraDefIdx) : WordLaw 6 m₀ :=
  let yTag := tagExtra e
  match e with
  | .gaPStar a =>
      WordLaw.sub (word6 [yTag]) (word6 [tagStep (.singleton a), tagProj .star])
  | .transC f step =>
      let prev : Tag m₀ :=
        if h : step.val = 0 then tagCol f else tagExtra (.transC f ⟨step.val - 1, by omega⟩)
      WordLaw.subSum (word6 [yTag])
        (fun ij : Fin m₀ × Fin m₀ ↦ word6 [tagX step ij.1, tagF step ij.2, prev, tagX step ij.1, tagF step ij.2])
  | .transG a step =>
      let prev : Tag m₀ :=
        if h : step.val = 0 then tagExtra (.gaPStar a) else tagExtra (.transG a ⟨step.val - 1, by omega⟩)
      WordLaw.subSum (word6 [yTag])
        (fun ij : Fin m₀ × Fin m₀ ↦ word6 [tagX step ij.1, tagF step ij.2, prev, tagX step ij.1, tagF step ij.2])
  | .eTerm a =>
      WordLaw.sub (word6 [yTag])
        (word6 [tagRow (inFamFromP a.1 ⟨1, by decide⟩), tagMoveOp spExch, tagProj .star])
  | .eRow =>
      WordLaw.subSum (word6 [yTag]) (fun a : { a : Vertex // a ≠ .p } ↦ word6 [tagExtra (.eTerm a)])
  | .qOp fam =>
      match fam with
      | Sum.inl (Sum.inl s) => WordLaw.sub (word6 [yTag]) (word6 [tagMoveOp spX, tagScalar s, tagProj .star])
      | Sum.inl (Sum.inr f) => WordLaw.sub (word6 [yTag]) (word6 [tagMoveOp spX, tagRow f])
      | Sum.inr (Sum.inl f) => WordLaw.sub (word6 [yTag]) (word6 [tagMoveOp spX, tagExtra (.transC f ⟨25, by decide⟩)])
      | Sum.inr (Sum.inr a) => WordLaw.sub (word6 [yTag]) (word6 [tagMoveOp spX, tagExtra (.transG a ⟨25, by decide⟩)])
  | .lrScalar side =>
      let s0 : Fin 12 := ⟨0, by decide⟩
      let wSelf := word6 [tagMoveOp (spBSelf side), tagF (slotPos1 s0) yTag.1, tagF (slotPos2 s0) yTag.2,
        tagStep (.singleton s0), tagRow (inFamFromP .p ⟨0, by decide⟩)]
      let wId := word6 [tagMoveOp (spSSelf side), tagProj .star, tagLabelProj .p]
      let wE := word6 [tagMoveOp (spBOther side), tagExtra .eRow]
      WordLaw.subTwoAddOne (word6 [yTag]) wSelf wId wE
  | .lrE side y =>
      let s0 : Fin 12 := ⟨0, by decide⟩
      let wSelf := word6 [tagMoveOp (spBSelf side), tagF (slotPos1 s0) yTag.1, tagF (slotPos2 s0) yTag.2,
        tagStep (.singleton s0), tagRow (inFamFromP .p ⟨0, by decide⟩)]
      let wE := word6 [tagMoveOp (spD y), tagExtra .eRow]
      WordLaw.subTwo (word6 [yTag]) wSelf wE
  | .lrQ side y fam =>
      let s0 : Fin 12 := ⟨0, by decide⟩
      let qTag := tagExtra (.qOp fam)
      let wSelf := word6 [tagMoveOp (spBSelf side), tagF (slotPos1 s0) yTag.1, tagF (slotPos2 s0) yTag.2,
        tagStep (.singleton s0), tagRow (inFamFromP .p ⟨0, by decide⟩)]
      let wQ := word6 [tagMoveOp (spD y), tagF (slotPos1 s0) qTag.1, tagF (slotPos2 s0) qTag.2,
        tagStep (.singleton s0), tagRow (inFamFromP fam.srcLabel ⟨0, by decide⟩)]
      WordLaw.subTwo (word6 [yTag]) wSelf wQ
  | .lrG side y fam =>
      let s0 : Fin 12 := ⟨0, by decide⟩
      let wSelf := word6 [tagMoveOp (spBSelf side), tagF (slotPos1 s0) yTag.1, tagF (slotPos2 s0) yTag.2,
        tagStep (.singleton s0), tagRow (inFamFromP .p ⟨0, by decide⟩)]
      let wG : Fin 6 → Tag m₀ :=
        match fam with
        | .pOutside w i β =>
            have hwOut : w.1.isOutside = true := by
              rcases w.2 with h | h | h <;> simp [h, Vertex.isOutside, Vertex.isLine]
            have hlt : level Vertex.p < level w.1 := by
              rcases w.2 with h | h | h <;> simp [h, Vertex.level]
            let s : ScalarArrowIdx := .outside ⟨.p, rfl⟩ ⟨w.1, hwOut⟩ hlt i (.common ()) β
            word6 [tagMoveOp (spD y), tagScalar s, tagProj .star]
        | .pExtra a =>
            let s : ScalarArrowIdx := .extraIn ⟨.p, Or.inl rfl⟩ a
            word6 [tagMoveOp (spD y), tagScalar s, tagProj .star]
        | .pInH i a =>
            word6 [tagMoveOp (spD y), tagRow (inFamFromP i a)]
      WordLaw.subTwo (word6 [yTag]) wSelf wG

/-- Helper: reconstruct a `PosVec m₀` with prescribed values on `activePos I` (4 positions)
and `(auxPos1, auxPos2)` (2 positions) for a short interval `I`. -/
def shortLaw4PosVec (I : ShortInterval) (xy : (Fin 4 → Fin m₀) × (Fin 2 → Fin m₀)) : PosVec m₀ :=
  fun p ↦
    if h1 : 2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + 4 then
      xy.1 ⟨p.val - 2 * I.1.start.val, by omega⟩
    else if p = auxPos1 then xy.2 ⟨0, by decide⟩
    else if p = auxPos2 then xy.2 ⟨1, by decide⟩
    else ⟨0, m₀_pos⟩

/-- The 6-letter diagonal word `D_x D'_y` on short interval `I` for law (4). -/
noncomputable def shortLaw4Word (I : ShortInterval) (xy : (Fin 4 → Fin m₀) × (Fin 2 → Fin m₀)) :
    Fin 6 → Tag m₀ :=
  let s := 2 * I.1.start.val
  have hs : s + 4 ≤ 24 := by have := I.1.hbound; have := I.2; omega
  word6 [tagD ⟨s, by omega⟩ (xy.1 ⟨0, by decide⟩),
         tagD ⟨s + 1, by omega⟩ (xy.1 ⟨1, by decide⟩),
         tagD ⟨s + 2, by omega⟩ (xy.1 ⟨2, by decide⟩),
         tagD ⟨s + 3, by omega⟩ (xy.1 ⟨3, by decide⟩),
         tagD auxPos1 (xy.2 ⟨0, by decide⟩),
         tagD auxPos2 (xy.2 ⟨1, by decide⟩)]

/-- Structural long-law word table (`WordLaw 6 m₀`). -/
noncomputable def longStructLawWord : LongStructSlot b₀ m₀ → WordLaw 6 m₀
  | Sum.inl (Sum.inl s, p, u) =>
      WordLaw.sub (word6 [tagScalar s, tagPosUnit p u]) (word6 [tagPosUnit p u, tagScalar s])
  | Sum.inl (Sum.inr J, p, u) =>
      if p ∉ J.activePos then
        WordLaw.sub (word6 [tagStep J, tagPosUnit p u]) (word6 [tagPosUnit p u, tagStep J])
      else zeroWordLaw 6 m₀
  | Sum.inr (.scalarSupport s) =>
      WordLaw.sub (word6 [tagScalar s]) (word6 [tagLabelProj s.tgt, tagScalar s, tagLabelProj s.src])
  | Sum.inr (.scalarCommConst0 s c) =>
      if c.isUniformConst then
        WordLaw.sub (word6 [tagScalar s, namedTagEmb (Sum.inl c)])
          (word6 [namedTagEmb (Sum.inl c), tagScalar s])
      else zeroWordLaw 6 m₀
  | Sum.inr (.scalarCommBlock s blk) =>
      WordLaw.sub (word6 [tagScalar s, namedTagEmb (Sum.inr (Sum.inr blk))])
        (word6 [namedTagEmb (Sum.inr (Sum.inr blk)), tagScalar s])
  | Sum.inr (.rowSupport f) =>
      WordLaw.sub (word6 [tagRow f])
        (word6 [tagProj .star, tagLabelProj (.line f.a), tagRow f, tagLabelProj f.base.v.1])
  | Sum.inr (.colSupport f) =>
      WordLaw.sub (word6 [tagCol f])
        (word6 [tagLabelProj f.base.w.1, tagCol f, tagLabelProj (.line f.a), tagProj .star])
  | Sum.inr (.stepSingSupport a) =>
      WordLaw.sub (word6 [tagStep (.singleton a)])
        (word6 [tagLabelProj (.line a.succ), tagStep (.singleton a),
          tagLabelProj (.line a.castSucc), tagProj (.slot a)])
  | Sum.inr (.stepSplit J k) =>
      WordLaw.sub (word6 [tagStep J.1])
        (word6 [tagStep (splitLater J k), tagStep (splitEarlier J k)])
  | Sum.inr (.stepMultiEnd J) =>
      WordLaw.sub (word6 [tagStep J.1])
        (word6 [tagLabelProj J.1.tgt, tagStep J.1, tagLabelProj J.1.src])
  | Sum.inr (.stepMultiInput J a) =>
      if J.1.hasSlot a then
        WordLaw.sub (word6 [tagStep J.1, tagProj (.slot a)]) (word6 [tagStep J.1])
      else zeroWordLaw 6 m₀
  | Sum.inr (.stepCommProj J P) =>
      if Disjoint P.support J.activePos then
        WordLaw.sub (word6 [tagStep J, tagProj P]) (word6 [tagProj P, tagStep J])
      else zeroWordLaw 6 m₀
  | Sum.inr (.stepCommAuxR J c) =>
      let rTag := match c with | none => tagOpRFull | some c' => tagOpR c'
      WordLaw.sub (word6 [tagStep J, rTag]) (word6 [rTag, tagStep J])
  | Sum.inr (.stepCommDisjL J j) =>
      if (⟨j.val, by omega⟩ : Fin 26) ∉ J.activePos then
        WordLaw.sub (word6 [tagStep J, tagOpL j]) (word6 [tagOpL j, tagStep J])
      else zeroWordLaw 6 m₀
  | Sum.inr (.stepCommDisjU J a c) =>
      if !J.hasSlot a then
        let uTag := match c with | none => tagOpUSlot a | some c' => tagOpU a c'
        WordLaw.sub (word6 [tagStep J, uTag]) (word6 [uTag, tagStep J])
      else zeroWordLaw 6 m₀
  | Sum.inr (.stepCommDisjLPre J I k) =>
      if I.1.isDisjoint J then
        WordLaw.sub (word6 [tagStep J, tagOpLPrefix I k]) (word6 [tagOpLPrefix I k, tagStep J])
      else zeroWordLaw 6 m₀
  | Sum.inr (.stepCommDisjBlk J I r k) =>
      if I.1.isDisjoint J then
        WordLaw.sub (word6 [tagStep J, tagBlock I r k]) (word6 [tagBlock I r k, tagStep J])
      else zeroWordLaw 6 m₀
  | Sum.inr (.extraDefLaw e) => extraDefWord e
  | Sum.inr (.shortMaskLaw4 I r s) =>
      let Iline : LineInterval := ⟨I.1, Or.inl I.2⟩
      WordLaw.subPred (word6 [tagMaskZ Iline r s])
        (fun xy ↦ shortMask I r s (shortLaw4PosVec I xy))
        (shortLaw4Word I)

/-- Result tag (or `none` for zero) of each `K`-product test `TestKIdx`. -/
noncomputable def testKResultTag? : TestKIdx → Option (Tag m₀)
  | .dd s₂ s₁ h =>
      match (s₂.toKUnit m₀).comp? (h ▸ s₁.toKUnit m₀) with
      | none => none
      | some e => scalarTag? (lt_trans (h ▸ s₁.level_lt) s₂.level_lt) e
  | .b_d f s h =>
      match s with
      | .outside v w hvw i α β =>
          if hi : i = f.base.label then
            have hwv : w.1 = f.base.v.1 := h
            if (hwv ▸ hi ▸ β) = f.base.srcCoord then
              have hvIn : v.1 = .p ∨ v.1 = .o := by
                rcases f.base.v.2 with hfv | hfv
                · exfalso
                  have hlt : level v.1 < level Vertex.p := by rw [← hfv, ← hwv]; exact hvw
                  exact Nat.not_lt_zero _ hlt
                · have hlt : (level v.1).val < 1 := by
                    have h1 : level v.1 < level Vertex.o := by rw [← hfv, ← hwv]; exact hvw
                    exact h1
                  have hv0 : level v.1 = 0 := Fin.ext (by omega)
                  exact Or.inl (Vertex.level_eq_zero_iff.mp hv0)
              some (tagRow ⟨⟨⟨v.1, hvIn⟩, f.base.label, hi ▸ α⟩, f.a⟩)
            else none
          else none
      | .extraIn _ _ => none
      | .extraOut _ _ => none
  | .d_c s f h =>
      match s with
      | .outside v w hvw i α β =>
          if hi : f.base.label = i then
            have hfv : f.base.w.1 = v.1 := h
            if (hfv ▸ hi ▸ f.base.dstCoord) = α then
              have hwOut : w.1 = .q ∨ w.1 = .t := by
                rcases f.base.w.2 with hfw | hfw
                · have hlt : 3 < (level w.1).val := by
                    have h1 : level Vertex.q < level w.1 := by rw [← hfw, hfv]; exact hvw
                    exact h1
                  have hw4 : level w.1 = 4 := Fin.ext (by have := (level w.1).isLt; omega)
                  exact Or.inr (Vertex.level_eq_four_iff.mp hw4)
                · exfalso
                  have hlt : 4 < (level w.1).val := by
                    have h1 : level Vertex.t < level w.1 := by rw [← hfw, hfv]; exact hvw
                    exact h1
                  have := (level w.1).isLt
                  omega
              some (tagCol ⟨f.a, ⟨⟨w.1, hwOut⟩, f.base.label, hi.symm ▸ β⟩⟩)
            else none
          else none
      | .extraIn _ _ => none
      | .extraOut _ _ => none
  | .c_b c b _ =>
      if h : b.base.label = c.base.label then
        have hlt : level b.base.v.1 < level c.base.w.1 :=
          lt_trans (b.base.v.level_lt_line b.a) (c.base.w.line_lt_level b.a)
        some (tagScalar (.outside ⟨b.base.v.1, b.base.v.isOutside⟩ ⟨c.base.w.1, c.base.w.isOutside⟩
          hlt b.base.label b.base.srcCoord (h.symm ▸ c.base.dstCoord)))
      else none
  | .c_exIn _ _ _ _ => none
  | .exOut_b _ _ _ _ => none

/-- Left-hand two-tag product of each `TestKIdx`. -/
noncomputable def testKLeftTags : TestKIdx → Tag m₀ × Tag m₀
  | .dd s₂ s₁ _ => (tagScalar s₂, tagScalar s₁)
  | .b_d f s _ => (tagRow f, tagScalar s)
  | .d_c s f _ => (tagScalar s, tagCol f)
  | .c_b c b _ => (tagCol c, tagRow b)
  | .c_exIn c v a _ => (tagCol c, tagScalar (.extraIn v a))
  | .exOut_b a w b _ => (tagScalar (.extraOut a w), tagRow b)

/-- Test long-law word table (`WordLaw 6 m₀`). -/
noncomputable def longTestLawWord : LongTestSlot b₀ m₀ → WordLaw 6 m₀
  | Sum.inl (a, base, κ) =>
      if isConstTag κ then
        let wL := word6 [tagF (slotPos1 a) κ.1, tagF (slotPos2 a) κ.2,
          tagStep (.singleton a), tagRow ⟨base, a.castSucc⟩]
        match decodeTag κ with
        | none => WordLaw.singlePos wL
        | some (Sum.inl (.labelProj w)) =>
            if w = base.label then
              WordLaw.sub wL (word6 [tagRow ⟨base, a.succ⟩])
            else WordLaw.singlePos wL
        | some _ =>
            WordLaw.sub wL (word6 [tagRow ⟨base, a.succ⟩, κ])
      else zeroWordLaw 6 m₀
  | Sum.inr (.testK t) =>
      let p := testKLeftTags t
      match testKResultTag? t with
      | none => WordLaw.singlePos (word6 [p.1, p.2])
      | some res => WordLaw.sub (word6 [p.1, p.2]) (word6 [res])
  | Sum.inr (.testStepExtraIn a v) =>
      WordLaw.singlePos (word6 [tagStep (.singleton a), tagScalar (.extraIn v a.castSucc)])
  | Sum.inr (.testStepExtraOut a w) =>
      WordLaw.singlePos (word6 [tagScalar (.extraOut a.succ w), tagStep (.singleton a)])
  | Sum.inr (.testLineBlock I r) =>
      WordLaw.singlePos (word6 [tagBlockQ I r, tagStep I.1])

/-- Complete long-law word table (`WordLaw 6 m₀`) for every `LongLawSlot b₀ m₀`. -/
noncomputable def longLawWord : LongLawSlot b₀ m₀ → WordLaw 6 m₀
  | Sum.inl s => longStructLawWord s
  | Sum.inr s => longTestLawWord s

/-- Step 2 result: the 0-1 diagonal mask `N_{I, r, ±}` on every long interval `I`. -/
noncomputable def longMask (I : LongInterval) (r : Fin b₀) (s : Bool) (x : PosVec m₀) : Bool :=
  match decodeLongRow r (posToAuxTag x) with
  | none => false
  | some slot =>
      let w : Fin 6 → Tag m₀ := fun k ↦ posToWord I.1 x ⟨k.val, by rw [I.2]; exact k.isLt⟩
      let c := longLawWord slot w
      if s then c.isPos else c.isNeg

lemma longMask_indep (I : LongInterval) (r : Fin b₀) (s : Bool) {p : Fin 26}
    (hp : p ∉ I.1.activePos) (hp1 : p ≠ auxPos1) (hp2 : p ≠ auxPos2) (x : PosVec m₀) (i : Fin m₀) :
    longMask I r s (Function.update x p i) = longMask I r s x := by
  have haux : posToAuxTag (Function.update x p i) = posToAuxTag x := by
    simp [posToAuxTag, Function.update_of_ne hp1.symm, Function.update_of_ne hp2.symm]
  have hword : posToWord I.1 (Function.update x p i) = posToWord I.1 x := by
    funext k
    have hne1 : slotPos1 ⟨I.1.start.val + k.val, by have := I.1.hbound; omega⟩ ≠ p := by
      intro h; apply hp; rw [← h]
      simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1]
      omega
    have hne2 : slotPos2 ⟨I.1.start.val + k.val, by have := I.1.hbound; omega⟩ ≠ p := by
      intro h; apply hp; rw [← h]
      simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos2]
      omega
    simp [posToWord, Function.update_of_ne hne1, Function.update_of_ne hne2]
  unfold longMask
  rw [haux, hword]

/-- Unified 0-1 diagonal mask `N_{I, r, ±}` on any `LineInterval` (short or long). -/
noncomputable def lineMask (I : LineInterval) (r : Fin b₀) (s : Bool) (x : PosVec m₀) : Bool :=
  if h2 : I.1.len = 2 then shortMask ⟨I.1, h2⟩ r s x
  else longMask ⟨I.1, I.2.resolve_left h2⟩ r s x

lemma lineMask_indep (I : LineInterval) (r : Fin b₀) (s : Bool) {p : Fin 26}
    (hp : p ∉ I.1.activePos) (hp1 : p ≠ auxPos1) (hp2 : p ≠ auxPos2) (x : PosVec m₀) (i : Fin m₀) :
    lineMask I r s (Function.update x p i) = lineMask I r s x := by
  unfold lineMask
  split_ifs with h2
  · exact shortMask_indep ⟨I.1, h2⟩ r s hp hp1 hp2 x i
  · exact longMask_indep ⟨I.1, I.2.resolve_left h2⟩ r s hp hp1 hp2 x i

end GorensteinSymmetry.Part1
