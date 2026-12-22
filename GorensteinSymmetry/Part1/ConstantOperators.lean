module

public import GorensteinSymmetry.Part1.PositionOperators
public import GorensteinSymmetry.Part1.LineLaws

/-! # Realization of the constant operators -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

section ConcreteMatrices

variable (k : Type u) [Field k]

/-- Matrix of a single position unit `PosUnitKind m₀` at position `p`. -/
noncomputable def posUnitKindMat (p : Fin 26) : PosUnitKind m₀ → PosMat k m₀
  | .d i => posD p i
  | .x i => posX m₀_pos p i.1
  | .f i => posF m₀_pos p i.1

/-- Matrix of `Z_{I, r, ±}`, `ZR`, `LZR`, `ULZR`, `Q_{I, r}` over `k`. -/
noncomputable def maskZMat (I : LineInterval) (r : Fin b₀) (s : Bool) : PosMat k m₀ :=
  diagMask (lineMask I r s)

noncomputable def zrMat (I : LineInterval) (r : Fin b₀) (s : Bool) : PosMat k m₀ :=
  maskZMat k I r s * opRFull m₀_pos

noncomputable def lzrMat (I : LineInterval) (r : Fin b₀) (s : Bool) : PosMat k m₀ :=
  opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len) (by have := I.1.hbound; omega) * zrMat k I r s

noncomputable def ulzrMat (I : LineInterval) (r : Fin b₀) (s : Bool) : PosMat k m₀ :=
  opUSlot m₀_pos I.1.start * lzrMat k I r s

noncomputable def blockQMat (I : LineInterval) (r : Fin b₀) : PosMat k m₀ :=
  ulzrMat k I r true - ulzrMat k I r false

noncomputable def blockKindMat (I : LineInterval) (r : Fin b₀) : BlockKind → PosMat k m₀
  | .maskZ s => maskZMat k I r s
  | .zr s => zrMat k I r s
  | .lzr s => lzrMat k I r s
  | .ulzr s => ulzrMat k I r s
  | .blockQ => blockQMat k I r

/-- Step 3: Concrete minor-inverse data over `k` for each multi-step interval `J`. -/
noncomputable def minorData (J : MultiInterval) :
    BlockMinorData k m₀ (StackSub J × Fin b₀) (fun p ↦ blockQMat k p.1.1 p.2) :=
  Classical.choice (exists_block_minor_inverse (k := k) (fun p : StackSub J × Fin b₀ ↦ blockQMat k p.1.1 p.2))

noncomputable def minorKindMat (J : MultiInterval) (sub : StackSub J) (r : Fin b₀) :
    MinorKind → PosMat k m₀
  | .P => diagMask ((minorData k J).maskP (sub, r))
  | .M => (minorData k J).M (sub, r)
  | .C0 => (minorData k J).C0 (sub, r)
  | .PQ => (minorData k J).PQ (sub, r)
  | .RM => (minorData k J).RM (sub, r)
  | .MC => (minorData k J).MC (sub, r)
  | .MQ => (minorData k J).MQ (sub, r)

/-- Constant action on `(b, m)`-independent named tags. -/
noncomputable def const0Mat (i : Vertex) : NamedTagConst0 → PosMat k m₀
  | .u => 1
  | .proj P => projZeroSet m₀_pos P.support
  | .moveOpPre idx step => moveOpPrefix two_le_m₀ idx (step.val + 1) (by omega)
  | .labelProj v => if v = i then 1 else 0
  | .opL j => opL m₀_pos ⟨j.val, by omega⟩
  | .opR c => opR m₀_pos (if c.val = 0 then auxPos1 else auxPos2)
  | .opRFull => opRFull m₀_pos
  | .opU a c =>
      if c.val = 0 then opU m₀_pos (slotPos1 a) auxPos1 else opU m₀_pos (slotPos2 a) auxPos2
  | .opUSlot a => opUSlot m₀_pos a
  | .opLPrefix I step =>
      opLRange m₀_pos (2 * I.1.start.val) (step.val + 1) (by have := I.1.hbound; omega)
  | .minorR0 J => diagMask (minorData k J).maskR0
  | .minorN J => (minorData k J).N
  | .scalarVar _ => 0
  | .rowVar _ => 0
  | .colVar _ => 0
  | .stepVar _ => 0
  | .extraDef _ => 0

/-- Constant action on named tags `NamedTag b₀ m₀`. -/
noncomputable def constNamedMat (i : Vertex) : NamedTag b₀ m₀ → PosMat k m₀
  | Sum.inl c => const0Mat k i c
  | Sum.inr (Sum.inl (p, u)) => posUnitKindMat k p u
  | Sum.inr (Sum.inr (r, Sum.inl (I, bk))) => blockKindMat k I r bk
  | Sum.inr (Sum.inr (r, Sum.inr ⟨J, sub, mk⟩)) => minorKindMat k J sub r mk

/-- Step 4: Concrete constant action `ρ_i(κ)` on `PosVec m₀` for every label `i` and tag `κ`.
(Unused tags and variable tags evaluate to `0`; only constant tags are used in `(1)`.) -/
noncomputable def constPosMat (i : Vertex) (y : Tag m₀) : PosMat k m₀ :=
  match decodeTag y with
  | none => 0
  | some t => constNamedMat k i t

/-- Constant action `ρ_i(κ)` transported to `HMat k m₀ = Matrix (HIdx m₀) (HIdx m₀) k`. -/
noncomputable def constAction (i : Vertex) (y : Tag m₀) : HMat k m₀ :=
  posMatEquivHMat k m₀ (constPosMat k i y)

lemma constAction_apply (i : Vertex) (y : Tag m₀) (h₁ h₂ : HIdx m₀) :
    constAction k i y h₁ h₂ = constPosMat k i y (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂) := by
  unfold constAction posMatEquivHMat
  simp

lemma constPosMat_namedTagEmb (i : Vertex) (t : NamedTag b₀ m₀) :
    constPosMat k i (namedTagEmb t) = constNamedMat k i t := by
  unfold constPosMat
  rw [decodeTag_namedTagEmb]

@[simp]
lemma constPosMat_tagU (i : Vertex) : constPosMat k i tagU = 1 := by
  rw [tagU, ← namedTagEmb_u, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagPosUnit (i : Vertex) (p : Fin 26) (u : PosUnitKind m₀) :
    constPosMat k i (tagPosUnit p u) = posUnitKindMat k p u := by
  rw [tagPosUnit, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagD (i : Vertex) (p : Fin 26) (r : Fin m₀) :
    constPosMat k i (tagD p r) = posD p r := by
  rw [tagD, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagX (i : Vertex) (p : Fin 26) (r : Fin m₀) :
    constPosMat k i (tagX p r) = posX m₀_pos p r := by
  unfold tagX
  split_ifs with h
  · have hr : r = ⟨0, m₀_pos⟩ := Fin.ext h
    subst hr
    rw [constPosMat_tagD, posX_zero]
  · rw [constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagF (i : Vertex) (p : Fin 26) (r : Fin m₀) :
    constPosMat k i (tagF p r) = posF m₀_pos p r := by
  unfold tagF
  split_ifs with h
  · have hr : r = ⟨0, m₀_pos⟩ := Fin.ext h
    subst hr
    rw [constPosMat_tagD, posF_zero]
  · rw [constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagProj (i : Vertex) (P : ProjTag) :
    constPosMat k i (tagProj P) = projZeroSet m₀_pos P.support := by
  rw [tagProj, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagAllProj (i : Vertex) (P : AllProjTag) :
    constPosMat k i (tagAllProj P) = projZeroSet m₀_pos P.support := by
  cases P with
  | inl p => rw [tagAllProj, constPosMat_tagD, AllProjTag.support, projZeroSet_singleton]
  | inr P => exact constPosMat_tagProj k i P

lemma constPosMat_tagLabelProj (i v : Vertex) :
    constPosMat k i (tagLabelProj v) = if v = i then 1 else 0 := by
  rw [tagLabelProj, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagOpL (i : Vertex) (j : Fin 24) :
    constPosMat k i (tagOpL j) = opL m₀_pos ⟨j.val, by omega⟩ := by
  rw [tagOpL, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagOpR (i : Vertex) (c : Fin 2) :
    constPosMat k i (tagOpR c) = opR m₀_pos (if c.val = 0 then auxPos1 else auxPos2) := by
  rw [tagOpR, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagOpRFull (i : Vertex) :
    constPosMat k i tagOpRFull = opRFull m₀_pos := by
  rw [tagOpRFull, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagOpU (i : Vertex) (a : Fin 12) (c : Fin 2) :
    constPosMat k i (tagOpU a c) =
      if c.val = 0 then opU m₀_pos (slotPos1 a) auxPos1 else opU m₀_pos (slotPos2 a) auxPos2 := by
  rw [tagOpU, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagOpUSlot (i : Vertex) (a : Fin 12) :
    constPosMat k i (tagOpUSlot a) = opUSlot m₀_pos a := by
  rw [tagOpUSlot, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagOpLPrefix (i : Vertex) (I : LineInterval) (step : Fin (2 * I.1.len)) :
    constPosMat k i (tagOpLPrefix I step) =
      opLRange m₀_pos (2 * I.1.start.val) (step.val + 1) (by have := I.1.hbound; omega) := by
  rw [tagOpLPrefix, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagOpLInterval (i : Vertex) (I : LineInterval) :
    constPosMat k i (tagOpLInterval I) =
      opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len) (by have := I.1.hbound; omega) := by
  rw [tagOpLInterval, constPosMat_tagOpLPrefix]
  have hlen : 2 * I.1.len - 1 + 1 = 2 * I.1.len := by have := I.1.hpos; omega
  congr 1

lemma constPosMat_tagBlock (i : Vertex) (I : LineInterval) (r : Fin b₀) (bk : BlockKind) :
    constPosMat k i (tagBlock I r bk) = blockKindMat k I r bk := by
  rw [tagBlock, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagMinorR0 (i : Vertex) (J : MultiInterval) :
    constPosMat k i (tagMinorR0 J) = diagMask (minorData k J).maskR0 := by
  rw [tagMinorR0, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagMinorN (i : Vertex) (J : MultiInterval) :
    constPosMat k i (tagMinorN J) = (minorData k J).N := by
  rw [tagMinorN, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagMinor (i : Vertex) (J : MultiInterval) (sub : StackSub J) (r : Fin b₀)
    (mk : MinorKind) :
    constPosMat k i (tagMinor J sub r mk) = minorKindMat k J sub r mk := by
  rw [tagMinor, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagMoveOpPre (i : Vertex) (idx : Fin 22) (step : Fin 5) :
    constPosMat k i (tagMoveOpPre idx step) =
      moveOpPrefix two_le_m₀ idx (step.val + 1) (by omega) := by
  rw [tagMoveOpPre, constPosMat_namedTagEmb]; rfl

lemma constPosMat_tagMoveOp (i : Vertex) (idx : Fin 22) :
    constPosMat k i (tagMoveOp idx) = moveOpMat two_le_m₀ idx := by
  rw [tagMoveOp, constPosMat_tagMoveOpPre]; rfl

/-- Uniformity of `constPosMat` on every uniform constant tag (`y` not a `labelProj`). -/
lemma constPosMat_uniform (i j : Vertex) {y : Tag m₀} (hy : isUniformConstTag y = true) :
    constPosMat k i y = constPosMat k j y := by
  unfold isUniformConstTag at hy
  unfold constPosMat
  cases hdec : decodeTag y with
  | none => rfl
  | some t =>
    rw [hdec] at hy
    dsimp only
    cases t with
    | inl c =>
      cases c with
      | labelProj _ => simp [NamedTag.isUniformConst, NamedTagConst0.isUniformConst] at hy
      | _ => rfl
    | inr t' =>
      rcases t' with ⟨p, u⟩ | ⟨r, s⟩
      · rfl
      · cases s <;> rfl

/-- Evaluation of `word2` and `word2_1` under `evalWordMonoid (constPosMat k i)`. -/
lemma evalWordMonoid_constPosMat_word2 (i : Vertex) (a b : Tag m₀) :
    evalWordMonoid (constPosMat k i) (word2 a b) = constPosMat k i a * constPosMat k i b := by
  rw [word2, evalWordMonoid_padRight m₀_pos _ (constPosMat_tagU k i) 2 [a, b] (by simp)]
  simp

lemma evalWordMonoid_constPosMat_word2_1 (i : Vertex) (a : Tag m₀) :
    evalWordMonoid (constPosMat k i) (word2_1 a) = constPosMat k i a := by
  rw [word2_1, evalWordMonoid_padRight m₀_pos _ (constPosMat_tagU k i) 2 [a] (by simp)]
  simp

/-- Helper: `posUnitKindMat` satisfies `posUnitProd?`. -/
lemma posUnitKindMat_mul_same (p : Fin 26) (u₁ u₂ : PosUnitKind m₀) :
    match posUnitProd? m₀_pos u₁ u₂ with
    | none => True
    | some none => posUnitKindMat k p u₁ * posUnitKindMat k p u₂ = 0
    | some (some u₃) => posUnitKindMat k p u₁ * posUnitKindMat k p u₂ = posUnitKindMat k p u₃ := by
  cases u₁ with
  | d i =>
    cases u₂ with
    | d j =>
      simp only [posUnitProd?, posUnitKindMat, posD, posUnit_mul_same]
      by_cases h : i = j <;> simp [h]
    | x j =>
      simp only [posUnitProd?, posUnitKindMat, posD, posX, posUnit_mul_same]
      by_cases h : i = j.1 <;> simp [h]
    | f j =>
      simp only [posUnitProd?, posUnitKindMat, posD, posF, posUnit_mul_same]
      by_cases h : i.val = 0
      · have hi : i = ⟨0, m₀_pos⟩ := Fin.ext h
        simp [hi]
      · have hi : i ≠ ⟨0, m₀_pos⟩ := fun heq ↦ h (congrArg Fin.val heq)
        simp only [h, hi, ↓reduceIte]
  | x i =>
    cases u₂ with
    | d j =>
      simp only [posUnitProd?, posUnitKindMat, posX, posD, posUnit_mul_same]
      by_cases h : j.val = 0
      · have hj : ⟨0, m₀_pos⟩ = j := Fin.ext h.symm
        simp [h, hj]
      · have hj : (⟨0, m₀_pos⟩ : Fin m₀) ≠ j := fun heq ↦ h (congrArg Fin.val heq.symm)
        simp [h, hj]
    | x j =>
      simp only [posUnitProd?, posUnitKindMat, posX, posUnit_mul_same]
      have hne : (⟨0, m₀_pos⟩ : Fin m₀) ≠ j.1 := fun heq ↦ j.2 (congrArg Fin.val heq.symm)
      simp [hne]
    | f _ => trivial
  | f i =>
    cases u₂ with
    | d j =>
      simp only [posUnitProd?, posUnitKindMat, posF, posD, posUnit_mul_same]
      by_cases h : i.1 = j <;> simp [h]
    | x j =>
      simp only [posUnitProd?, posUnitKindMat, posF, posX, posD, posUnit_mul_same]
      by_cases h : i.1 = j.1 <;> simp [h]
    | f j =>
      simp only [posUnitProd?, posUnitKindMat, posF, posUnit_mul_same]
      have hne : i.1 ≠ ⟨0, m₀_pos⟩ := fun heq ↦ i.2 (congrArg Fin.val heq)
      simp [hne]

lemma posUnitKindMat_comm_of_ne {p₁ p₂ : Fin 26} (hne : p₁ ≠ p₂)
    (u₁ u₂ : PosUnitKind m₀) :
    posUnitKindMat k p₁ u₁ * posUnitKindMat k p₂ u₂ =
      posUnitKindMat k p₂ u₂ * posUnitKindMat k p₁ u₁ := by
  cases u₁ <;> cases u₂ <;> exact posUnit_comm_of_ne hne _ _ _ _

/-- Verification of `ShortLawM2` short laws on `constPosMat k i`. -/
theorem constPosMat_satisfies_shortLawM2 (i : Vertex) (s : ShortLawM2 m₀) :
    (shortLawM2Word s).eval (evalWordMonoid (constPosMat k i)) = 0 := by
  cases s with
  | slide y =>
    simp only [shortLawM2Word]
    by_cases hy : y = tagU
    · simp [hy, zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    · simp only [hy, ↓reduceIte]
      rw [WordLaw.eval_sub (word2_ne_of_left hy), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, constPosMat_tagU, mul_one, one_mul, sub_self]
  | unusedZero y =>
    simp only [shortLawM2Word]
    by_cases hu : isUnusedTag y = true
    · simp only [hu, ↓reduceIte, WordLaw.eval_singlePos, evalWordMonoid_constPosMat_word2_1]
      have hnone : decodeTag y = none := Option.isNone_iff_eq_none.mp hu
      unfold constPosMat; rw [hnone]
    · simp [hu, zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | samePosProd p u₁ u₂ =>
    simp only [shortLawM2Word]
    have hmul := posUnitKindMat_mul_same k p u₁ u₂
    cases hprod : posUnitProd? m₀_pos u₁ u₂ with
    | none => simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | some o =>
      rw [hprod] at hmul
      cases o with
      | none =>
        rw [WordLaw.eval_singlePos, evalWordMonoid_constPosMat_word2,
          constPosMat_tagPosUnit, constPosMat_tagPosUnit]
        exact hmul
      | some u₃ =>
        have hne : word2 (tagPosUnit p u₁) (tagPosUnit p u₂) ≠ word2_1 (tagPosUnit p u₃) := by
          apply Ne.symm
          apply word2_1_ne_word2_of_right
          rw [tagU, ← namedTagEmb_u, tagPosUnit]
          intro heq; exact absurd (namedTagEmb.injective heq) (by simp)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2,
          evalWordMonoid_constPosMat_word2_1, constPosMat_tagPosUnit,
          constPosMat_tagPosUnit, constPosMat_tagPosUnit, hmul, sub_self]
  | diffPosComm p u₁ u₂ =>
    simp only [shortLawM2Word]
    have hne_p : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hne_t : tagPosUnit p.1.1 u₁ ≠ tagPosUnit p.1.2 u₂ := fun h ↦ by
      have h1 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (namedTagEmb.injective h)))
      exact hne_p h1.1
    rw [WordLaw.eval_sub (word2_ne_of_left hne_t), evalWordMonoid_constPosMat_word2,
      evalWordMonoid_constPosMat_word2, constPosMat_tagPosUnit, constPosMat_tagPosUnit,
      posUnitKindMat_comm_of_ne k hne_p, sub_self]
  | labelProjComm v y =>
    simp only [shortLawM2Word]
    by_cases hy : isUniformConstTag y = true
    · simp only [hy, ↓reduceIte]
      have hne : tagLabelProj v ≠ y := by
        intro heq; subst heq
        unfold isUniformConstTag tagLabelProj at hy
        rw [decodeTag_namedTagEmb] at hy
        simp [NamedTag.isUniformConst, NamedTagConst0.isUniformConst] at hy
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, constPosMat_tagLabelProj]
      by_cases hvi : v = i <;> simp [hvi]
    · simp [hy, zeroWordLaw, WordLaw.eval, SignedCoeff.act]

/-- Verification of `ShortLawLinM` short laws on `constPosMat k i`. -/
theorem constPosMat_satisfies_shortLawLinM (i : Vertex) (s : ShortLawLinM b₀ m₀) :
    (shortLawLinMWord s).eval (evalWordMonoid (constPosMat k i)) = 0 := by
  cases s with
  | projCommUnit P p u =>
    simp only [shortLawLinMWord]
    by_cases hp : p ∉ P.support
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hne : tagProj P ≠ tagPosUnit p u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, constPosMat_tagProj, constPosMat_tagPosUnit]
      cases u <;> rw [posUnitKindMat] <;> simp [posD, posX, posF, projZeroSet_comm_posUnit m₀_pos hp]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | opLCommUnit j p u =>
    simp only [shortLawLinMWord]
    by_cases hp : p.val ≠ j.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hne : tagOpL j ≠ tagPosUnit p u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      have hnep : (⟨j.val, by omega⟩ : Fin 26) ≠ p := fun h ↦ hp (congrArg Fin.val h.symm)
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, constPosMat_tagOpL, constPosMat_tagPosUnit]
      cases u <;> rw [posUnitKindMat] <;> simp [posD, posX, posF, opL_comm_posUnit m₀_pos hnep]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | opRCommUnit c p u =>
    simp only [shortLawLinMWord]
    fin_cases c
    · change (if p ≠ auxPos1 then WordLaw.sub (word2 (tagOpR 0) (tagPosUnit p u))
          (word2 (tagPosUnit p u) (tagOpR 0)) else zeroWordLaw 2 m₀).eval
          (evalWordMonoid (constPosMat k i)) = 0
      by_cases hp : p ≠ auxPos1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        have hne : tagOpR 0 ≠ tagPosUnit p u := fun h ↦ by
          have := namedTagEmb.injective h; cases this
        rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
          evalWordMonoid_constPosMat_word2, constPosMat_tagOpR, constPosMat_tagPosUnit]
        change opR m₀_pos auxPos1 * posUnitKindMat k p u -
            posUnitKindMat k p u * opR m₀_pos auxPos1 = 0
        cases u <;> rw [posUnitKindMat] <;> simp [posD, posX, posF, opR_comm_posUnit m₀_pos hp.symm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    · change (if p ≠ auxPos2 then WordLaw.sub (word2 (tagOpR 1) (tagPosUnit p u))
          (word2 (tagPosUnit p u) (tagOpR 1)) else zeroWordLaw 2 m₀).eval
          (evalWordMonoid (constPosMat k i)) = 0
      by_cases hp : p ≠ auxPos2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        have hne : tagOpR 1 ≠ tagPosUnit p u := fun h ↦ by
          have := namedTagEmb.injective h; cases this
        rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
          evalWordMonoid_constPosMat_word2, constPosMat_tagOpR, constPosMat_tagPosUnit]
        change opR m₀_pos auxPos2 * posUnitKindMat k p u -
            posUnitKindMat k p u * opR m₀_pos auxPos2 = 0
        cases u <;> rw [posUnitKindMat] <;> simp [posD, posX, posF, opR_comm_posUnit m₀_pos hp.symm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | opRFullCommUnit p u =>
    simp only [shortLawLinMWord]
    by_cases hp : p ≠ auxPos1 ∧ p ≠ auxPos2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hne : tagOpRFull ≠ tagPosUnit p u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, constPosMat_tagOpRFull, constPosMat_tagPosUnit]
      have hcomm : ∀ i₁ i₂ : Fin m₀,
          opRFull (k := k) m₀_pos * posUnit p i₁ i₂ = posUnit p i₁ i₂ * opRFull m₀_pos := fun i₁ i₂ ↦ by
        rw [opRFull, Matrix.mul_assoc, opR_comm_posUnit m₀_pos hp.2.symm, ← Matrix.mul_assoc,
          opR_comm_posUnit m₀_pos hp.1.symm, Matrix.mul_assoc]
      cases u <;> rw [posUnitKindMat] <;> simp [posD, posX, posF, hcomm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | opUCommUnit a c p u =>
    simp only [shortLawLinMWord]
    fin_cases c
    · change (if p ≠ slotPos1 a ∧ p ≠ auxPos1 then WordLaw.sub (word2 (tagOpU a 0) (tagPosUnit p u))
          (word2 (tagPosUnit p u) (tagOpU a 0)) else zeroWordLaw 2 m₀).eval
          (evalWordMonoid (constPosMat k i)) = 0
      by_cases hp : p ≠ slotPos1 a ∧ p ≠ auxPos1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        have hne : tagOpU a 0 ≠ tagPosUnit p u := fun h ↦ by
          have := namedTagEmb.injective h; cases this
        rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
          evalWordMonoid_constPosMat_word2, constPosMat_tagOpU, constPosMat_tagPosUnit]
        change opU m₀_pos (slotPos1 a) auxPos1 * posUnitKindMat k p u -
            posUnitKindMat k p u * opU m₀_pos (slotPos1 a) auxPos1 = 0
        cases u <;> rw [posUnitKindMat] <;>
          simp [posD, posX, posF, opU_comm_posUnit m₀_pos hp.1.symm hp.2.symm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    · change (if p ≠ slotPos2 a ∧ p ≠ auxPos2 then WordLaw.sub (word2 (tagOpU a 1) (tagPosUnit p u))
          (word2 (tagPosUnit p u) (tagOpU a 1)) else zeroWordLaw 2 m₀).eval
          (evalWordMonoid (constPosMat k i)) = 0
      by_cases hp : p ≠ slotPos2 a ∧ p ≠ auxPos2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        have hne : tagOpU a 1 ≠ tagPosUnit p u := fun h ↦ by
          have := namedTagEmb.injective h; cases this
        rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
          evalWordMonoid_constPosMat_word2, constPosMat_tagOpU, constPosMat_tagPosUnit]
        change opU m₀_pos (slotPos2 a) auxPos2 * posUnitKindMat k p u -
            posUnitKindMat k p u * opU m₀_pos (slotPos2 a) auxPos2 = 0
        cases u <;> rw [posUnitKindMat] <;>
          simp [posD, posX, posF, opU_comm_posUnit m₀_pos hp.1.symm hp.2.symm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | opUSlotCommUnit a p u =>
    simp only [shortLawLinMWord]
    by_cases hp : p ≠ slotPos1 a ∧ p ≠ slotPos2 a ∧ p ≠ auxPos1 ∧ p ≠ auxPos2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hne : tagOpUSlot a ≠ tagPosUnit p u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, constPosMat_tagOpUSlot, constPosMat_tagPosUnit]
      have hcomm : ∀ i₁ i₂ : Fin m₀,
          opUSlot (k := k) m₀_pos a * posUnit p i₁ i₂ = posUnit p i₁ i₂ * opUSlot m₀_pos a := fun i₁ i₂ ↦ by
        rw [opUSlot, Matrix.mul_assoc, opU_comm_posUnit m₀_pos hp.2.1.symm hp.2.2.2.symm,
          ← Matrix.mul_assoc, opU_comm_posUnit m₀_pos hp.1.symm hp.2.2.1.symm, Matrix.mul_assoc]
      cases u <;> rw [posUnitKindMat] <;> simp [posD, posX, posF, hcomm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | opLPrefixCommUnit I step p u =>
    simp only [shortLawLinMWord]
    by_cases hp : ¬ (2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + step.val + 1)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hne : tagOpLPrefix I step ≠ tagPosUnit p u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, constPosMat_tagOpLPrefix, constPosMat_tagPosUnit]
      cases u <;> rw [posUnitKindMat] <;>
        simp [posD, posX, posF, opLRange_comm_posUnit m₀_pos (2 * I.1.start.val) (step.val + 1)
          (by have := I.1.hbound; omega) (by omega)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | opLMulD j r =>
    simp only [shortLawLinMWord]
    have hne : word2 (tagOpL j) (tagD ⟨j.val, by omega⟩ r) ≠ word2_1 (tagF ⟨j.val, by omega⟩ r) := by
      apply Ne.symm; apply word2_1_ne_word2_of_right
      exact (tagD_ne_tagU _ _).symm
    rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
      constPosMat_tagOpL, constPosMat_tagD, constPosMat_tagF, opL_mul_posD, sub_self]
  | posFMulU a c r =>
    simp only [shortLawLinMWord]
    set pAct : Fin 26 := if c.val = 0 then slotPos1 a else slotPos2 a
    set pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
    have hne : tagOpU a c ≠ tagF pAux r := by
      unfold tagF tagOpU tagD; split_ifs <;> intro h <;> exact absurd (namedTagEmb.injective h) (by simp)
    rw [WordLaw.eval_sub (word2_ne_of_right hne), evalWordMonoid_constPosMat_word2,
      evalWordMonoid_constPosMat_word2, constPosMat_tagF, constPosMat_tagOpU,
      constPosMat_tagD, constPosMat_tagF]
    by_cases hc : c.val = 0
    · simp only [pAct, pAux, hc, ↓reduceIte]
      rw [posF_mul_opU, sub_self]
    · simp only [pAct, pAux, hc, ↓reduceIte]
      rw [posF_mul_opU, sub_self]
  | posFMulR c r =>
    simp only [shortLawLinMWord]
    set pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
    have hne : word2 (tagF pAux r) (tagOpR c) ≠ word2_1 (tagD pAux ⟨0, m₀_pos⟩) := by
      apply Ne.symm; apply word2_1_ne_word2_of_right
      rw [tagU, ← namedTagEmb_u, tagOpR]
      intro h; exact absurd (namedTagEmb.injective h) (by simp)
    rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
      constPosMat_tagF, constPosMat_tagOpR, constPosMat_tagD]
    rw [posF_mul_opR, sub_self]
  | maskZCommD I r s p j =>
    simp only [shortLawLinMWord]
    have hne : tagMaskZ I r s ≠ tagD p j := fun h ↦ by
      have := namedTagEmb.injective h; cases this
    rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
      evalWordMonoid_constPosMat_word2, tagMaskZ, constPosMat_tagBlock, constPosMat_tagD,
      blockKindMat, maskZMat, diagMask_comm_posD, sub_self]
  | maskZCommOff I r s p u =>
    simp only [shortLawLinMWord]
    by_cases hp : p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hne : tagMaskZ I r s ≠ tagPosUnit p u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, tagMaskZ, constPosMat_tagBlock, constPosMat_tagPosUnit,
        blockKindMat, maskZMat]
      have hind := lineMask_indep I r s hp.1 hp.2.1 hp.2.2
      cases u <;> rw [posUnitKindMat] <;>
        simp [posD, posX, posF, diagMask_comm_posUnit_of_indep _ hind]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | blockQCommOff I r p u =>
    simp only [shortLawLinMWord]
    by_cases hp : p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hne : tagBlockQ I r ≠ tagPosUnit p u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
        evalWordMonoid_constPosMat_word2, tagBlockQ, constPosMat_tagBlock, constPosMat_tagPosUnit,
        blockKindMat]
      simp only [blockQMat, ulzrMat, lzrMat, zrMat, maskZMat]
      have hp' : ¬ (2 * I.1.start.val ≤ p.val ∧ p.val < 2 * (I.1.start.val + I.1.len)) := by
        intro h; exact hp.1 (by simp [StepInterval.activePos, h])
      have hcomm : ∀ s i₁ i₂,
          (opUSlot (k := k) m₀_pos I.1.start *
            (opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len) (by have := I.1.hbound; omega) *
            (diagMask (lineMask I r s) * opRFull m₀_pos))) * posUnit p i₁ i₂ =
          posUnit p i₁ i₂ * (opUSlot m₀_pos I.1.start *
            (opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len) (by have := I.1.hbound; omega) *
            (diagMask (lineMask I r s) * opRFull m₀_pos))) := fun s i₁ i₂ ↦ by
        have h := blockMaskOp_comm_posUnit_outside (k := k) m₀_pos I.1.start I.1.len I.1.hpos
          I.1.hbound (lineMask I r s) hp' hp.2.1 hp.2.2
          (lineMask_indep I r s hp.1 hp.2.1 hp.2.2) i₁ i₂
        simpa only [Matrix.mul_assoc] using h
      cases u <;> rw [posUnitKindMat] <;> simp [posD, posX, posF, Matrix.sub_mul, Matrix.mul_sub, hcomm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | minorR0CommD J p j =>
    simp only [shortLawLinMWord]
    have hne : tagMinorR0 J ≠ tagD p j := fun h ↦ by
      have := namedTagEmb.injective h; cases this
    rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
      evalWordMonoid_constPosMat_word2, constPosMat_tagMinorR0, constPosMat_tagD,
      diagMask_comm_posD, sub_self]
  | minorPCommD J sub r p j =>
    simp only [shortLawLinMWord]
    have hne : tagMinor J sub r .P ≠ tagD p j := fun h ↦ by
      have := namedTagEmb.injective h; cases this
    rw [WordLaw.eval_sub (word2_ne_of_left hne), evalWordMonoid_constPosMat_word2,
      evalWordMonoid_constPosMat_word2, constPosMat_tagMinor, constPosMat_tagD,
      minorKindMat, diagMask_comm_posD, sub_self]

/-- Verification of `ShortLawConst` short laws on `constPosMat k i`. -/
theorem constPosMat_satisfies_shortLawConst (i : Vertex) (s : ShortLawConst b₀) :
    (shortLawConstWord s).eval (evalWordMonoid (constPosMat k i)) = 0 := by
  cases s with
    | diagSum p =>
      simp only [shortLawConstWord]
      have hinj : Function.Injective (fun j : Fin m₀ ↦ word2_1 (tagD p j)) :=
        fun _ _ h ↦ tagD_injective p (word2_1_injective h)
      rw [WordLaw.eval_subSum _ _ hinj (fun j h ↦ tagD_ne_tagU p j (word2_1_injective h))]
      simp_rw [evalWordMonoid_constPosMat_word2_1, constPosMat_tagU, constPosMat_tagD]
      rw [sum_posD, sub_self]
    | projDef P =>
      simp only [shortLawConstWord]
      cases P with
      | slot a =>
        have hne : word2_1 (tagProj (.slot a)) ≠
            word2 (tagD (slotPos1 a) ⟨0, m₀_pos⟩) (tagD (slotPos2 a) ⟨0, m₀_pos⟩) :=
          word2_1_ne_word2_of_right (tagD_ne_tagU _ _).symm
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagProj, constPosMat_tagD, constPosMat_tagD, ProjTag.support]
        have hslot := projSlot_eq_mul (k := k) m₀_pos a
        unfold projSlot at hslot
        rw [hslot, sub_self]
      | aux =>
        have hne : word2_1 (tagProj .aux) ≠ word2 (tagD auxPos1 ⟨0, m₀_pos⟩) (tagD auxPos2 ⟨0, m₀_pos⟩) :=
          word2_1_ne_word2_of_right (tagD_ne_tagU _ _).symm
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagProj, constPosMat_tagD, constPosMat_tagD, ProjTag.support]
        have haux := projAux_eq_mul (k := k) m₀_pos
        unfold projAux at haux
        rw [haux, sub_self]
      | slotPrefix step =>
        by_cases hk : step.val = 0
        · simp only [hk, ↓reduceDIte]
          have hne : word2_1 (tagProj (.slotPrefix step)) ≠
              word2 (tagProj (.slot ⟨0, by decide⟩)) (tagProj (.slot ⟨1, by decide⟩)) :=
            word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
          rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
            constPosMat_tagProj, constPosMat_tagProj, constPosMat_tagProj, projZeroSet_mul]
          have hset : ProjTag.support (.slotPrefix step) =
              ProjTag.support (.slot ⟨0, by decide⟩) ∪ ProjTag.support (.slot ⟨1, by decide⟩) := by
            ext p
            simp only [ProjTag.support, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, slotPos1, slotPos2,
              Fin.ext_iff, hk]
            omega
          rw [hset, sub_self]
        · simp only [hk, ↓reduceDIte]
          have hne : word2_1 (tagProj (.slotPrefix step)) ≠
              word2 (tagProj (.slotPrefix ⟨step.val - 1, by omega⟩)) (tagProj (.slot ⟨step.val + 1, by omega⟩)) :=
            word2_1_ne_word2_of_left (fun h ↦ by
              have h1 := Sum.inl.inj (namedTagEmb.injective h)
              simp only [NamedTagConst0.proj.injEq, ProjTag.slotPrefix.injEq, Fin.ext_iff] at h1
              omega)
          rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
            constPosMat_tagProj, constPosMat_tagProj, constPosMat_tagProj, projZeroSet_mul]
          have hset : ProjTag.support (.slotPrefix step) =
              ProjTag.support (.slotPrefix ⟨step.val - 1, by omega⟩) ∪
                ProjTag.support (.slot ⟨step.val + 1, by omega⟩) := by
            ext p
            simp only [ProjTag.support, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, slotPos1, slotPos2, Fin.ext_iff]
            omega
          rw [hset, sub_self]
      | star =>
        have hne : word2_1 (tagProj .star) ≠ word2 (tagProj (.slotPrefix ⟨10, by decide⟩)) (tagProj .aux) :=
          word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagProj, constPosMat_tagProj, constPosMat_tagProj, projZeroSet_mul]
        have hset : ProjTag.support .star =
            ProjTag.support (.slotPrefix ⟨10, by decide⟩) ∪ ProjTag.support .aux := by
          ext p
          simp only [ProjTag.support, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            true_and, Finset.mem_insert, Finset.mem_singleton, auxPos1, auxPos2, Fin.ext_iff]
          have := p.isLt
          constructor <;> intro _
          · by_cases h24 : p.val < 24
            · exact Or.inl h24
            · exact Or.inr (by omega)
          · trivial
        rw [hset, sub_self]
    | projIdem P =>
      simp only [shortLawConstWord]
      have hne : word2 (tagAllProj P) (tagAllProj P) ≠ word2_1 (tagAllProj P) := by
        apply Ne.symm; apply word2_1_ne_word2_of_right
        cases P with
        | inl p => exact (tagD_ne_tagU _ _).symm
        | inr P => rw [tagU, ← namedTagEmb_u, tagAllProj, tagProj]; intro h; exact absurd (namedTagEmb.injective h) (by simp)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        constPosMat_tagAllProj, projZeroSet_idem, sub_self]
    | projComm P₁ P₂ =>
      simp only [shortLawConstWord]
      by_cases hneP : P₁ ≠ P₂
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneP h)]
        have hneT : tagAllProj P₁ ≠ tagAllProj P₂ := by
          cases P₁ <;> cases P₂ <;> intro h <;> simp only [tagAllProj, tagD, tagProj] at h
          · have := namedTagEmb.injective h; cases this; exact hneP rfl
          · have := namedTagEmb.injective h; cases this
          · have := namedTagEmb.injective h; cases this
          · have := namedTagEmb.injective h; cases this; exact hneP rfl
        rw [WordLaw.eval_sub (word2_ne_of_left hneT), evalWordMonoid_constPosMat_word2,
          evalWordMonoid_constPosMat_word2, constPosMat_tagAllProj, constPosMat_tagAllProj,
          projZeroSet_comm, sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneP)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | projAbsorbL P₁ P₂ =>
      simp only [shortLawConstWord]
      by_cases h : P₁.support ⊆ P₂.support ∧ P₁ ≠ P₂
      · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd h h0)]
        have hne : word2 (tagAllProj P₂) (tagAllProj P₁) ≠ word2_1 (tagAllProj P₂) := by
          apply Ne.symm; apply word2_1_ne_word2_of_right
          cases P₁ with
          | inl p => exact (tagD_ne_tagU _ _).symm
          | inr P => rw [tagU, ← namedTagEmb_u, tagAllProj, tagProj]; intro heq; exact absurd (namedTagEmb.injective heq) (by simp)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
          constPosMat_tagAllProj, constPosMat_tagAllProj, projZeroSet_absorb_left m₀_pos h.1, sub_self]
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | projAbsorbR P₁ P₂ =>
      simp only [shortLawConstWord]
      by_cases h : P₁.support ⊆ P₂.support ∧ P₁ ≠ P₂
      · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd h h0)]
        have hne : word2 (tagAllProj P₁) (tagAllProj P₂) ≠ word2_1 (tagAllProj P₂) := by
          apply Ne.symm; apply word2_1_ne_word2_of_right
          cases P₂ with
          | inl p => exact (tagD_ne_tagU _ _).symm
          | inr P => rw [tagU, ← namedTagEmb_u, tagAllProj, tagProj]; intro heq; exact absurd (namedTagEmb.injective heq) (by simp)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
          constPosMat_tagAllProj, constPosMat_tagAllProj, projZeroSet_absorb_right m₀_pos h.1, sub_self]
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | moveOpDef idx step =>
      rcases step with ⟨n, hn⟩
      simp only [shortLawConstWord]
      set bit : Tag m₀ :=
        if idx.val.testBit n then tagX ⟨n, by omega⟩ ⟨1, two_le_m₀⟩ else tagU
      have hbitMat : constPosMat k i bit =
          if idx.val.testBit n then posX m₀_pos ⟨n, by omega⟩ ⟨1, two_le_m₀⟩ else 1 := by
        by_cases hb : idx.val.testBit n
        · simp [bit, hb, constPosMat_tagX]
        · simp [bit, hb]
      cases n with
      | zero =>
        simp only [↓reduceDIte]
        have hne : tagMoveOpPre idx ⟨0, hn⟩ ≠ bit := by
          by_cases hb : idx.val.testBit 0
          · simp only [bit, hb, ↓reduceIte, tagMoveOpPre, tagX]
            split_ifs <;> intro h <;> exact absurd (namedTagEmb.injective h) (by simp)
          · simp only [bit, hb, Bool.false_eq_true, ↓reduceIte, tagMoveOpPre, tagU, ← namedTagEmb_u]
            intro h; exact absurd (namedTagEmb.injective h) (by simp)
        rw [WordLaw.eval_sub (fun h ↦ hne (word2_1_injective h)),
          evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2_1,
          constPosMat_tagMoveOpPre, hbitMat]
        simp only [moveOpPrefix, one_mul]
        split_ifs <;> simp
      | succ n' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        have hne : word2_1 (tagMoveOpPre idx ⟨n' + 1, hn⟩) ≠ word2 (tagMoveOpPre idx ⟨n', by omega⟩) bit :=
          word2_1_ne_word2_of_left (fun h ↦ by
            have h1 := Sum.inl.inj (namedTagEmb.injective h)
            simp only [NamedTagConst0.moveOpPre.injEq, Fin.ext_iff] at h1
            omega)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagMoveOpPre, constPosMat_tagMoveOpPre, hbitMat]
        change moveOpPrefix two_le_m₀ idx (n' + 1 + 1) _ -
            moveOpPrefix two_le_m₀ idx (n' + 1) _ *
              (if idx.val.testBit (n' + 1) then posX m₀_pos ⟨n' + 1, by omega⟩ ⟨1, two_le_m₀⟩ else 1) = 0
        simp only [moveOpPrefix, sub_self]
    | labelProjMul v w =>
      simp only [shortLawConstWord]
      by_cases hvw : v = w
      · simp only [hvw, ↓reduceIte]
        have hne : word2 (tagLabelProj w) (tagLabelProj w) ≠ word2_1 (tagLabelProj w) := by
          apply Ne.symm; apply word2_1_ne_word2_of_right
          rw [tagU, ← namedTagEmb_u, tagLabelProj]; intro h; exact absurd (namedTagEmb.injective h) (by simp)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
          constPosMat_tagLabelProj]
        by_cases hwi : w = i <;> simp [hwi]
      · simp only [hvw, ↓reduceIte, WordLaw.eval_singlePos, evalWordMonoid_constPosMat_word2,
          constPosMat_tagLabelProj]
        by_cases hvi : v = i <;> by_cases hwi : w = i
        · exact absurd (hvi.trans hwi.symm) hvw
        · simp [hvi, hwi]
        · simp [hvi, hwi]
        · simp [hvi, hwi]
    | labelProjSum =>
      simp only [shortLawConstWord]
      have hinj : Function.Injective (fun v : Vertex ↦ word2_1 (tagLabelProj v)) :=
        fun _ _ h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this; rfl
      have hne : ∀ v : Vertex, word2_1 (tagLabelProj v) ≠ word2_1 tagU := fun v h ↦ by
        have h1 := word2_1_injective h
        rw [tagU, ← namedTagEmb_u, tagLabelProj] at h1
        exact absurd (namedTagEmb.injective h1) (by simp)
      rw [WordLaw.eval_subSum _ _ hinj hne]
      simp_rw [evalWordMonoid_constPosMat_word2_1, constPosMat_tagU, constPosMat_tagLabelProj]
      rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    | opLDef j =>
      simp only [shortLawConstWord]
      have hinj : Function.Injective (fun r : Fin m₀ ↦ word2_1 (tagF ⟨j.val, by omega⟩ r)) :=
        word2_1_injective.comp (tagF_injective _)
      have hne : ∀ r : Fin m₀, word2_1 (tagF ⟨j.val, by omega⟩ r) ≠ word2_1 (tagOpL j) := fun r h ↦ by
        have h1 := word2_1_injective h
        unfold tagF tagOpL at h1
        split_ifs at h1 <;> exact absurd (namedTagEmb.injective h1) (by simp)
      rw [WordLaw.eval_subSum _ _ hinj hne]
      simp_rw [evalWordMonoid_constPosMat_word2_1, constPosMat_tagOpL, constPosMat_tagF]
      rw [opL, sub_self]
    | opRDef c =>
      simp only [shortLawConstWord]
      set pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      have hinj : Function.Injective (fun r : Fin m₀ ↦ word2_1 (tagX pAux r)) :=
        word2_1_injective.comp (tagX_injective _)
      have hne : ∀ r : Fin m₀, word2_1 (tagX pAux r) ≠ word2_1 (tagOpR c) := fun r h ↦ by
        have h1 := word2_1_injective h
        unfold tagX tagOpR at h1
        split_ifs at h1 <;> exact absurd (namedTagEmb.injective h1) (by simp)
      rw [WordLaw.eval_subSum _ _ hinj hne]
      simp_rw [evalWordMonoid_constPosMat_word2_1, constPosMat_tagOpR, constPosMat_tagX]
      rw [opR, sub_self]
    | opRFullDef =>
      simp only [shortLawConstWord]
      have hne : word2_1 tagOpRFull ≠ word2 (tagOpR ⟨0, by decide⟩) (tagOpR ⟨1, by decide⟩) :=
        word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
        constPosMat_tagOpRFull, constPosMat_tagOpR, constPosMat_tagOpR]
      simp [opRFull]
    | opUDef a c =>
      simp only [shortLawConstWord]
      set pAct : Fin 26 := if c.val = 0 then slotPos1 a else slotPos2 a
      set pAux : Fin 26 := if c.val = 0 then auxPos1 else auxPos2
      have hinj : Function.Injective (fun r : Fin m₀ ↦ word2 (tagX pAct r) (tagF pAux r)) := fun r₁ r₂ h ↦
        tagX_injective pAct (congrFun h ⟨1, by decide⟩)
      have hne : ∀ r : Fin m₀, word2 (tagX pAct r) (tagF pAux r) ≠ word2_1 (tagOpU a c) := fun r h ↦
        tagF_ne_tagU pAux r (congrFun h ⟨0, by decide⟩)
      rw [WordLaw.eval_subSum _ _ hinj hne]
      simp_rw [evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
        constPosMat_tagOpU, constPosMat_tagX, constPosMat_tagF]
      by_cases hc : c.val = 0
      · simp only [pAct, pAux, hc, ↓reduceIte]
        rw [opU, sub_self]
      · simp only [pAct, pAux, hc, ↓reduceIte]
        rw [opU, sub_self]
    | opUSlotDef a =>
      simp only [shortLawConstWord]
      have hne : word2_1 (tagOpUSlot a) ≠ word2 (tagOpU a ⟨0, by decide⟩) (tagOpU a ⟨1, by decide⟩) :=
        word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
        constPosMat_tagOpUSlot, constPosMat_tagOpU, constPosMat_tagOpU]
      simp [opUSlot]
    | opLPrefixDef I step =>
      rcases step with ⟨n, hn⟩
      simp only [shortLawConstWord]
      cases n with
      | zero =>
        simp only [↓reduceDIte]
        have hne : word2_1 (tagOpLPrefix I ⟨0, hn⟩) ≠ word2_1 (tagOpL ⟨2 * I.1.start.val + 0, by have := I.1.hbound; omega⟩) :=
          fun h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2_1,
          constPosMat_tagOpLPrefix, constPosMat_tagOpL]
        simp [opLRange]
      | succ n' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        have hne : word2_1 (tagOpLPrefix I ⟨n' + 1, hn⟩) ≠
            word2 (tagOpLPrefix I ⟨n', by omega⟩) (tagOpL ⟨2 * I.1.start.val + (n' + 1), by have := I.1.hbound; omega⟩) :=
          word2_1_ne_word2_of_left (fun h ↦ by
            have h1 := Sum.inl.inj (namedTagEmb.injective h)
            simp only [NamedTagConst0.opLPrefix.injEq, heq_eq_eq, true_and, Fin.ext_iff] at h1
            omega)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagOpLPrefix, constPosMat_tagOpLPrefix, constPosMat_tagOpL]
        change opLRange m₀_pos (2 * I.1.start.val) (n' + 1 + 1) _ -
            opLRange m₀_pos (2 * I.1.start.val) (n' + 1) _ *
              opL m₀_pos ⟨2 * I.1.start.val + (n' + 1), by have := I.1.hbound; omega⟩ = 0
        simp only [opLRange, sub_self]
    | posDZeroMulL I step =>
      simp only [shortLawConstWord]
      let p : Fin 26 := ⟨2 * I.1.start.val + step.val, by have := I.1.hbound; omega⟩
      have hne : word2 (tagD p ⟨0, m₀_pos⟩) (tagOpLInterval I) ≠ word2_1 (tagOpLInterval I) :=
        (word2_1_ne_word2_of_left (fun h ↦ by
          have := namedTagEmb.injective h; cases this)).symm
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        constPosMat_tagD, constPosMat_tagOpLInterval]
      rw [posD_zero_mul_opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len) (by have := I.1.hbound; omega)
        (by simp [p]), sub_self]
    | maskZIdem I r s =>
      simp only [shortLawConstWord]
      have hne : word2 (tagMaskZ I r s) (tagMaskZ I r s) ≠ word2_1 (tagMaskZ I r s) := by
        apply Ne.symm; apply word2_1_ne_word2_of_right
        rw [tagU, ← namedTagEmb_u, tagMaskZ, tagBlock]
        intro h; exact absurd (namedTagEmb.injective h) (by simp)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        tagMaskZ, constPosMat_tagBlock, blockKindMat, maskZMat, diagMask_idem, sub_self]
    | zrDef I r s =>
      simp only [shortLawConstWord]
      have hne : word2_1 (tagBlock I r (.zr s)) ≠ word2 (tagMaskZ I r s) tagOpRFull :=
        word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
        constPosMat_tagBlock, tagMaskZ, constPosMat_tagBlock, constPosMat_tagOpRFull,
        blockKindMat, blockKindMat, zrMat, sub_self]
    | lzrDef I r s =>
      simp only [shortLawConstWord]
      have hne : word2_1 (tagBlock I r (.lzr s)) ≠ word2 (tagOpLInterval I) (tagBlock I r (.zr s)) :=
        word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
        constPosMat_tagBlock, constPosMat_tagOpLInterval, constPosMat_tagBlock,
        blockKindMat, blockKindMat, lzrMat, sub_self]
    | ulzrDef I r s =>
      simp only [shortLawConstWord]
      have hne : word2_1 (tagBlock I r (.ulzr s)) ≠ word2 (tagOpUSlot I.1.start) (tagBlock I r (.lzr s)) :=
        word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
        constPosMat_tagBlock, constPosMat_tagOpUSlot, constPosMat_tagBlock,
        blockKindMat, blockKindMat, ulzrMat, sub_self]
    | blockQDef I r =>
      simp only [shortLawConstWord]
      let w0 := word2_1 (tagBlockQ I r)
      let w1 := word2_1 (tagBlock I r (.ulzr true))
      let w2 := word2_1 (tagBlock I r (.ulzr false))
      have h01 : w0 ≠ w1 := fun h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
      have h02 : w0 ≠ w2 := fun h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
      have h12 : w1 ≠ w2 := fun h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
      change WordLaw.eval (fun w ↦ if w = w0 ∨ w = w2 then SignedCoeff.pos
        else if w = w1 then SignedCoeff.neg else SignedCoeff.zero) _ = 0
      unfold WordLaw.eval
      rw [← Finset.sum_subset (s₁ := {w0, w1, w2}) (Finset.subset_univ _)]
      · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
        simp only [true_or, or_true, ↓reduceIte, h01.symm, h12, or_self, SignedCoeff.act]
        simp only [w0, w1, w2, evalWordMonoid_constPosMat_word2_1, tagBlockQ,
          constPosMat_tagBlock, blockKindMat, blockQMat]
        abel
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hw.1, hw.2.1, hw.2.2, SignedCoeff.act]
    | projAuxMulQ I r =>
      simp only [shortLawConstWord]
      have hne : word2 (tagProj .aux) (tagBlockQ I r) ≠ word2_1 (tagBlockQ I r) :=
        (word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)).symm
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        constPosMat_tagProj, tagBlockQ, constPosMat_tagBlock, blockKindMat]
      simp only [blockQMat, ulzrMat, lzrMat, zrMat, maskZMat, Matrix.mul_sub]
      have hproj : ∀ s : Bool,
          projZeroSet (k := k) m₀_pos ProjTag.aux.support *
            (opUSlot m₀_pos I.1.start * (opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len)
              (by have := I.1.hbound; omega) * (diagMask (lineMask I r s) * opRFull m₀_pos))) =
          opUSlot m₀_pos I.1.start * (opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len)
              (by have := I.1.hbound; omega) * (diagMask (lineMask I r s) * opRFull m₀_pos)) := fun s ↦ by
        have h := (blockMaskOp_projAux (k := k) m₀_pos I.1.start I.1.len I.1.hpos I.1.hbound
          (lineMask I r s)).1
        simpa only [projAux, ProjTag.support, Matrix.mul_assoc] using h
      rw [hproj true, hproj false, sub_self]
    | qMulProjAux I r =>
      simp only [shortLawConstWord]
      have hne : word2 (tagBlockQ I r) (tagProj .aux) ≠ word2_1 (tagBlockQ I r) := by
        apply Ne.symm; apply word2_1_ne_word2_of_right
        rw [tagU, ← namedTagEmb_u, tagProj]; intro h; exact absurd (namedTagEmb.injective h) (by simp)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        constPosMat_tagProj, tagBlockQ, constPosMat_tagBlock, blockKindMat]
      simp only [blockQMat, ulzrMat, lzrMat, zrMat, maskZMat, Matrix.sub_mul]
      have hproj : ∀ s : Bool,
          (opUSlot (k := k) m₀_pos I.1.start * (opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len)
              (by have := I.1.hbound; omega) * (diagMask (lineMask I r s) * opRFull m₀_pos))) *
            projZeroSet m₀_pos ProjTag.aux.support =
          opUSlot m₀_pos I.1.start * (opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len)
              (by have := I.1.hbound; omega) * (diagMask (lineMask I r s) * opRFull m₀_pos)) := fun s ↦ by
        have h := (blockMaskOp_projAux (k := k) m₀_pos I.1.start I.1.len I.1.hpos I.1.hbound
          (lineMask I r s)).2
        simpa only [projAux, ProjTag.support, Matrix.mul_assoc] using h
      rw [hproj true, hproj false, sub_self]
    | minorR0Idem J =>
      simp only [shortLawConstWord]
      have hne : word2 (tagMinorR0 J) (tagMinorR0 J) ≠ word2_1 (tagMinorR0 J) := by
        apply Ne.symm; apply word2_1_ne_word2_of_right
        rw [tagU, ← namedTagEmb_u, tagMinorR0]; intro h; exact absurd (namedTagEmb.injective h) (by simp)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        constPosMat_tagMinorR0, diagMask_idem, sub_self]
    | minorPIdem J sub r =>
      simp only [shortLawConstWord]
      have hne : word2 (tagMinor J sub r .P) (tagMinor J sub r .P) ≠ word2_1 (tagMinor J sub r .P) := by
        apply Ne.symm; apply word2_1_ne_word2_of_right
        rw [tagU, ← namedTagEmb_u, tagMinor]; intro h; exact absurd (namedTagEmb.injective h) (by simp)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        constPosMat_tagMinor, minorKindMat, diagMask_idem, sub_self]
    | minorBlkDef J sub r idx =>
      simp only [shortLawConstWord]
      fin_cases idx
      · have hne : word2_1 (tagMinor J sub r .PQ) ≠ word2 (tagMinor J sub r .P) (tagBlockQ sub.1 r) :=
          word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagMinor, constPosMat_tagMinor, tagBlockQ, constPosMat_tagBlock,
          minorKindMat, minorKindMat, blockKindMat, (minorData k J).hPQ, sub_self]
      · have hne : word2_1 (tagMinor J sub r .C0) ≠ word2 (tagMinor J sub r .PQ) (tagMinorR0 J) :=
          word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagMinor, constPosMat_tagMinor, constPosMat_tagMinorR0,
          minorKindMat, minorKindMat, (minorData k J).hC0, sub_self]
      · have hne : word2_1 (tagMinor J sub r .RM) ≠ word2 (tagMinorR0 J) (tagMinor J sub r .M) :=
          word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagMinor, constPosMat_tagMinorR0, constPosMat_tagMinor,
          minorKindMat, minorKindMat, (minorData k J).hRM, sub_self]
      · have hne : word2_1 (tagMinor J sub r .M) ≠ word2 (tagMinor J sub r .RM) (tagMinor J sub r .P) :=
          word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagMinor, constPosMat_tagMinor, constPosMat_tagMinor,
          minorKindMat, minorKindMat, minorKindMat, (minorData k J).hM, sub_self]
      · have hne : word2_1 (tagMinor J sub r .MC) ≠ word2 (tagMinor J sub r .M) (tagMinor J sub r .C0) :=
          word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagMinor, constPosMat_tagMinor, constPosMat_tagMinor,
          minorKindMat, minorKindMat, minorKindMat, (minorData k J).hMC, sub_self]
      · have hne : word2_1 (tagMinor J sub r .MQ) ≠ word2 (tagMinor J sub r .M) (tagBlockQ sub.1 r) :=
          word2_1_ne_word2_of_left (fun h ↦ by have := namedTagEmb.injective h; cases this)
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2_1, evalWordMonoid_constPosMat_word2,
          constPosMat_tagMinor, constPosMat_tagMinor, tagBlockQ, constPosMat_tagBlock,
          minorKindMat, minorKindMat, blockKindMat, (minorData k J).hMQ, sub_self]
    | minorSumMC J =>
      simp only [shortLawConstWord]
      have hinj : Function.Injective (fun p : StackSub J × Fin b₀ ↦ word2_1 (tagMinor J p.1 p.2 .MC)) :=
        fun ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h ↦ by
          have := namedTagEmb.injective (word2_1_injective h); cases this; rfl
      have hne : ∀ p : StackSub J × Fin b₀, word2_1 (tagMinor J p.1 p.2 .MC) ≠ word2_1 (tagMinorR0 J) :=
        fun p h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
      rw [WordLaw.eval_subSum _ _ hinj hne]
      simp_rw [evalWordMonoid_constPosMat_word2_1, constPosMat_tagMinorR0, constPosMat_tagMinor, minorKindMat]
      rw [(minorData k J).hSumMC, sub_self]
    | minorNDef J =>
      simp only [shortLawConstWord]
      have hinj : Function.Injective (fun p : StackSub J × Fin b₀ ↦ word2_1 (tagMinor J p.1 p.2 .MQ)) :=
        fun ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h ↦ by
          have := namedTagEmb.injective (word2_1_injective h); cases this; rfl
      have hne : ∀ p : StackSub J × Fin b₀, word2_1 (tagMinor J p.1 p.2 .MQ) ≠ word2_1 (tagMinorN J) :=
        fun p h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
      rw [WordLaw.eval_subSum _ _ hinj hne]
      simp_rw [evalWordMonoid_constPosMat_word2_1, constPosMat_tagMinorN, constPosMat_tagMinor, minorKindMat]
      rw [(minorData k J).hN, sub_self]
    | minorQN J sub r =>
      simp only [shortLawConstWord]
      have hne : word2 (tagBlockQ sub.1 r) (tagMinorN J) ≠ word2_1 (tagBlockQ sub.1 r) := by
        apply Ne.symm; apply word2_1_ne_word2_of_right
        rw [tagU, ← namedTagEmb_u, tagMinorN]; intro h; exact absurd (namedTagEmb.injective h) (by simp)
      rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
        tagBlockQ, constPosMat_tagBlock, constPosMat_tagMinorN, blockKindMat, (minorData k J).hQN (sub, r),
        sub_self]
    | minorC0M J sub₁ r₁ sub₂ r₂ =>
      simp only [shortLawConstWord]
      by_cases h : sub₁ = sub₂ ∧ r₁ = r₂
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hne : word2 (tagMinor J sub₁ r₁ .C0) (tagMinor J sub₁ r₁ .M) ≠ word2_1 (tagMinor J sub₁ r₁ .P) :=
          (word2_1_ne_word2_of_left (fun heq ↦ by have := namedTagEmb.injective heq; cases this)).symm
        rw [WordLaw.eval_sub hne, evalWordMonoid_constPosMat_word2, evalWordMonoid_constPosMat_word2_1,
          constPosMat_tagMinor, constPosMat_tagMinor, constPosMat_tagMinor, minorKindMat,
          minorKindMat, minorKindMat, (minorData k J).hC0M]
        simp
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h), WordLaw.eval_singlePos,
          evalWordMonoid_constPosMat_word2, constPosMat_tagMinor, constPosMat_tagMinor,
          minorKindMat, minorKindMat, (minorData k J).hC0M]
        have hne : (sub₁, r₁) ≠ (sub₂, r₂) := fun hp ↦ h ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩
        simp [hne]

/-- **Verification of ALL short laws** on `constPosMat k i` at every label `i : Vertex`. -/
theorem constPosMat_satisfies_shortLaw (i : Vertex) (slot : ShortLawSlot b₀ m₀) :
    (shortLawWord slot).eval (evalWordMonoid (constPosMat k i)) = 0 := by
  rcases slot with s | (s | s)
  · exact constPosMat_satisfies_shortLawM2 k i s
  · exact constPosMat_satisfies_shortLawLinM k i s
  · exact constPosMat_satisfies_shortLawConst k i s

/-- **Verification of Law (4)** on `constPosMat k i` for every short interval `I`, block `r`, sign `s`. -/
theorem constPosMat_satisfies_law4 (i : Vertex) (I : ShortInterval) (r : Fin b₀) (s : Bool) :
    (longStructLawWord (Sum.inr (.shortMaskLaw4 I r s))).eval (evalWordMonoid (constPosMat k i)) = 0 := by
  simp only [longStructLawWord]
  have hinj : Function.Injective (shortLaw4Word I) := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    have h0 := congrFun heq ⟨5, by decide⟩
    have h1 := congrFun heq ⟨4, by decide⟩
    have h2 := congrFun heq ⟨3, by decide⟩
    have h3 := congrFun heq ⟨2, by decide⟩
    have h4 := congrFun heq ⟨1, by decide⟩
    have h5 := congrFun heq ⟨0, by decide⟩
    simp only [shortLaw4Word, word6, padRightWord, List.getD] at h0 h1 h2 h3 h4 h5
    have hx : x₁ = x₂ := by
      funext idx; fin_cases idx
      · exact tagD_injective _ h0
      · exact tagD_injective _ h1
      · exact tagD_injective _ h2
      · exact tagD_injective _ h3
    have hy : y₁ = y₂ := by
      funext idx; fin_cases idx
      · exact tagD_injective _ h4
      · exact tagD_injective _ h5
    exact Prod.ext hx hy
  have hne : ∀ xy, shortLaw4Word I xy ≠ word6 [tagMaskZ ⟨I.1, Or.inl I.2⟩ r s] := fun xy heq ↦ by
    have h := congrFun heq ⟨0, by decide⟩
    simp only [shortLaw4Word, word6, padRightWord, List.getD] at h
    exact tagD_ne_tagU auxPos2 _ h
  rw [WordLaw.eval_subPred _ _ _ hinj hne]
  have hLHS : evalWordMonoid (constPosMat k i) (word6 [tagMaskZ ⟨I.1, Or.inl I.2⟩ r s]) =
      diagMask (shortMask I r s) := by
    rw [word6, evalWordMonoid_padRight m₀_pos _ (constPosMat_tagU k i) 6 _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      tagMaskZ, constPosMat_tagBlock, blockKindMat, maskZMat]
    apply congrArg diagMask
    funext x
    unfold lineMask
    split_ifs with h2
    · rfl
    · exact absurd I.2 h2
  rw [hLHS]
  have hRHS_term : ∀ xy : (Fin 4 → Fin m₀) × (Fin 2 → Fin m₀),
      evalWordMonoid (constPosMat k i) (shortLaw4Word I xy) =
      Matrix.diagonal (fun z : PosVec m₀ ↦
        if z ⟨2 * I.1.start.val, by have := I.1.hbound; omega⟩ = xy.1 ⟨0, by decide⟩ ∧
           z ⟨2 * I.1.start.val + 1, by have := I.1.hbound; omega⟩ = xy.1 ⟨1, by decide⟩ ∧
           z ⟨2 * I.1.start.val + 2, by have := I.1.hbound; have := I.2; omega⟩ = xy.1 ⟨2, by decide⟩ ∧
           z ⟨2 * I.1.start.val + 3, by have := I.1.hbound; have := I.2; omega⟩ = xy.1 ⟨3, by decide⟩ ∧
           z auxPos1 = xy.2 ⟨0, by decide⟩ ∧ z auxPos2 = xy.2 ⟨1, by decide⟩
        then (1 : k) else 0) := by
    intro xy
    rw [shortLaw4Word, word6, evalWordMonoid_padRight m₀_pos _ (constPosMat_tagU k i) 6 _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, constPosMat_tagD]
    have hD_diag : ∀ (p : Fin 26) (v : Fin m₀),
        posD (k := k) p v = Matrix.diagonal (fun z : PosVec m₀ ↦ if z p = v then (1 : k) else 0) := by
      intro p v; ext y z
      by_cases hyz : y = z
      · subst hyz; simp [posD, posUnit, Matrix.diagonal]
      · rw [Matrix.diagonal_apply_ne _ hyz, posD, posUnit, ite_eq_right_iff]
        rintro ⟨hy, hz⟩; exact absurd (by rw [hy, ← hz, Function.update_eq_self]) hyz
    simp_rw [hD_diag, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext z
    by_cases h0 : z ⟨2 * I.1.start.val, by have := I.1.hbound; omega⟩ = xy.1 0 <;>
    by_cases h1 : z ⟨2 * I.1.start.val + 1, by have := I.1.hbound; omega⟩ = xy.1 1 <;>
    by_cases h2 : z ⟨2 * I.1.start.val + 2, by have := I.1.hbound; have := I.2; omega⟩ = xy.1 2 <;>
    by_cases h3 : z ⟨2 * I.1.start.val + 3, by have := I.1.hbound; have := I.2; omega⟩ = xy.1 3 <;>
    by_cases h4 : z auxPos1 = xy.2 0 <;>
    by_cases h5 : z auxPos2 = xy.2 1 <;>
    simp [h0, h1, h2, h3, h4, h5]
  simp_rw [hRHS_term]
  rw [sub_eq_zero]
  ext y z
  rw [Matrix.sum_apply]
  by_cases hyz : y = z
  · subst hyz
    let xy₀ : (Fin 4 → Fin m₀) × (Fin 2 → Fin m₀) :=
      (fun j ↦ y ⟨2 * I.1.start.val + j.val, by have := I.1.hbound; have := I.2; omega⟩,
       fun j ↦ if j.val = 0 then y auxPos1 else y auxPos2)
    rw [Finset.sum_eq_single xy₀]
    · have hmask : shortMask I r s (shortLaw4PosVec I xy₀) = shortMask I r s y := by
        have haux : posToAuxTag (shortLaw4PosVec I xy₀) = posToAuxTag y := by
          have ha1 : ¬ (2 * I.1.start.val ≤ auxPos1.val ∧ auxPos1.val < 2 * I.1.start.val + 4) := by
            have := I.1.hbound; have := I.2; simp [auxPos1]; omega
          have ha2 : ¬ (2 * I.1.start.val ≤ auxPos2.val ∧ auxPos2.val < 2 * I.1.start.val + 4) := by
            have := I.1.hbound; have := I.2; simp [auxPos2]; omega
          simp [posToAuxTag, shortLaw4PosVec, ha1, ha2, auxPos1_ne_auxPos2.symm, xy₀]
        have hword : posToWord I.1 (shortLaw4PosVec I xy₀) = posToWord I.1 y := by
          funext j
          have h1 : 2 * I.1.start.val ≤ (slotPos1 ⟨I.1.start.val + j.val, by have := I.1.hbound; omega⟩).val ∧
              (slotPos1 ⟨I.1.start.val + j.val, by have := I.1.hbound; omega⟩).val < 2 * I.1.start.val + 4 := by
            have := I.2; simp [slotPos1]; omega
          have h2 : 2 * I.1.start.val ≤ (slotPos2 ⟨I.1.start.val + j.val, by have := I.1.hbound; omega⟩).val ∧
              (slotPos2 ⟨I.1.start.val + j.val, by have := I.1.hbound; omega⟩).val < 2 * I.1.start.val + 4 := by
            have := I.2; simp [slotPos2]; omega
          simp only [posToWord, shortLaw4PosVec, xy₀]
          refine Prod.ext ?_ ?_
          · dsimp only
            split_ifs with h
            · congr 1; apply Fin.ext; simp [slotPos1]
            · exact absurd h1 h
          · dsimp only
            split_ifs with h
            · congr 1; apply Fin.ext; simp [slotPos2]; omega
            · exact absurd h2 h
        unfold shortMask
        rw [haux, hword]
      rw [hmask]
      by_cases hm : shortMask I r s y = true <;> simp [diagMask, hm, xy₀]
    · intro xy _ hxy
      by_cases hm : shortMask I r s (shortLaw4PosVec I xy) = true
      · simp only [hm, ↓reduceIte, Matrix.diagonal_apply_eq]
        rw [ite_eq_right_iff]
        rintro ⟨h0, h1, h2, h3, h4, h5⟩
        exfalso
        apply hxy
        refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
        · fin_cases j <;> simp [xy₀, h0, h1, h2, h3]
        · fin_cases j <;> simp [xy₀, h4, h5]
      · simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [diagMask, Matrix.diagonal_apply_ne _ hyz]
    symm
    apply Finset.sum_eq_zero
    intro xy _
    split_ifs <;> simp [Matrix.diagonal_apply_ne _ hyz]

end ConcreteMatrices

end GorensteinSymmetry.Part1
