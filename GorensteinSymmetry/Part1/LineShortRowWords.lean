module

public import GorensteinSymmetry.Part1.LineShortMaskValues
public import GorensteinSymmetry.Part1.LineConstantStepSupportLaws
public import GorensteinSymmetry.Part1.LineConstantDefinitions

/-! # The short-row equation in the free word algebra

For a short interval `I`, the selectors of an output row in front of the
block extractor `Q_I` can be replaced by the coefficients of `Q_I` times the
selectors of the input words and the auxiliary projection. The replacement
has value zero in the context of two further letters. -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)

set_option maxRecDepth 12000

local notation "W" => FreeWordAlg.word k

/-- Two polynomials have the same value, with zero error. -/
abbrev ZEq (P Q : FreeWordAlg k) : Prop := HasVal k Φ (P - Q) 0

namespace ZEq

variable {k Φ}

theorem refl (P : FreeWordAlg k) : ZEq k Φ P P := by
  rw [ZEq, sub_self]
  exact HasVal.zero

theorem symm {P Q : FreeWordAlg k} (h : ZEq k Φ P Q) : ZEq k Φ Q P := by
  have h' := HasVal.neg h
  rwa [neg_sub, neg_zero] at h'

theorem trans {P Q R : FreeWordAlg k} (h₁ : ZEq k Φ P Q) (h₂ : ZEq k Φ Q R) : ZEq k Φ P R := by
  have h := HasVal.trans h₁ h₂
  rwa [add_zero] at h

instance : Trans (ZEq k Φ) (ZEq k Φ) (ZEq k Φ) := ⟨trans⟩

theorem add {P Q P' Q' : FreeWordAlg k} (h : ZEq k Φ P Q) (h' : ZEq k Φ P' Q') :
    ZEq k Φ (P + P') (Q + Q') := by
  have hh := HasVal.add h h'
  rwa [add_zero, ← add_sub_add_comm] at hh

theorem sub {P Q P' Q' : FreeWordAlg k} (h : ZEq k Φ P Q) (h' : ZEq k Φ P' Q') :
    ZEq k Φ (P - P') (Q - Q') := by
  have hh := HasVal.sub h h'
  rwa [sub_zero, sub_sub_sub_comm] at hh

theorem smul (c : k) {P Q : FreeWordAlg k} (h : ZEq k Φ P Q) : ZEq k Φ (c • P) (c • Q) := by
  have hh := HasVal.smul c h
  rwa [smul_zero, smul_sub] at hh

theorem sum {ι : Type*} (s : Finset ι) (P Q : ι → FreeWordAlg k) (h : ∀ i ∈ s, ZEq k Φ (P i) (Q i)) :
    ZEq k Φ (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  have hh := HasVal.sum s (fun i ↦ P i - Q i) (fun _ ↦ (0 : HomOp k X.X Y.X)) h
  rwa [Finset.sum_const_zero, Finset.sum_sub_distrib] at hh

theorem ite (p : Prop) [Decidable p] {P Q P' Q' : FreeWordAlg k} (h : p → ZEq k Φ P Q)
    (h' : ¬ p → ZEq k Φ P' Q') : ZEq k Φ (if p then P else P') (if p then Q else Q') := by
  split_ifs with hp
  · exact h hp
  · exact h' hp

theorem of_eq {P Q : FreeWordAlg k} (h : P = Q) : ZEq k Φ P Q := h ▸ refl P

end ZEq

/-- A short two-word law rewrites inside any fitting context. -/
theorem ZEq.short (s : ShortLawSlot b₀ m₀) (u v : List (Tag m₀))
    (hu : u.length ≤ 2) (hv : v.length ≤ 2)
    (hs : shortLawWord s = WordLaw.sub (padRightWord m₀_pos 2 u) (padRightWord m₀_pos 2 v))
    (hne : padRightWord m₀_pos 2 u ≠ padRightWord m₀_pos 2 v)
    (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ u ++ r)) (W (l ++ v ++ r)) := by
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r s hc
  rwa [hs, wordLawUnpad_sub_pad k u v hu hv hne, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word,
    FreeWordAlg.wrap_word] at h

/-- A long law of value zero rewrites inside any fitting context. -/
theorem ZEq.long (s : LongLawSlot b₀ m₀) (hz : longOp k Φ s = 0) (P Q : FreeWordAlg k)
    (hs : wordLawUnpad k (longLawWord s) = P - Q)
    (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    ZEq k Φ (FreeWordAlg.wrap k l P r) (FreeWordAlg.wrap k l Q r) := by
  have h := HasVal.ofLong_zero (k := k) (Φ := Φ) l r s hc hz
  rwa [hs, FreeWordAlg.wrap_sub] at h

theorem namedTagEmb_ne_tagU {t : NamedTag b₀ m₀} (ht : t ≠ Sum.inl NamedTagConst0.u) :
    namedTagEmb t ≠ tagU := by
  rw [tagU, ← namedTagEmb_u]
  exact fun h ↦ ht (namedTagEmb.injective h)

theorem pad2_ne_of_one_two {b a c : Tag m₀} (hc : c ≠ tagU) :
    padRightWord m₀_pos 2 [b] ≠ padRightWord m₀_pos 2 [a, c] :=
  word2_1_ne_word2_of_right hc.symm

theorem pad2_ne_of_two_one {a b c : Tag m₀} (hb : b ≠ tagU) :
    padRightWord m₀_pos 2 [a, b] ≠ padRightWord m₀_pos 2 [c] :=
  fun h ↦ word2_1_ne_word2_of_right hb.symm h.symm

theorem pad2_ne_of_left {a b c d : Tag m₀} (h : a ≠ c) :
    padRightWord m₀_pos 2 [a, b] ≠ padRightWord m₀_pos 2 [c, d] :=
  word2_ne_of_left h

theorem pad2_ne_of_one_one {a c : Tag m₀} (h : a ≠ c) :
    padRightWord m₀_pos 2 [a] ≠ padRightWord m₀_pos 2 [c] :=
  fun he ↦ h (word2_1_injective he)

/-- Named tags of different kinds are distinct. -/
macro "tag_ne" : tactic => `(tactic| (
  intro hh
  first
  | exact absurd (namedTagEmb.injective hh) (by simp)
  | (rw [tagU, ← namedTagEmb_u] at hh; exact absurd (namedTagEmb.injective hh) (by simp))))


section Laws

variable (l r : List (Tag m₀))

theorem ZEq.ulzrDef (I : LineInterval) (b : Fin b₀) (s : Bool) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagBlock I b (.ulzr s)] ++ r))
      (W (l ++ [tagOpUSlot I.1.start, tagBlock I b (.lzr s)] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.ulzrDef I b s))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_one_two (by tag_ne)) l r hc

theorem ZEq.lzrDef (I : LineInterval) (b : Fin b₀) (s : Bool) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagBlock I b (.lzr s)] ++ r))
      (W (l ++ [tagOpLInterval I, tagBlock I b (.zr s)] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.lzrDef I b s))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_one_two (by tag_ne)) l r hc

theorem ZEq.zrDef (I : LineInterval) (b : Fin b₀) (s : Bool) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagBlock I b (.zr s)] ++ r))
      (W (l ++ [tagMaskZ I b s, tagOpRFull] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.zrDef I b s))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_one_two (by tag_ne)) l r hc

theorem ZEq.opUSlotDef (a : Fin 12) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpUSlot a] ++ r))
      (W (l ++ [tagOpU a 0, tagOpU a 1] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.opUSlotDef a))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_one_two (by tag_ne)) l r hc

theorem ZEq.opRFullDef (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpRFull] ++ r)) (W (l ++ [tagOpR 0, tagOpR 1] ++ r)) :=
  ZEq.short k Φ (.inr (.inr .opRFullDef)) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_one_two (by tag_ne)) l r hc

/-- A named unit passes the first slot transfer at an inactive position. -/
theorem ZEq.opUComm (a : Fin 12) (c : Fin 2) (p : Fin 26) (u : PosUnitKind m₀)
    (hp : p ≠ (if c.val = 0 then slotPos1 a else slotPos2 a) ∧ p ≠ (if c.val = 0 then auxPos1 else auxPos2))
    (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpU a c, tagPosUnit p u] ++ r)) (W (l ++ [tagPosUnit p u, tagOpU a c] ++ r)) :=
  ZEq.short k Φ (.inr (.inl (.opUCommUnit a c p u))) _ _ (by simp) (by simp)
    (by simp only [shortLawWord, shortLawLinMWord, if_pos hp]; rfl)
    (pad2_ne_of_left (by tag_ne)) l r hc

theorem ZEq.posFMulU (a : Fin 12) (c : Fin 2) (i : Fin m₀) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagF (if c.val = 0 then slotPos1 a else slotPos2 a) i, tagOpU a c] ++ r))
      (W (l ++ [tagD (if c.val = 0 then slotPos1 a else slotPos2 a) ⟨0, m₀_pos⟩,
        tagF (if c.val = 0 then auxPos1 else auxPos2) i] ++ r)) :=
  ZEq.short k Φ (.inr (.inl (.posFMulU a c i))) _ _ (by simp) (by simp) rfl
    (fun h ↦ by
      have h0 := congrFun h ⟨0, by decide⟩
      change tagOpU a c = tagF _ i at h0
      rw [tagF_eq_posUnit] at h0
      exact absurd (namedTagEmb.injective h0) (by simp)) l r hc

theorem ZEq.posDZeroMulL (I : LineInterval) (j : Fin (2 * I.1.len)) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagD ⟨2 * I.1.start.val + j.val, by have := I.1.hbound; omega⟩ ⟨0, m₀_pos⟩,
        tagOpLInterval I] ++ r)) (W (l ++ [tagOpLInterval I] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.posDZeroMulL I j))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_two_one (by tag_ne)) l r hc

theorem ZEq.opLPrefixComm (I : LineInterval) (j : Fin (2 * I.1.len)) (p : Fin 26) (u : PosUnitKind m₀)
    (hp : ¬ (2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + j.val + 1))
    (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpLPrefix I j, tagPosUnit p u] ++ r))
      (W (l ++ [tagPosUnit p u, tagOpLPrefix I j] ++ r)) :=
  ZEq.short k Φ (.inr (.inl (.opLPrefixCommUnit I j p u))) _ _ (by simp) (by simp)
    (by simp only [shortLawWord, shortLawLinMWord, if_pos hp]; rfl)
    (pad2_ne_of_left (by tag_ne)) l r hc

theorem ZEq.opLPrefixDef_zero (I : LineInterval) (j : Fin (2 * I.1.len)) (hj : j.val = 0)
    (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpLPrefix I j] ++ r))
      (W (l ++ [tagOpL ⟨2 * I.1.start.val + j.val, by have := I.1.hbound; omega⟩] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.opLPrefixDef I j))) _ _ (by simp) (by simp)
    (by simp only [shortLawWord, shortLawConstWord, dif_pos hj]; rfl)
    (pad2_ne_of_one_one (by tag_ne)) l r hc

theorem ZEq.opLPrefixDef_succ (I : LineInterval) (j : Fin (2 * I.1.len)) (hj : j.val ≠ 0)
    (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpLPrefix I j] ++ r))
      (W (l ++ [tagOpLPrefix I ⟨j.val - 1, by omega⟩,
        tagOpL ⟨2 * I.1.start.val + j.val, by have := I.1.hbound; omega⟩] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.opLPrefixDef I j))) _ _ (by simp) (by simp)
    (by simp only [shortLawWord, shortLawConstWord, dif_neg hj]; rfl)
    (pad2_ne_of_one_two (by tag_ne)) l r hc

theorem ZEq.opLComm (j : Fin 24) (p : Fin 26) (u : PosUnitKind m₀) (hp : p.val ≠ j.val)
    (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpL j, tagPosUnit p u] ++ r)) (W (l ++ [tagPosUnit p u, tagOpL j] ++ r)) :=
  ZEq.short k Φ (.inr (.inl (.opLCommUnit j p u))) _ _ (by simp) (by simp)
    (by simp only [shortLawWord, shortLawLinMWord, if_pos hp]; rfl)
    (pad2_ne_of_left (by tag_ne)) l r hc

theorem ZEq.opLMulD (j : Fin 24) (i : Fin m₀) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpL j, tagD ⟨j.val, by omega⟩ i] ++ r)) (W (l ++ [tagF ⟨j.val, by omega⟩ i] ++ r)) :=
  ZEq.short k Φ (.inr (.inl (.opLMulD j i))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_two_one (by tag_ne)) l r hc

theorem ZEq.opRComm (c : Fin 2) (p : Fin 26) (u : PosUnitKind m₀)
    (hp : p ≠ (if c.val = 0 then auxPos1 else auxPos2)) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagOpR c, tagPosUnit p u] ++ r)) (W (l ++ [tagPosUnit p u, tagOpR c] ++ r)) :=
  ZEq.short k Φ (.inr (.inl (.opRCommUnit c p u))) _ _ (by simp) (by simp)
    (by simp only [shortLawWord, shortLawLinMWord, if_pos hp]; rfl)
    (pad2_ne_of_left (by tag_ne)) l r hc

theorem ZEq.posFMulR (c : Fin 2) (i : Fin m₀) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagF (if c.val = 0 then auxPos1 else auxPos2) i, tagOpR c] ++ r))
      (W (l ++ [tagD (if c.val = 0 then auxPos1 else auxPos2) ⟨0, m₀_pos⟩] ++ r)) :=
  ZEq.short k Φ (.inr (.inl (.posFMulR c i))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_two_one (by tag_ne)) l r hc

theorem ZEq.projAuxDef (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagProj .aux] ++ r))
      (W (l ++ [tagD auxPos1 ⟨0, m₀_pos⟩, tagD auxPos2 ⟨0, m₀_pos⟩] ++ r)) :=
  ZEq.short k Φ (.inr (.inr (.projDef .aux))) _ _ (by simp) (by simp) rfl
    (pad2_ne_of_one_two (by tag_ne)) l r hc

theorem ZEq.unitComm (p q : Fin 26) (hpq : p ≠ q) (u v : PosUnitKind m₀)
    (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagPosUnit p u, tagPosUnit q v] ++ r)) (W (l ++ [tagPosUnit q v, tagPosUnit p u] ++ r)) :=
  HasVal.posUnitComm k Φ p q hpq u v l r hc

/-- A selector at an auxiliary diagonal keeps only the matching index. -/
theorem ZEq.fdProduct (p : Fin 26) (y a : Fin m₀) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagF p y, tagD p a] ++ r)) (if y = a then W (l ++ [tagF p y] ++ r) else 0) := by
  rw [tagF_eq_posUnit]
  have hprod : posUnitProd? m₀_pos (positionRowKind y) (.d a) =
      some (if y = a then some (positionRowKind y) else none) := by
    unfold positionRowKind
    by_cases hy : y.val = 0
    · simp only [dif_pos hy, posUnitProd?]
      by_cases hya : y = a
      · subst hya
        have : (⟨0, m₀_pos⟩ : Fin m₀) = y := Fin.ext hy.symm
        simp [this, positionZero]
      · have : (⟨0, m₀_pos⟩ : Fin m₀) ≠ a := fun h ↦ hya (by rw [← h]; exact Fin.ext hy)
        simp [this, hya, positionZero]
    · simp only [dif_neg hy, posUnitProd?]
      by_cases hya : y = a <;> simp [hya]
  have h := HasVal.posUnitProduct k Φ p (positionRowKind y) (.d a) _ hprod l r hc
  by_cases hya : y = a
  · simp only [hya, ite_true, Option.elim] at h ⊢
    exact h
  · simp only [hya, ite_false, Option.elim] at h ⊢
    exact h

end Laws

theorem tagPosUnit_d (p : Fin 26) (i : Fin m₀) : tagPosUnit p (.d i) = tagD p i := rfl

theorem ZEq.congr_words {A B A' B' : List (Tag m₀)} (h : ZEq k Φ (W A) (W B)) (hA : A = A') (hB : B = B') :
    ZEq k Φ (W A') (W B') := hA ▸ hB ▸ h

theorem blockQPoly (I : LineInterval) (b : Fin b₀) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.blockQDef I b)))) =
      W [tagBlockQ I b] + W [tagBlock I b (.ulzr false)] - W [tagBlock I b (.ulzr true)] := by
  let a := word2_1 (tagBlockQ I b)
  let c := word2_1 (tagBlock I b (.ulzr true))
  let d := word2_1 (tagBlock I b (.ulzr false))
  have hac : a ≠ c := fun h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
  have had : a ≠ d := fun h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
  have hcd : c ≠ d := fun h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this
  let e (w : Fin 2 → Tag m₀) : FreeWordAlg k := Finsupp.single (unpadWord w) 1
  have he (t : Tag m₀) : e (word2_1 t) = W [t] := by
    dsimp only [e]
    rw [word2_1_eq_pad, unpadWord_padRightWord _ _ (by simp)]
    rfl
  have hterm (w : Fin 2 → Tag m₀) :
      (shortLawWord (.inr (.inr (.blockQDef I b))) w).toField k • e w =
        (if w = a then e a else 0) + (if w = d then e d else 0) - (if w = c then e c else 0) := by
    change ((fun w ↦ if w = a ∨ w = d then SignedCoeff.pos else if w = c then .neg else .zero) w).toField k • e w = _
    dsimp only
    by_cases h1 : w = a
    · subst h1
      simp [had, hac, SignedCoeff.toField]
    · by_cases h2 : w = d
      · subst h2
        simp [h1, hcd.symm, SignedCoeff.toField]
      · by_cases h3 : w = c
        · subst h3
          simp [h1, h2, SignedCoeff.toField]
        · simp [h1, h2, h3, SignedCoeff.toField]
  change (∑ w, _) = _
  rw [Finset.sum_congr rfl (fun w _ ↦ hterm w), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, he, a, c, d]

theorem ZEq.blockQDef (I : LineInterval) (b : Fin b₀) (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
    ZEq k Φ (W (l ++ [tagBlockQ I b] ++ r))
      (W (l ++ [tagBlock I b (.ulzr true)] ++ r) - W (l ++ [tagBlock I b (.ulzr false)] ++ r)) := by
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (.inr (.inr (.blockQDef I b))) hc
  rw [blockQPoly, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_add, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word,
    FreeWordAlg.wrap_word] at h
  change HasVal k Φ (_ - (_ - _)) 0
  have he : ∀ A B C : FreeWordAlg k, A - (B - C) = A + C - B := fun _ _ _ ↦ by abel
  rw [he]
  exact h

/-- The short interval as a line interval. -/
abbrev ShortInterval.line (I : ShortInterval) : LineInterval := ⟨I.1, Or.inl I.2⟩

theorem ShortInterval.start_le (I : ShortInterval) : I.1.start.val + 2 ≤ 12 := by
  have := I.1.hbound
  have := I.2
  omega

/-- The second step of a short interval. -/
abbrev ShortInterval.next (I : ShortInterval) : Fin 12 := ⟨I.1.start.val + 1, by have := I.start_le; omega⟩

/-- The four active positions of a short interval. -/
abbrev ShortInterval.pos (I : ShortInterval) (i : ℕ) (hi : i < 4 := by decide) : Fin 26 :=
  ⟨2 * I.1.start.val + i, by have := I.start_le; omega⟩

theorem shortMaskLetters_eq_list (I : ShortInterval) (x : ShortMaskCoord) :
    shortMaskLetters I x =
      [tagD (I.pos 0) (x.1 0), tagD (I.pos 1) (x.1 1), tagD (I.pos 2) (x.1 2), tagD (I.pos 3) (x.1 3),
        tagD auxPos1 (x.2 0), tagD auxPos2 (x.2 1)] := by
  have h := shortLaw4Word_eq_word6 I x
  have h2 : shortLaw4Word I x = word6
      [tagD (I.pos 0) (x.1 0), tagD (I.pos 1) (x.1 1), tagD (I.pos 2) (x.1 2), tagD (I.pos 3) (x.1 3),
        tagD auxPos1 (x.2 0), tagD auxPos2 (x.2 1)] := rfl
  have h3 := congrArg toCompList (h.symm.trans h2)
  rw [word6, word6, toCompList_padRightWord _ _ (by simp), toCompList_padRightWord _ _ (by simp),
    length_shortMaskLetters] at h3
  simpa only [List.length_cons, List.length_nil, Nat.sub_self, List.replicate_zero, List.append_nil] using h3

section ShortRow

variable (hΦ : IsPreLineClean k X Y Φ)
variable (I : ShortInterval) (row : Fin b₀)

/-- First stage: the output selectors pass the slot transfer and the
diagonal units are absorbed by the interval operator. -/
theorem ZEq.shortStage1 (s : Bool) (y : Tag m₀) (ctx : List (Tag m₀)) (hctx : ctx.length ≤ 2) :
    ZEq k Φ (W ([tagF (slotPos1 I.1.start) y.1, tagF (slotPos2 I.1.start) y.2,
        tagBlock I.line row (.ulzr s)] ++ ctx))
      (W ([tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpLInterval I.line, tagMaskZ I.line row s, tagOpRFull] ++ ctx)) := by
  let a := I.1.start
  let F0 := tagF (slotPos1 a) y.1
  let F1 := tagF (slotPos2 a) y.2
  let G0 := tagF auxPos1 y.1
  let G1 := tagF auxPos2 y.2
  let D0 := tagD (slotPos1 a) ⟨0, m₀_pos⟩
  let D1 := tagD (slotPos2 a) ⟨0, m₀_pos⟩
  let Li := tagOpLInterval I.line
  let Z := tagMaskZ I.line row s
  let Rf : Tag m₀ := tagOpRFull
  let U0 := tagOpU a 0
  let U1 := tagOpU a 1
  have h1 := ZEq.ulzrDef k Φ [F0, F1] ctx I.line row s (by simp; omega)
  have h2 := ZEq.lzrDef k Φ [F0, F1, tagOpUSlot a] ctx I.line row s (by simp; omega)
  have h3 := ZEq.zrDef k Φ [F0, F1, tagOpUSlot a, Li] ctx I.line row s (by simp; omega)
  have h4 := ZEq.opUSlotDef k Φ [F0, F1] ([Li, Z, Rf] ++ ctx) a (by simp; omega)
  have h5 := ZEq.symm (ZEq.opUComm k Φ [F0] ([U1, Li, Z, Rf] ++ ctx) a 0 (slotPos2 a) (positionRowKind y.2)
    (by simp [slotPos1, slotPos2, auxPos1, Fin.ext_iff]; omega) (by simp; omega))
  have h6 := ZEq.posFMulU k Φ [] ([F1, U1, Li, Z, Rf] ++ ctx) a 0 y.1 (by simp; omega)
  have h7 := ZEq.posFMulU k Φ [D0, G0] ([Li, Z, Rf] ++ ctx) a 1 y.2 (by simp; omega)
  have h8 := ZEq.unitComm k Φ [D0, G0] ([Li, Z, Rf] ++ ctx) (slotPos2 a) auxPos2
    (by simp [slotPos2, auxPos2, Fin.ext_iff]; omega) (.d ⟨0, m₀_pos⟩) (positionRowKind y.2) (by simp; omega)
  have h9 := ZEq.posDZeroMulL k Φ [D0, G0, G1] ([Z, Rf] ++ ctx) I.line ⟨1, by simp [I.2]⟩ (by simp; omega)
  have h10 := ZEq.unitComm k Φ [] ([G1, Li, Z, Rf] ++ ctx) (slotPos1 a) auxPos1
    (by simp [slotPos1, auxPos1, Fin.ext_iff]; omega) (.d ⟨0, m₀_pos⟩) (positionRowKind y.1) (by simp; omega)
  have h11 := ZEq.unitComm k Φ [G0] ([Li, Z, Rf] ++ ctx) (slotPos1 a) auxPos2
    (by simp [slotPos1, auxPos2, Fin.ext_iff]; omega) (.d ⟨0, m₀_pos⟩) (positionRowKind y.2) (by simp; omega)
  have h12 := ZEq.posDZeroMulL k Φ [G0, G1] ([Z, Rf] ++ ctx) I.line ⟨0, by simp [I.2]⟩ (by simp; omega)
  simp only [← tagF_eq_posUnit, tagPosUnit_d, List.cons_append, List.nil_append, List.append_assoc, ite_true,
    ite_false, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, F0, F1, G0, G1, D0, D1, Li, Z, Rf, U0, U1,
    a] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  exact ((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans
    h9).trans h10).trans h11).trans h12

/-- Second stage: the mask is replaced by its diagonal summands. -/
theorem ZEq.shortStage2 (hΦ : IsPreLineClean k X Y Φ) (s : Bool) (y : Tag m₀) (ctx : List (Tag m₀)) (hctx : ctx.length ≤ 2) :
    ZEq k Φ (W ([tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpLInterval I.line, tagMaskZ I.line row s, tagOpRFull] ++ ctx))
      (∑ x ∈ shortMaskCoords I row s, W ([tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpLInterval I.line] ++
        shortMaskLetters I x ++ [tagOpRFull] ++ ctx)) := by
  have h := ZEq.long k Φ (shortMaskLawSlot I row s) (shortMaskValue_zero k I row s hΦ) _ _
    (shortMaskLawPoly k I row s) [tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpLInterval I.line]
    ([tagOpRFull] ++ ctx) (by simp; omega)
  rw [FreeWordAlg.wrap_word, FreeWordAlg.wrap_sum] at h
  simp_rw [FreeWordAlg.wrap_word] at h
  simpa only [shortMaskTag, List.cons_append, List.nil_append, List.append_assoc] using h

/-- Third stage: the auxiliary selectors keep only the matching summands. -/
theorem ZEq.shortStage3 (y : Tag m₀) (x : ShortMaskCoord) (ctx : List (Tag m₀)) (hctx : ctx.length ≤ 2) :
    ZEq k Φ (W ([tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpLInterval I.line] ++
        shortMaskLetters I x ++ [tagOpRFull] ++ ctx))
      (if y.1 = x.2 0 ∧ y.2 = x.2 1 then
        W ([tagOpLInterval I.line, tagD (I.pos 0) (x.1 0), tagD (I.pos 1) (x.1 1), tagD (I.pos 2) (x.1 2),
          tagD (I.pos 3) (x.1 3), tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpRFull] ++ ctx) else 0) := by
  have hs := I.start_le
  have hI := I.2
  let Li := tagOpLInterval I.line
  let E0 := tagD (I.pos 0) (x.1 0)
  let E1 := tagD (I.pos 1) (x.1 1)
  let E2 := tagD (I.pos 2) (x.1 2)
  let E3 := tagD (I.pos 3) (x.1 3)
  let A0 := tagD auxPos1 (x.2 0)
  let A1 := tagD auxPos2 (x.2 1)
  let G0 := tagF auxPos1 y.1
  let G1 := tagF auxPos2 y.2
  let Rf : Tag m₀ := tagOpRFull
  have hLc (p : Fin 26) (hp : 24 ≤ p.val) (u : PosUnitKind m₀) (l r : List (Tag m₀))
      (hc : l.length + 2 + r.length ≤ 12) :
      ZEq k Φ (W (l ++ [tagPosUnit p u, Li] ++ r)) (W (l ++ [Li, tagPosUnit p u] ++ r)) :=
    ZEq.symm (ZEq.opLPrefixComm k Φ l r I.line _ p u (by
      have hI2 : (I.line).1.len = 2 := I.2
      have hs2 : (I.line).1.start = I.1.start := rfl
      rw [hs2]
      omega) hc)
  have hpc (p q : Fin 26) (hpq : p.val ≠ q.val) (u v : PosUnitKind m₀) (l r : List (Tag m₀))
      (hc : l.length + 2 + r.length ≤ 12) :=
    ZEq.unitComm k Φ l r p q (fun h ↦ hpq (congrArg Fin.val h)) u v hc
  -- move the second auxiliary selector
  have m1 := hLc auxPos2 (by decide) (positionRowKind y.2) [G0] ([E0, E1, E2, E3, A0, A1, Rf] ++ ctx) (by simp; omega)
  have m2 := hpc auxPos2 (I.pos 0) (by simp [auxPos2]; omega) (positionRowKind y.2) (.d (x.1 0)) [G0, Li]
    ([E1, E2, E3, A0, A1, Rf] ++ ctx) (by simp; omega)
  have m3 := hpc auxPos2 (I.pos 1) (by simp [auxPos2]; omega) (positionRowKind y.2) (.d (x.1 1)) [G0, Li, E0]
    ([E2, E3, A0, A1, Rf] ++ ctx) (by simp; omega)
  have m4 := hpc auxPos2 (I.pos 2) (by simp [auxPos2]; omega) (positionRowKind y.2) (.d (x.1 2)) [G0, Li, E0, E1]
    ([E3, A0, A1, Rf] ++ ctx) (by simp; omega)
  have m5 := hpc auxPos2 (I.pos 3) (by simp [auxPos2]; omega) (positionRowKind y.2) (.d (x.1 3)) [G0, Li, E0, E1, E2]
    ([A0, A1, Rf] ++ ctx) (by simp; omega)
  have m6 := hpc auxPos2 auxPos1 (by decide) (positionRowKind y.2) (.d (x.2 0)) [G0, Li, E0, E1, E2, E3]
    ([A1, Rf] ++ ctx) (by simp; omega)
  have m7 := ZEq.fdProduct k Φ [G0, Li, E0, E1, E2, E3, A0] ([Rf] ++ ctx) auxPos2 y.2 (x.2 1) (by simp; omega)
  -- move the first auxiliary selector
  have n1 := hLc auxPos1 (by decide) (positionRowKind y.1) [] ([E0, E1, E2, E3, A0, G1, Rf] ++ ctx) (by simp; omega)
  have n2 := hpc auxPos1 (I.pos 0) (by simp [auxPos1]; omega) (positionRowKind y.1) (.d (x.1 0)) [Li]
    ([E1, E2, E3, A0, G1, Rf] ++ ctx) (by simp; omega)
  have n3 := hpc auxPos1 (I.pos 1) (by simp [auxPos1]; omega) (positionRowKind y.1) (.d (x.1 1)) [Li, E0]
    ([E2, E3, A0, G1, Rf] ++ ctx) (by simp; omega)
  have n4 := hpc auxPos1 (I.pos 2) (by simp [auxPos1]; omega) (positionRowKind y.1) (.d (x.1 2)) [Li, E0, E1]
    ([E3, A0, G1, Rf] ++ ctx) (by simp; omega)
  have n5 := hpc auxPos1 (I.pos 3) (by simp [auxPos1]; omega) (positionRowKind y.1) (.d (x.1 3)) [Li, E0, E1, E2]
    ([A0, G1, Rf] ++ ctx) (by simp; omega)
  have n6 := ZEq.fdProduct k Φ [Li, E0, E1, E2, E3] ([G1, Rf] ++ ctx) auxPos1 y.1 (x.2 0) (by simp; omega)
  rw [shortMaskLetters_eq_list]
  simp only [← tagF_eq_posUnit, tagPosUnit_d, List.cons_append, List.nil_append, List.append_assoc,
    G0, G1, E0, E1, E2, E3, A0, A1, Li, Rf] at m1 m2 m3 m4 m5 m6 m7 n1 n2 n3 n4 n5 n6 ⊢
  have hm := (((((m1.trans m2).trans m3).trans m4).trans m5).trans m6).trans m7
  by_cases h2 : y.2 = x.2 1
  · rw [if_pos h2] at hm
    by_cases h1 : y.1 = x.2 0
    · rw [if_pos h1] at n6
      rw [if_pos ⟨h1, h2⟩]
      exact hm.trans (((((n1.trans n2).trans n3).trans n4).trans n5).trans n6)
    · rw [if_neg h1] at n6
      rw [if_neg (fun h ↦ h1 h.1)]
      exact hm.trans (((((n1.trans n2).trans n3).trans n4).trans n5).trans n6)
  · rw [if_neg h2] at hm
    rw [if_neg (fun h ↦ h2 h.2)]
    exact hm

/-- Fourth stage: the interval operator turns the diagonal units into selectors. -/
theorem ZEq.shortStage4 (x : Fin 4 → Fin m₀) (rest : List (Tag m₀)) (hrest : rest.length ≤ 5) :
    ZEq k Φ (W ([tagOpLInterval I.line, tagD (I.pos 0) (x 0), tagD (I.pos 1) (x 1), tagD (I.pos 2) (x 2),
        tagD (I.pos 3) (x 3)] ++ rest))
      (W ([tagF (I.pos 0) (x 0), tagF (I.pos 1) (x 1), tagF (I.pos 2) (x 2), tagF (I.pos 3) (x 3)] ++ rest)) := by
  have hs := I.start_le
  have hI := I.2
  let LI := I.line
  let E (i : ℕ) (hi : i < 4) := tagD (I.pos i hi) (x ⟨i, hi⟩)
  let F (i : ℕ) (hi : i < 4) := tagF (I.pos i hi) (x ⟨i, hi⟩)
  let L (i : ℕ) (hi : i < 4) := tagOpL ⟨2 * I.1.start.val + i, by omega⟩
  let P (i : ℕ) (hi : i < 2 * I.1.len) := tagOpLPrefix LI ⟨i, hi⟩
  have hLi : tagOpLInterval I.line = P 3 (by omega) := by
    simp only [tagOpLInterval, P, LI]
    congr 2
    omega
  have hcomm (j i : ℕ) (hj : j < 4) (hi : i < 4) (hji : i ≠ j) (l r : List (Tag m₀))
      (hc : l.length + 2 + r.length ≤ 12) :
      ZEq k Φ (W (l ++ [L j hj, E i hi] ++ r)) (W (l ++ [E i hi, L j hj] ++ r)) :=
    ZEq.opLComm k Φ l r _ (I.pos i hi) (.d (x ⟨i, hi⟩)) (by simp; omega) hc
  have hmul (j : ℕ) (hj : j < 4) (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
      ZEq k Φ (W (l ++ [L j hj, E j hj] ++ r)) (W (l ++ [F j hj] ++ r)) :=
    ZEq.opLMulD k Φ l r ⟨2 * I.1.start.val + j, by omega⟩ (x ⟨j, hj⟩) hc
  have hdef (j : ℕ) (hj : j < 2 * I.1.len) (hj0 : j ≠ 0) (hj4 : j < 4) (l r : List (Tag m₀))
      (hc : l.length + 2 + r.length ≤ 12) :
      ZEq k Φ (W (l ++ [P j hj] ++ r)) (W (l ++ [P (j - 1) (by omega), L j hj4] ++ r)) :=
    ZEq.opLPrefixDef_succ k Φ l r LI ⟨j, hj⟩ hj0 hc
  have hdef0 (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
      ZEq k Φ (W (l ++ [P 0 (by omega)] ++ r)) (W (l ++ [L 0 (by omega)] ++ r)) :=
    ZEq.opLPrefixDef_zero k Φ l r LI ⟨0, by omega⟩ rfl hc
  rw [hLi]
  have s1 := hdef 3 (by omega) (by omega) (by omega) [] ([E 0 (by omega), E 1 (by omega), E 2 (by omega),
    E 3 (by omega)] ++ rest) (by simp; omega)
  have s2 := hcomm 3 0 (by omega) (by omega) (by omega) [P 2 (by omega)] ([E 1 (by omega), E 2 (by omega),
    E 3 (by omega)] ++ rest) (by simp; omega)
  have s3 := hcomm 3 1 (by omega) (by omega) (by omega) [P 2 (by omega), E 0 (by omega)] ([E 2 (by omega),
    E 3 (by omega)] ++ rest) (by simp; omega)
  have s4 := hcomm 3 2 (by omega) (by omega) (by omega) [P 2 (by omega), E 0 (by omega), E 1 (by omega)]
    ([E 3 (by omega)] ++ rest) (by simp; omega)
  have s5 := hmul 3 (by omega) [P 2 (by omega), E 0 (by omega), E 1 (by omega), E 2 (by omega)] rest (by simp; omega)
  have t1 := hdef 2 (by omega) (by omega) (by omega) [] ([E 0 (by omega), E 1 (by omega), E 2 (by omega),
    F 3 (by omega)] ++ rest) (by simp; omega)
  have t2 := hcomm 2 0 (by omega) (by omega) (by omega) [P 1 (by omega)] ([E 1 (by omega), E 2 (by omega),
    F 3 (by omega)] ++ rest) (by simp; omega)
  have t3 := hcomm 2 1 (by omega) (by omega) (by omega) [P 1 (by omega), E 0 (by omega)] ([E 2 (by omega),
    F 3 (by omega)] ++ rest) (by simp; omega)
  have t4 := hmul 2 (by omega) [P 1 (by omega), E 0 (by omega), E 1 (by omega)] ([F 3 (by omega)] ++ rest)
    (by simp; omega)
  have u1 := hdef 1 (by omega) (by omega) (by omega) [] ([E 0 (by omega), E 1 (by omega), F 2 (by omega),
    F 3 (by omega)] ++ rest) (by simp; omega)
  have u2 := hcomm 1 0 (by omega) (by omega) (by omega) [P 0 (by omega)] ([E 1 (by omega), F 2 (by omega),
    F 3 (by omega)] ++ rest) (by simp; omega)
  have u3 := hmul 1 (by omega) [P 0 (by omega), E 0 (by omega)] ([F 2 (by omega), F 3 (by omega)] ++ rest)
    (by simp; omega)
  have v1 := hdef0 [] ([E 0 (by omega), F 1 (by omega), F 2 (by omega), F 3 (by omega)] ++ rest) (by simp; omega)
  have v2 := hmul 0 (by omega) [] ([F 1 (by omega), F 2 (by omega), F 3 (by omega)] ++ rest) (by simp; omega)
  simp only [List.cons_append, List.nil_append, List.append_assoc] at s1 s2 s3 s4 s5 t1 t2 t3 t4 u1 u2 u3 v1 v2 ⊢
  exact (((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans t1).trans t2).trans t3).trans t4).trans
    u1).trans u2).trans u3).trans v1).trans v2)

/-- Fifth stage: the auxiliary selectors are removed against the auxiliary shifts. -/
theorem ZEq.shortStage5 (y : Tag m₀) (F : List (Tag m₀)) (hF : F.length = 4) (ctx : List (Tag m₀))
    (hctx : ctx.length ≤ 2) :
    ZEq k Φ (W (F ++ [tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpRFull] ++ ctx))
      (W (F ++ [tagProj .aux] ++ ctx)) := by
  let G0 := tagF auxPos1 y.1
  let G1 := tagF auxPos2 y.2
  let R0 : Tag m₀ := tagOpR 0
  let R1 : Tag m₀ := tagOpR 1
  have r1 := ZEq.opRFullDef k Φ (F ++ [G0, G1]) ctx (by simp; omega)
  have r2 := ZEq.symm (ZEq.opRComm k Φ (F ++ [G0]) ([R1] ++ ctx) 0 auxPos2 (positionRowKind y.2)
    (by decide) (by simp; omega))
  have r3 := ZEq.posFMulR k Φ (F ++ [G0, R0]) ctx 1 y.2 (by simp; omega)
  have r4 := ZEq.posFMulR k Φ F ([tagD auxPos2 ⟨0, m₀_pos⟩] ++ ctx) 0 y.1 (by simp; omega)
  have r5 := ZEq.symm (ZEq.projAuxDef k Φ F ctx (by omega))
  simp only [← tagF_eq_posUnit, List.cons_append, List.nil_append, List.append_assoc, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ite_true, ite_false, G0, G1, R0, R1]
    at r1 r2 r3 r4 r5 ⊢
  exact (((r1.trans r2).trans r3).trans r4).trans r5

/-- The input selectors of the four active positions. -/
abbrev shortInputSelectors (I : ShortInterval) (x : Fin 4 → Fin m₀) : List (Tag m₀) :=
  [tagF (I.pos 0) (x 0), tagF (I.pos 1) (x 1), tagF (I.pos 2) (x 2), tagF (I.pos 3) (x 3)]

/-- Equation (6) for one sign of the block extractor. -/
theorem ZEq.shortRowSigned (hΦ : IsPreLineClean k X Y Φ) (s : Bool) (y : Tag m₀) (ctx : List (Tag m₀))
    (hctx : ctx.length ≤ 2) :
    ZEq k Φ (W ([tagF (slotPos1 I.1.start) y.1, tagF (slotPos2 I.1.start) y.2,
        tagBlock I.line row (.ulzr s)] ++ ctx))
      (∑ x ∈ shortMaskCoords I row s, if y.1 = x.2 0 ∧ y.2 = x.2 1 then
        W (shortInputSelectors I x.1 ++ [tagProj .aux] ++ ctx) else 0) := by
  refine (ZEq.shortStage1 k Φ I row s y ctx hctx).trans ((ZEq.shortStage2 k Φ I row hΦ s y ctx hctx).trans
    (ZEq.sum _ _ _ fun x _ ↦ (ZEq.shortStage3 k Φ I y x ctx hctx).trans (ZEq.ite _ (fun _ ↦ ?_)
      (fun _ ↦ ZEq.refl _))))
  have h4 := ZEq.shortStage4 k Φ I x.1 ([tagF auxPos1 y.1, tagF auxPos2 y.2, tagOpRFull] ++ ctx)
    (by simp; omega)
  have h5 := ZEq.shortStage5 k Φ y (shortInputSelectors I x.1) rfl ctx hctx
  simp only [List.cons_append, List.nil_append, List.append_assoc, shortInputSelectors] at h4 h5 ⊢
  exact h4.trans h5

/-- Equation (6): the output selectors in front of the block extractor. -/
theorem ZEq.shortRowEq (hΦ : IsPreLineClean k X Y Φ) (y : Tag m₀) (ctx : List (Tag m₀))
    (hctx : ctx.length ≤ 2) :
    ZEq k Φ (W ([tagF (slotPos1 I.1.start) y.1, tagF (slotPos2 I.1.start) y.2, tagBlockQ I.line row] ++ ctx))
      ((∑ x ∈ shortMaskCoords I row true, if y.1 = x.2 0 ∧ y.2 = x.2 1 then
          W (shortInputSelectors I x.1 ++ [tagProj .aux] ++ ctx) else 0) -
        ∑ x ∈ shortMaskCoords I row false, if y.1 = x.2 0 ∧ y.2 = x.2 1 then
          W (shortInputSelectors I x.1 ++ [tagProj .aux] ++ ctx) else 0) := by
  have h := ZEq.blockQDef k Φ I.line row [tagF (slotPos1 I.1.start) y.1, tagF (slotPos2 I.1.start) y.2] ctx
    (by simp; omega)
  have ht := ZEq.shortRowSigned k Φ I row hΦ true y ctx hctx
  have hf := ZEq.shortRowSigned k Φ I row hΦ false y ctx hctx
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h ht hf ⊢
  exact h.trans (ht.sub hf)

end ShortRow

end GorensteinSymmetry.Part1
