module

public import GorensteinSymmetry.Part1.ShortLawSupport

/-! # Dependency order of the extra-definition equations -/

public noncomputable section

namespace GorensteinSymmetry.Part1

set_option maxRecDepth 12000

/-- Transposes are ordered by their successive positions, followed by the
operators that read them and then by the final row definitions. -/
def ExtraDefIdx.rank : ExtraDefIdx → ℕ
  | .gaPStar _ | .eTerm _ => 0
  | .transC _ p | .transG _ p => p.val + 1
  | .eRow => 1
  | .qOp _ => 27
  | .lrScalar _ | .lrE _ _ | .lrQ _ _ _ | .lrG _ _ _ => 28

theorem ExtraDefIdx.rank_lt (e : ExtraDefIdx) : e.rank < 29 := by
  cases e <;> simp only [ExtraDefIdx.rank] <;> omega

theorem tagExtra_injective : Function.Injective tagExtra := by
  intro e f h
  exact NamedTagConst0.extraDef.inj (Sum.inl.inj (namedTagEmb.injective h))

theorem isConstTag_tagExtra (e : ExtraDefIdx) : isConstTag (tagExtra e) = false := by
  rw [tagExtra, isConstTag_namedTagEmb]
  rfl

/-- The tag is an ordinary tag or an extra tag of rank strictly below `n`. -/
@[expose] def BeforeExtraRank (n : ℕ) (t : Tag m₀) : Prop :=
  ∀ e, t = tagExtra e → e.rank < n

theorem beforeExtraRank_mono {n m : ℕ} (h : n ≤ m) {t : Tag m₀}
    (ht : BeforeExtraRank n t) : BeforeExtraRank m t :=
  fun e he ↦ (ht e he).trans_le h

theorem beforeExtraRank_tagExtra (n : ℕ) (e : ExtraDefIdx) :
    BeforeExtraRank n (tagExtra e) ↔ e.rank < n :=
  ⟨fun h ↦ h e rfl, fun h _ he ↦ tagExtra_injective he ▸ h⟩

theorem beforeExtraRank_baseTag (n : ℕ) {t : Tag m₀} (h : ∀ e, t ≠ tagExtra e) :
    BeforeExtraRank n t :=
  fun e he ↦ (h e he).elim

theorem beforeExtraRank_const (n : ℕ) {t : Tag m₀} (ht : isConstTag t = true) :
    BeforeExtraRank n t := by
  apply beforeExtraRank_baseTag
  intro e he
  rw [he, isConstTag_tagExtra] at ht
  contradiction

@[local simp] theorem beforeExtraRank_u (n : ℕ) : BeforeExtraRank n tagU :=
  beforeExtraRank_const n isConstTag_tagU

@[local simp] theorem beforeExtraRank_proj (n : ℕ) (p : ProjTag) : BeforeExtraRank n (tagProj p) :=
  beforeExtraRank_const n (isConstTag_tagProj p)

@[local simp] theorem beforeExtraRank_labelProj (n : ℕ) (v : Vertex) :
    BeforeExtraRank n (tagLabelProj v) :=
  beforeExtraRank_const n (isConstTag_tagLabelProj v)

@[local simp] theorem beforeExtraRank_scalar (n : ℕ) (s : ScalarArrowIdx) : BeforeExtraRank n (tagScalar s) := by
  apply beforeExtraRank_baseTag
  intro e h
  cases namedTagEmb.injective h

@[local simp] theorem beforeExtraRank_row (n : ℕ) (f : InFamIdx) : BeforeExtraRank n (tagRow f) := by
  apply beforeExtraRank_baseTag
  intro e h
  cases namedTagEmb.injective h

@[local simp] theorem beforeExtraRank_col (n : ℕ) (f : OutFamIdx) : BeforeExtraRank n (tagCol f) := by
  apply beforeExtraRank_baseTag
  intro e h
  cases namedTagEmb.injective h

@[local simp] theorem beforeExtraRank_step (n : ℕ) (J : StepInterval) : BeforeExtraRank n (tagStep J) := by
  apply beforeExtraRank_baseTag
  intro e h
  cases namedTagEmb.injective h

@[local simp] theorem beforeExtraRank_moveOp (n : ℕ) (j : Fin 22) : BeforeExtraRank n (tagMoveOp j) := by
  apply beforeExtraRank_baseTag
  intro e h
  cases namedTagEmb.injective h

@[local simp] theorem beforeExtraRank_x (n : ℕ) (p : Fin 26) (i : Fin m₀) : BeforeExtraRank n (tagX p i) :=
  beforeExtraRank_const n (isConstTag_tagX p i)

@[local simp] theorem beforeExtraRank_f (n : ℕ) (p : Fin 26) (i : Fin m₀) : BeforeExtraRank n (tagF p i) :=
  beforeExtraRank_const n (isConstTag_tagF p i)

theorem beforeExtraRank_word6 (n : ℕ) (l : List (Tag m₀)) (h : ∀ t ∈ l, BeforeExtraRank n t) (i : Fin 6) :
    BeforeExtraRank n (word6 l i) := by
  rw [word6]
  by_cases hi : 6 - 1 - i.val < l.length
  · rw [padRightWord_apply_of_lt _ _ _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [padRightWord_apply_of_ge _ _ _ _ (Nat.le_of_not_gt hi)]
    exact beforeExtraRank_u n

namespace WordLaw

/-- A predicate holds on each word with a nonzero displayed coefficient. -/
@[expose] def OnSupport {n m : ℕ} (L : WordLaw n m) (P : (Fin n → Tag m) → Prop) : Prop :=
  ∀ w, L w ≠ .zero → P w

theorem OnSupport.sub {n m : ℕ} {P : (Fin n → Tag m) → Prop} {a b : Fin n → Tag m}
    (ha : P a) (hb : P b) : (WordLaw.sub a b).OnSupport P := by
  intro w h
  classical
  by_cases h₁ : w = a
  · exact h₁ ▸ ha
  by_cases h₂ : w = b
  · exact h₂ ▸ hb
  simp [WordLaw.sub, h₁, h₂] at h

theorem OnSupport.subPred {n m : ℕ} {ι : Type*} [Fintype ι] {P : (Fin n → Tag m) → Prop}
    {a : Fin n → Tag m} {p : ι → Bool} {f : ι → Fin n → Tag m}
    (ha : P a) (hf : ∀ i, p i = true → P (f i)) : (WordLaw.subPred a p f).OnSupport P := by
  intro w h
  classical
  by_cases h₁ : w = a
  · exact h₁ ▸ ha
  by_cases h₂ : ∃ i, p i = true ∧ f i = w
  · obtain ⟨i, hi, rfl⟩ := h₂
    exact hf i hi
  simp [WordLaw.subPred, h₁, h₂] at h

theorem OnSupport.subSum {n m : ℕ} {ι : Type*} [Fintype ι] {P : (Fin n → Tag m) → Prop}
    {a : Fin n → Tag m} {f : ι → Fin n → Tag m}
    (ha : P a) (hf : ∀ i, P (f i)) : (WordLaw.subSum a f).OnSupport P :=
  OnSupport.subPred ha fun i _ ↦ hf i

theorem OnSupport.subTwo {n m : ℕ} {P : (Fin n → Tag m) → Prop} {a b c : Fin n → Tag m}
    (ha : P a) (hb : P b) (hc : P c) : (WordLaw.subTwo a b c).OnSupport P := by
  intro w h
  classical
  by_cases h₁ : w = a
  · exact h₁ ▸ ha
  by_cases h₂ : w = b ∨ w = c
  · rcases h₂ with rfl | rfl
    · exact hb
    · exact hc
  simp [WordLaw.subTwo, h₁, h₂] at h

theorem OnSupport.subTwoAddOne {n m : ℕ} {P : (Fin n → Tag m) → Prop} {a b c d : Fin n → Tag m}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) : (WordLaw.subTwoAddOne a b c d).OnSupport P := by
  intro w h
  classical
  by_cases h₁ : w = a ∨ w = d
  · rcases h₁ with rfl | rfl
    · exact ha
    · exact hd
  by_cases h₂ : w = b ∨ w = c
  · rcases h₂ with rfl | rfl
    · exact hb
    · exact hc
  simp [WordLaw.subTwoAddOne, h₁, h₂] at h

end WordLaw

private def ExtraDefIdx.validWord (e : ExtraDefIdx) (w : Fin 6 → Tag m₀) : Prop :=
  w = word6 [tagExtra e] ∨ ∀ i, BeforeExtraRank e.rank (w i)

/-- Every displayed right-hand word uses only ordinary or earlier extra tags. -/
theorem extraDefWord_beforeRank (e : ExtraDefIdx) :
    (extraDefWord e).OnSupport (fun w ↦ w = word6 [tagExtra e] ∨ ∀ i, BeforeExtraRank e.rank (w i)) := by
  change (extraDefWord e).OnSupport e.validWord
  have head : e.validWord (word6 [tagExtra e]) := Or.inl rfl
  have rightSide (l : List (Tag m₀)) (h : ∀ t ∈ l, BeforeExtraRank e.rank t) :
      e.validWord (word6 l) :=
    Or.inr (beforeExtraRank_word6 e.rank l h)
  cases e with
  | gaPStar a =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.sub head
    apply rightSide
    simp
  | transC f p =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.subSum head
    intro ij
    apply rightSide
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals try solve | simp
    split
    · exact beforeExtraRank_col _ _
    · rw [beforeExtraRank_tagExtra, ExtraDefIdx.rank, ExtraDefIdx.rank]
      change p.val - 1 + 1 < p.val + 1
      omega
  | transG a p =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.subSum head
    intro ij
    apply rightSide
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals try solve | simp
    split
    · simp [beforeExtraRank_tagExtra, ExtraDefIdx.rank]
    · rw [beforeExtraRank_tagExtra, ExtraDefIdx.rank, ExtraDefIdx.rank]
      change p.val - 1 + 1 < p.val + 1
      omega
  | eTerm a =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.sub head
    apply rightSide
    simp
  | eRow =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.subSum head
    intro a
    apply rightSide
    simp [beforeExtraRank_tagExtra, ExtraDefIdx.rank]
  | qOp f =>
    rcases f with (s | f) | (f | a) <;>
      simp only [extraDefWord] <;> apply WordLaw.OnSupport.sub head <;>
      apply rightSide <;>
      simp [beforeExtraRank_tagExtra, ExtraDefIdx.rank]
  | lrScalar s =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.subTwoAddOne head <;>
      apply rightSide <;> simp [beforeExtraRank_tagExtra, ExtraDefIdx.rank]
  | lrE s y =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.subTwo head <;>
      apply rightSide <;> simp [beforeExtraRank_tagExtra, ExtraDefIdx.rank]
  | lrQ s y f =>
    simp only [extraDefWord]
    apply WordLaw.OnSupport.subTwo head <;>
      apply rightSide <;> simp
  | lrG s y f =>
    cases f <;> dsimp only [extraDefWord] <;> apply WordLaw.OnSupport.subTwo head <;>
      apply rightSide <;> simp

/-- The single-letter left-hand term has coefficient one. -/
theorem extraDefWord_head (e : ExtraDefIdx) : extraDefWord e (word6 [tagExtra e]) = .pos := by
  cases e <;> try solve | simp [extraDefWord, WordLaw.sub, WordLaw.subPred, WordLaw.subSum,
    WordLaw.subTwo, WordLaw.subTwoAddOne]
  case qOp f => rcases f with (s | f) | (f | a) <;> simp [extraDefWord, WordLaw.sub]


private lemma evalWordMonoid_map_congr {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (f : Tag m₀ → R) (g : Tag m₀ → S) {n : ℕ} (w : Fin n → Tag m₀)
    (h : ∀ i, g (w i) = φ (f (w i))) :
    evalWordMonoid g w = φ (evalWordMonoid f w) := by
  induction n with
  | zero => simp [evalWordMonoid]
  | succ n ih =>
    rw [evalWordMonoid, evalWordMonoid, map_mul, h, ih _ (fun i ↦ h i.castSucc)]

/-- The extra-definition laws determine all extra letters from the ordinary ones.
The comparison may take place along a ring homomorphism, e.g. evaluation on a
representation. -/
theorem eq_of_extraDefWord {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (f : Tag m₀ → R) (g : Tag m₀ → S)
    (hf : ∀ e, (extraDefWord e).eval (evalWordMonoid f) = 0)
    (hg : ∀ e, (extraDefWord e).eval (evalWordMonoid g) = 0)
    (hu : f tagU = 1) (hv : g tagU = 1)
    (h : ∀ t, (∀ e, t ≠ tagExtra e) → g t = φ (f t)) :
    ∀ t, g t = φ (f t) := by
  suffices aux : ∀ n t, BeforeExtraRank n t → g t = φ (f t) from
    fun t ↦ aux 29 t (fun e _ ↦ e.rank_lt)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht
    by_cases he : ∃ e, t = tagExtra e
    · obtain ⟨e, rfl⟩ := he
      have H := congrArg₂ (· - ·) (hg e) (congrArg φ (hf e))
      rw [WordLaw.eval, WordLaw.eval, map_sum, ← Finset.sum_sub_distrib, map_zero, sub_zero,
        Finset.sum_eq_single_of_mem (word6 [tagExtra e]) (Finset.mem_univ _)] at H
      · rw [extraDefWord_head, SignedCoeff.act, SignedCoeff.act,
          word6, evalWordMonoid_padRight m₀_pos g hv 6 _ (by simp),
          evalWordMonoid_padRight m₀_pos f hu 6 _ (by simp)] at H
        simpa using sub_eq_zero.mp H
      · intro w _ hw
        by_cases hz : extraDefWord e w = .zero
        · simp [hz, SignedCoeff.act]
        · have hall := (extraDefWord_beforeRank e w hz).resolve_left hw
          rw [evalWordMonoid_map_congr φ f g w (fun i ↦ ih e.rank (ht e rfl) _ (hall i))]
          cases extraDefWord e w <;> simp [SignedCoeff.act]
    · exact h t fun e hte ↦ he ⟨e, hte⟩

end GorensteinSymmetry.Part1
