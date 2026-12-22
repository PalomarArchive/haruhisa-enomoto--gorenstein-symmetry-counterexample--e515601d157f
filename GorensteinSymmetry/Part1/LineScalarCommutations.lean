module

public import GorensteinSymmetry.Part1.LineBlockCommutations

/-! # Uniform constants commuting with scalar letters -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The long slot for a scalar letter and a named constant. -/
abbrev scalarConstCommSlot (s : ScalarArrowIdx) (c : NamedTagConst0) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (.scalarCommConst0 s c))

theorem scalarConstCommPoly (s : ScalarArrowIdx) (c : NamedTagConst0) (hc : c.isUniformConst = true) :
    wordLawUnpad k (longLawWord (scalarConstCommSlot s c)) =
      FreeWordAlg.word k [tagScalar s, namedTagEmb (Sum.inl c)] -
        FreeWordAlg.word k [namedTagEmb (Sum.inl c), tagScalar s] := by
  have hconst : c.isConstant = true := by
    cases c <;> simp_all [NamedTagConst0.isUniformConst, NamedTagConst0.isConstant]
  have hne : positionCommTag (.inl s) ≠ namedTagEmb (Sum.inl c) := by
    intro h
    have hc' := congrArg isConstTag h
    rw [isConstTag_positionCommTag, isConstTag_namedTagEmb] at hc'
    change false = c.isConstant at hc'
    simp [hconst] at hc'
  apply constantCommPoly k (.inl s) _ _ hne
  simp only [longLawWord, longStructLawWord, hc, ite_true, positionCommTag]

/-- Inactive long relations have unpadded polynomial and value both zero. -/
theorem longOp_eq_zero_of_zeroWordLaw (hΦ : IsPreLineClean k X Y Φ) (s : LongLawSlot b₀ m₀)
    (h : longLawWord s = zeroWordLaw 6 m₀) : longOp k Φ s = 0 := by
  have h' := HasVal.ofLong (k := k) (Φ := Φ) [] [] s (by simp)
  simp only [h, wordLawUnpad_zero, FreeWordAlg.wrap_zero, evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] at h'
  exact h'.eq_zero hΦ

/-- The padding letter commutes with every tag with zero value. -/
theorem CommutesWithZeroValue.padding (t : Tag m₀) : CommutesWithZeroValue k Φ t tagU := by
  intro l r hc
  have hu : stripU [tagU] = [] := by simp [stripU_cons]
  have he : FreeWordAlg.word k (l ++ [t, tagU] ++ r) = FreeWordAlg.word k (l ++ [tagU, t] ++ r) := by
    unfold FreeWordAlg.word
    congr 1
    change stripU (l ++ ([t] ++ [tagU]) ++ r) = stripU (l ++ ([tagU] ++ [t]) ++ r)
    simp only [stripU_append, hu, List.append_nil, List.nil_append]
  rw [he, sub_self]
  exact HasVal.zero (k := k)

/-- The scalar commutator with the padding letter has zero value. -/
theorem scalarPaddingCommValue_zero (hΦ : IsPreLineClean k X Y Φ) (s : ScalarArrowIdx) :
    longOp k Φ (scalarConstCommSlot s .u) = 0 := by
  have h := scalarConstCommPoly k s .u rfl
  rw [namedTagEmb_u] at h
  have hp := CommutesWithZeroValue.padding k (Φ := Φ) (tagScalar s) [] [] (by simp)
  simp only [List.nil_append, List.append_nil] at hp
  exact (CommutesWithZeroValue.of_long k hΦ (tagScalar s) tagU _ h hp).1

private def moveBit (i : Fin 22) (n : Fin 5) : Tag m₀ :=
  if i.val.testBit n.val then tagX ⟨n.val, by omega⟩ ⟨1, two_le_m₀⟩ else tagU

private theorem moveBitCommutes (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (i : Fin 22) (n : Fin 5) : CommutesWithZeroValue k Φ (tagScalar s) (moveBit i n) := by
  unfold moveBit
  split_ifs
  · obtain ⟨u, hu⟩ := tagX_as_posUnit ⟨n.val, by omega⟩ ⟨1, two_le_m₀⟩
    rw [hu]
    exact CommutesWithZeroValue.positionUnit k hpos (.inl s) ⟨n.val, by omega⟩ u trivial
  · exact CommutesWithZeroValue.padding k (tagScalar s)

private theorem moveOpDef_zero (i : Fin 22) (n : Fin 5) (hn : n.val = 0) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.moveOpDef i n)))) =
      FreeWordAlg.word k [tagMoveOpPre i n] - FreeWordAlg.word k [moveBit i n] := by
  have hne : tagMoveOpPre i n ≠ moveBit i n := by
    unfold moveBit
    split_ifs
    · obtain ⟨u, hu⟩ := tagX_as_posUnit ⟨n.val, by omega⟩ ⟨1, two_le_m₀⟩
      rw [hu]
      intro h
      cases namedTagEmb.injective h
    · rw [tagU, ← namedTagEmb_u, tagMoveOpPre]
      intro h
      cases namedTagEmb.injective h
  have hw : shortLawWord (.inr (.inr (.moveOpDef i n))) =
      WordLaw.sub (word2_1 (tagMoveOpPre i n)) (word2_1 (moveBit i n)) := by
    simp only [shortLawWord, shortLawConstWord, dite_eq_left hn, moveBit]
  have hwne : word2_1 (tagMoveOpPre i n) ≠ word2_1 (moveBit i n) :=
    fun h ↦ hne (word2_1_injective h)
  rw [hw]
  simp only [word2_1_eq_pad] at hwne ⊢
  exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hwne

private theorem moveOpDef_succ (i : Fin 22) (n : Fin 5) (hn : n.val ≠ 0) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.moveOpDef i n)))) = FreeWordAlg.word k [tagMoveOpPre i n] -
      FreeWordAlg.word k [tagMoveOpPre i ⟨n.val - 1, by omega⟩, moveBit i n] := by
  let q : Fin 5 := ⟨n.val - 1, by omega⟩
  have hne : tagMoveOpPre i n ≠ tagMoveOpPre i q := by
    intro h
    have he := (NamedTagConst0.moveOpPre.inj (Sum.inl.inj (namedTagEmb.injective h))).2
    have hv := congrArg Fin.val he
    dsimp only [q] at hv
    omega
  have hw : shortLawWord (.inr (.inr (.moveOpDef i n))) =
      WordLaw.sub (word2_1 (tagMoveOpPre i n)) (word2 (tagMoveOpPre i q) (moveBit i n)) := by
    simp only [shortLawWord, shortLawConstWord, dite_eq_right hn, moveBit, q]
  have hwne := word2_1_ne_word2_of_left (d := moveBit i n) hne
  rw [hw]
  simp only [word2_1_eq_pad, word2_eq_pad] at hwne ⊢
  exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hwne

/-- The scalar commutations with the position-transfer words follow from
the binary definitions of their successive prefixes. -/
theorem scalarMoveOpCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (i : Fin 22) (n : Fin 5) :
    longOp k Φ (scalarConstCommSlot s (.moveOpPre i n)) = 0 ∧
      CommutesWithZeroValue k Φ (tagScalar s) (tagMoveOpPre i n) := by
  let P (a : Fin 5) := longOp k Φ (scalarConstCommSlot s (.moveOpPre i a)) = 0 ∧
    CommutesWithZeroValue k Φ (tagScalar s) (tagMoveOpPre i a)
  have go (j : ℕ) : ∀ a : Fin 5, a.val < j → P a := by
    induction j with
    | zero => intro a ha; omega
    | succ j ih =>
      intro a ha
      have hp := scalarConstCommPoly k s (.moveOpPre i a) rfl
      have hb := moveBitCommutes k hpos s i a
      by_cases h : a.val = 0
      · refine CommutesWithZeroValue.of_shortWord k hΦ (tagScalar s) _ _ (.inr (.inr (.moveOpDef i a)))
          [moveBit i a] (by simp) hp (moveOpDef_zero k i a h) ?_
        intro b hb'
        simp only [List.mem_singleton] at hb'
        exact hb' ▸ hb
      · let a' : Fin 5 := ⟨a.val - 1, by omega⟩
        have hP := (ih a' (by dsimp only [a']; omega)).2
        refine CommutesWithZeroValue.of_shortWord k hΦ (tagScalar s) _ _ (.inr (.inr (.moveOpDef i a)))
          [tagMoveOpPre i a', moveBit i a] (by simp) hp (moveOpDef_succ k i a h) ?_
        intro b hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact hP
        · exact hb
  exact go (n.val + 1) n (Nat.lt_succ_self _)

end GorensteinSymmetry.Part1
