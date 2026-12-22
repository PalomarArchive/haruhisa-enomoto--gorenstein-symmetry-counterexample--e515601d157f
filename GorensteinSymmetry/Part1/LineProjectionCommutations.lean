module

public import GorensteinSymmetry.Part1.LineStructuralWords

/-! # Propagating position commutations to named projection products -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

set_option maxRecDepth 12000

/-- The two factors in the short definition of a named projection. -/
def ProjTag.factors : ProjTag → AllProjTag × AllProjTag
  | .slot a => (Sum.inl (slotPos1 a), Sum.inl (slotPos2 a))
  | .aux => (Sum.inl auxPos1, Sum.inl auxPos2)
  | .slotPrefix j =>
      if h : j.val = 0 then (Sum.inr (.slot ⟨0, by decide⟩), Sum.inr (.slot ⟨1, by decide⟩))
      else (Sum.inr (.slotPrefix ⟨j.val - 1, by omega⟩), Sum.inr (.slot ⟨j.val + 1, by omega⟩))
  | .star => (Sum.inr (.slotPrefix ⟨10, by decide⟩), Sum.inr .aux)

private theorem allProjTag_ne_padding (P : AllProjTag) : tagAllProj P ≠ tagU := by
  cases P with
  | inl p => exact tagD_ne_tagU p _
  | inr P =>
    change tagProj P ≠ tagU
    rw [tagProj, tagU, ← namedTagEmb_u]
    intro h
    cases namedTagEmb.injective h

/-- The two-factor definition of a projection can be used inside a fitting word. -/
theorem HasVal.projDefinition {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep) (P : ProjTag)
    (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagProj P] ++ r) -
      FreeWordAlg.word k (l ++ [tagAllProj P.factors.1, tagAllProj P.factors.2] ++ r)) 0 := by
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (Sum.inr (Sum.inr (.projDef P))) hc
  have hpoly : shortLawConstWord (.projDef P) =
      WordLaw.sub (word2_1 (tagProj P)) (word2 (tagAllProj P.factors.1) (tagAllProj P.factors.2)) := by
    cases P with
    | slot _ => rfl
    | aux => rfl
    | slotPrefix j =>
      by_cases hj : j.val = 0 <;> simp [shortLawConstWord, ProjTag.factors, hj, tagAllProj]
    | star => rfl
  change HasVal k Φ (FreeWordAlg.wrap k l (wordLawUnpad k (shortLawConstWord (.projDef P))) r) 0 at h
  have hne := word2_1_ne_word2_of_right (a := tagProj P) (c := tagAllProj P.factors.1)
    (allProjTag_ne_padding P.factors.2).symm
  rw [hpoly, word2_1_eq_pad, word2_eq_pad] at h
  rw [word2_1_eq_pad, word2_eq_pad] at hne
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

private theorem ProjTag.factors_support (P : ProjTag) :
    P.factors.1.support ⊆ P.support ∧ P.factors.2.support ⊆ P.support := by
  cases P with
  | slot a => simp [ProjTag.factors, AllProjTag.support, ProjTag.support]
  | aux => simp [ProjTag.factors, AllProjTag.support, ProjTag.support]
  | star => simp [ProjTag.support]
  | slotPrefix j =>
    by_cases h : j.val = 0
    · simp only [ProjTag.factors, dite_eq_left h, AllProjTag.support, ProjTag.support, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1, slotPos2]
      omega
    · simp only [ProjTag.factors, dite_eq_right h, AllProjTag.support, ProjTag.support]
      constructor
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter,
          Finset.mem_univ, true_and, slotPos1, slotPos2]
        omega

/-- The scalar or step commutation equation using a named projection. -/
abbrev projectionCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (P : ProjTag) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl s => .scalarCommConst0 s (.proj P)
    | Sum.inr J => .stepCommProj J P))

private theorem projectionCommWord (t : ScalarArrowIdx ⊕ StepInterval) (P : ProjTag)
    (ht : ∀ p ∈ P.support, positionCommActive t p) :
    wordLawUnpad k (longLawWord (projectionCommSlot t P)) =
      FreeWordAlg.word k [positionCommTag t, tagProj P] - FreeWordAlg.word k [tagProj P, positionCommTag t] := by
  have h : positionCommTag t ≠ tagProj P := by
    cases t with
    | inl s =>
      intro h
      cases namedTagEmb.injective (show tagScalar s = tagProj P from h)
    | inr J =>
      intro h
      cases namedTagEmb.injective (show tagStep J = tagProj P from h)
  have hp : longLawWord (projectionCommSlot t P) =
      WordLaw.sub (word6 [positionCommTag t, tagProj P]) (word6 [tagProj P, positionCommTag t]) := by
    cases t with
    | inl s => rfl
    | inr J =>
      have hdisj : Disjoint P.support J.activePos := Finset.disjoint_left.mpr fun _ hp ↦ ht _ hp
      simp only [longLawWord, longStructLawWord, ite_eq_left hdisj]
      rfl
  rw [hp]
  apply wordLawUnpad_sub_pad k _ _ (by simp) (by simp)
  intro he
  exact h (congrFun he ⟨5, by decide⟩)

/-- The commutator with a named projection has a value in any fitting context. -/
theorem HasVal.projectionComm {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep) (t : ScalarArrowIdx ⊕ StepInterval)
    (P : ProjTag) (ht : ∀ p ∈ P.support, positionCommActive t p)
    (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [positionCommTag t, tagProj P] ++ r) -
      FreeWordAlg.word k (l ++ [tagProj P, positionCommTag t] ++ r))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ (projectionCommSlot t P)) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r (projectionCommSlot t P) hc
  rw [projectionCommWord k t P ht, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

private def projectionDepth : AllProjTag → ℕ
  | Sum.inl _ => 0
  | Sum.inr (.slot _) | Sum.inr .aux => 1
  | Sum.inr (.slotPrefix j) => j.val + 2
  | Sum.inr .star => 13

private theorem ProjTag.factors_depth (P : ProjTag) :
    projectionDepth P.factors.1 < projectionDepth (Sum.inr P) ∧
      projectionDepth P.factors.2 < projectionDepth (Sum.inr P) := by
  cases P with
  | slot a => simp [ProjTag.factors, projectionDepth]
  | aux => simp [ProjTag.factors, projectionDepth]
  | star => decide
  | slotPrefix j =>
    by_cases h : j.val = 0
    · simp [ProjTag.factors, projectionDepth, h]
    · simp only [ProjTag.factors, dite_eq_right h, projectionDepth]
      omega

/-- After normalizing the position units, the binary projection equations
propagate commutation at every projection supported on active positions. -/
theorem projectionCommValue_zero {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ) (hz : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (P : ProjTag) (ht : ∀ p ∈ P.support, positionCommActive t p) :
    longOp k Φ (projectionCommSlot t P) = 0 := by
  let v := positionCommTag t
  let W := FreeWordAlg.word k
  have go (n : ℕ) : ∀ A : AllProjTag, projectionDepth A < n →
      (∀ p ∈ A.support, positionCommActive t p) → ∀ l r : List (Tag m₀), l.length + 6 + r.length ≤ 12 →
      HasVal k Φ (W (l ++ [v, tagAllProj A] ++ r) - W (l ++ [tagAllProj A, v] ++ r)) 0 := by
    induction n with
    | zero => intro A hA; omega
    | succ n ih =>
      intro A hA ha l r hc
      cases A with
      | inl p =>
        have hp : positionCommActive t p := ha p (by simp [AllProjTag.support])
        have h := HasVal.positionComm k Φ t p (.d ⟨0, m₀_pos⟩) hp l r hc
        rw [hz, HomOp.zero_rmul, HomOp.lmul_zero] at h
        exact h
      | inr Q =>
        let a := tagAllProj Q.factors.1
        let b := tagAllProj Q.factors.2
        let c := tagProj Q
        have hfac := Q.factors_depth
        have hsup := Q.factors_support
        have h₁ : HasVal k Φ (W [v, a, b] - W [a, v, b]) 0 := by
          have h := ih Q.factors.1 (by omega) (fun _ hp ↦ ha _ (hsup.1 hp)) [] [b] (by simp)
          simpa only [List.nil_append, List.cons_append] using h
        have h₂ : HasVal k Φ (W [a, v, b] - W [a, b, v]) 0 := by
          have h := ih Q.factors.2 (by omega) (fun _ hp ↦ ha _ (hsup.2 hp)) [a] [] (by simp)
          simpa only [List.nil_append, List.cons_append, List.append_nil] using h
        have h₃ : HasVal k Φ (W [v, c] - W [v, a, b]) 0 := by
          simpa only [List.nil_append, List.cons_append, List.append_nil] using
            HasVal.projDefinition k Φ Q [v] [] (by simp)
        have h₄ : HasVal k Φ (W [c, v] - W [a, b, v]) 0 := by
          simpa only [List.nil_append, List.cons_append] using HasVal.projDefinition k Φ Q [] [v] (by simp)
        have h₄' : HasVal k Φ (W [a, b, v] - W [c, v]) 0 := by simpa only [neg_sub, neg_zero] using h₄.neg
        have hzero : HasVal k Φ (W [v, c] - W [c, v]) 0 := by
          simpa only [add_zero] using ((h₃.trans h₁).trans h₂).trans h₄'
        have h := HasVal.projectionComm k Φ t Q ha [] [] (by simp)
        simp only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] at h
        have hQ := h.eq_of_same_poly hΦ hzero
        have h := HasVal.projectionComm k Φ t Q ha l r hc
        rw [hQ, HomOp.zero_rmul, HomOp.lmul_zero] at h
        exact h
  have h := go (projectionDepth (Sum.inr P) + 1) (Sum.inr P) (Nat.lt_succ_self _) ht [] [] (by simp)
  have h' := HasVal.projectionComm k Φ t P ht [] [] (by simp)
  simp only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] at h'
  exact h'.eq_of_same_poly hΦ h

end GorensteinSymmetry.Part1
