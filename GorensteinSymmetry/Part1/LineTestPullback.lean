module

public import GorensteinSymmetry.Part1.LineRelationRead

/-! # From test arrays to substituted relation assignments -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Evaluating the relation symbols in a test array gives its common-block map. -/
@[expose] def evalTestArray (g : ARelAssign k X.toCRep Y.toCRep) (s : LongTestSlot b₀ m₀) :
    HomOp k X.X Y.X :=
  fun i j x z ↦ evalRelPoly k g (relCommonOpOfTest k s i j x z)

theorem evalRelPoly_zero (g : ARelAssign k X.toCRep Y.toCRep) (i j : Vertex) :
    evalRelPoly k g (0 : RelPoly k i j) = 0 := by
  simp [evalRelPoly]

theorem evalRelPoly_cast (g : ARelAssign k X.toCRep Y.toCRep)
    {i j i' j' : Vertex} (hi : i = i') (hj : j = j') (p : RelPoly k i j) :
    evalRelPoly k g (hi ▸ hj ▸ p : RelPoly k i' j') = (hi ▸ hj ▸ evalRelPoly k g p) := by
  cases hi
  cases hj
  rfl

/-- At each placement the raw substitution embeds precisely the evaluated
common-block test array. -/
theorem substRelPullback_longTest (g : ARelAssign k X.toCRep Y.toCRep)
    (I : LongInterval) (s : LongTestSlot b₀ m₀) :
    substRelPullback k X.toCRep Y.toCRep g (.inr (.longLineTest I s)) =
      HomOp.embedLine I.1.start.castSucc
        ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩ (evalTestArray k g s) := by
  apply LinearMap.ext
  intro f
  funext j β
  let a := I.1.start.castSucc
  let b : Fin 13 := ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
  change MatrixSpace m₀ X.X (.line a) at f
  change CoordIdx m₀ (.line b) j at β
  change (∑ i : Vertex, ∑ α : CoordIdx m₀ (.line a) i,
    evalRelPoly k g (embedRelLineOp k a b (relCommonOpOfTest k s) i j α β) (f i α)) =
      (HomOp.embedLine a b (evalTestArray k g s)) f j β
  cases β with
  | extra h hp =>
    change _ = 0
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro α _
    cases α <;> simp [embedRelLineOp, evalRelPoly_zero k g]
  | common z =>
    change _ = ∑ i : Vertex, ∑ x : HIdx m₀,
      evalRelPoly k g (relCommonOpOfTest k s i j (hIdxEquivPos m₀ x) (hIdxEquivPos m₀ z)) (f i (.common x))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (coordIdxEquiv m₀ (.line a) i).symm.sum_comp, Fintype.sum_sum_type]
    have he (α : { u : Unit // Vertex.line a = i ∧ Vertex.line a ≠ .p }) :
      evalRelPoly k g
        (embedRelLineOp k a b (relCommonOpOfTest k s) i j
          ((coordIdxEquiv m₀ (.line a) i).symm (.inr α)) (.common z))
        (f i ((coordIdxEquiv m₀ (.line a) i).symm (.inr α))) = 0 := by
      rcases α with ⟨⟨⟩, _, _⟩
      exact LinearMap.congr_fun (evalRelPoly_zero k g i j) _
    simp only [he, Finset.sum_const_zero, add_zero]
    rfl

/-- A cleaned assignment agrees with a substituted one at every placement
of a test if the test's common-block values agree. -/
theorem test_eq_substRelPullback_of_array (hΦ : IsPreLineClean k X Y Φ)
    (g : ARelAssign k X.toCRep Y.toCRep) (s : LongTestSlot b₀ m₀)
    (hs : longOp k Φ (.inr s) = evalTestArray k g s) (I : LongInterval) :
    Φ (.inr (.longLineTest I s)) = substRelPullback k X.toCRep Y.toCRep g (.inr (.longLineTest I s)) := by
  rw [substRelPullback_longTest]
  have h := embedLine_longOpAt k hΦ I (.inr s)
  rw [longOpAt_eq_longOp k hΦ, hs] at h
  exact h.symm

/-- Reading the ordinary line-relation values recovers every line-block test
of the substituted assignment. -/
theorem lineBlockTest_eq_substRelPullback (hΦ : IsStructuralClean k X Y Φ)
    (g : ARelAssign k X.toCRep Y.toCRep)
    (hg : ∀ a : LineRelIdx,
      a.toARel_src ▸ a.toARel_tgt ▸ g a.toARel = readLineRelation k (Φ := Φ) a)
    (I : LineInterval) (r : Fin b₀) (P : LongInterval) :
    Φ (.inr (.longLineTest P (.inr (.testLineBlock I r)))) =
      substRelPullback k X.toCRep Y.toCRep g (.inr (.longLineTest P (.inr (.testLineBlock I r)))) := by
  apply test_eq_substRelPullback_of_array k hΦ.toIsPreLineClean
  funext i j x z
  rw [lineBlockTest_read_array k hΦ I r i j x z]
  unfold evalTestArray relCommonOpOfTest
  by_cases hi : i = I.1.src
  · subst i
    by_cases hj : j = I.1.tgt
    · subst j
      by_cases h : lineBlockCond I x z
      · simp only [dite_true, ite_eq_left h]
        by_cases h₂ : I.1.len = 2
        · simp only [dite_eq_left h₂]
          cases hd : decodeShortRow r (rowTagOfPos I z) with
          | none => exact (evalRelPoly_zero k g _ _).symm
          | some s =>
            rw [evalRelPoly_single]
            exact (hg (.short ⟨I.1, h₂⟩ s)).symm
        · simp only [dite_eq_right h₂]
          cases hd : decodeLongRow r (rowTagOfPos I z) with
          | none => exact (evalRelPoly_zero k g _ _).symm
          | some s =>
            cases s with
            | inl s =>
              rw [evalRelPoly_single]
              exact (hg (.longStruct ⟨I.1, I.2.resolve_left h₂⟩ s)).symm
            | inr s =>
              rw [evalRelPoly_single]
              exact (hg (.longTest ⟨I.1, I.2.resolve_left h₂⟩ s)).symm
      · simp only [dite_true, ite_eq_right h, evalRelPoly_zero]
    · simp only [dite_true, dite_eq_right hj, evalRelPoly_zero]
  · simp only [dite_eq_right hi, evalRelPoly_zero]

end GorensteinSymmetry.Part1
