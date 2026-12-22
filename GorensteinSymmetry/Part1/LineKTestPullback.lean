module

public import GorensteinSymmetry.Part1.LineKRelationRead
public import GorensteinSymmetry.Part1.LineTestPullback

/-! # Recovering the matrix-unit product tests under relation substitution -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The assignment reads exactly the ordinary matrix-unit product values. -/
@[expose] def AgreesWithKProducts (g : ARelAssign k X.toCRep Y.toCRep) : Prop :=
  ∀ u v w (h₁ : u.level < v.level) (h₂ : v.level < w.level) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v),
    g (.inl (.kComp u v w h₁ h₂ e₂ e₁)) = readKComp k (Φ := Φ) h₁ h₂ e₂ e₁

/-- Agreement on the recovered ordinary product relations gives agreement
on every matrix-unit product test. -/
theorem testK_eq_substRelPullback (hΦ : IsStructuralClean k X Y Φ)
    (g : ARelAssign k X.toCRep Y.toCRep) (hg : AgreesWithKProducts k (Φ := Φ) g)
    (t : TestKIdx) (P : LongInterval) :
    Φ (.inr (.longLineTest P (.inr (.testK t)))) =
      substRelPullback k X.toCRep Y.toCRep g (.inr (.longLineTest P (.inr (.testK t)))) := by
  unfold AgreesWithKProducts at hg
  apply test_eq_substRelPullback_of_array k hΦ.toIsPreLineClean
  funext i j x z
  rw [testKValue_read_array k hΦ t i j x z]
  by_cases hi : i = t.sourceLabel
  · subst i
    by_cases hj : j = t.targetLabel
    · subst j
      rw [dite_eq_left rfl, dite_eq_left rfl]
      by_cases hp : t.supportsEntry x z
      · rw [ite_eq_left hp]
        cases t with
        | dd s₂ s₁ h =>
          have hxz : x = z := hp
          unfold evalTestArray relCommonOpOfTest MatrixTest.assign MatrixTest.relation
          simp only [TestKIdx.sourceLabel, TestKIdx.targetLabel, dite_true, ite_eq_left hxz,
            evalRelPoly_single, hg]
          simpa only [readKPair, readKProduct, KUnitClass.toKUnit] using!
            (readKComp_of_pair k (Φ := Φ) (.scalar s₁) (.scalar s₂) h).symm
        | b_d f s h =>
          have hz : z = posZero m₀_pos := hp
          unfold evalTestArray relCommonOpOfTest MatrixTest.assign MatrixTest.relation
          simp only [TestKIdx.sourceLabel, TestKIdx.targetLabel, dite_true, ite_eq_left hz,
            evalRelPoly_single, hg]
          have hh := readKComp_of_pair k (Φ := Φ) (.scalar s) (.inFam f ((hIdxEquivPos m₀).symm x)) h
          simpa only [readKPair, readKProduct, KUnitClass.toKUnit, Equiv.apply_symm_apply] using! hh.symm
        | d_c s f h =>
          have hx : x = posZero m₀_pos := hp
          unfold evalTestArray relCommonOpOfTest MatrixTest.assign MatrixTest.relation
          simp only [TestKIdx.sourceLabel, TestKIdx.targetLabel, dite_true, ite_eq_left hx,
            evalRelPoly_single, hg]
          have hh := readKComp_of_pair k (Φ := Φ) (.outFam f ((hIdxEquivPos m₀).symm z)) (.scalar s) h
          simpa only [readKPair, readKProduct, KUnitClass.toKUnit, Equiv.apply_symm_apply] using! hh.symm
        | c_b c f h =>
          rcases c with ⟨b, cb⟩
          rcases f with ⟨fb, a⟩
          change a = b at h
          subst b
          unfold evalTestArray relCommonOpOfTest MatrixTest.assign MatrixTest.relation
          simp only [TestKIdx.sourceLabel, TestKIdx.targetLabel, dite_true, ite_true, evalRelPoly_single, hg]
          have hh := readKComp_of_pair k (Φ := Φ) (.inFam ⟨fb, a⟩ ((hIdxEquivPos m₀).symm x))
            (.outFam ⟨a, cb⟩ ((hIdxEquivPos m₀).symm z)) rfl
          simpa only [readKPair, readKProduct, KUnitClass.toKUnit, Equiv.apply_symm_apply] using! hh.symm
        | c_exIn f v a h =>
          subst a
          have hx : x = posZero m₀_pos := hp
          unfold evalTestArray relCommonOpOfTest MatrixTest.assign MatrixTest.relation
          simp only [TestKIdx.sourceLabel, TestKIdx.targetLabel, dite_true, ite_eq_left hx,
            evalRelPoly_single, hg]
          have hh := readKComp_of_pair k (Φ := Φ) (.scalar (.extraIn v f.a))
            (.outFam f ((hIdxEquivPos m₀).symm z)) rfl
          simpa only [readKPair, readKProduct, KUnitClass.toKUnit, Equiv.apply_symm_apply] using! hh.symm
        | exOut_b a w f h =>
          subst a
          have hz : z = posZero m₀_pos := hp
          unfold evalTestArray relCommonOpOfTest MatrixTest.assign MatrixTest.relation
          simp only [TestKIdx.sourceLabel, TestKIdx.targetLabel, dite_true, ite_eq_left hz,
            evalRelPoly_single, hg]
          have hh := readKComp_of_pair k (Φ := Φ) (.inFam f ((hIdxEquivPos m₀).symm x))
            (.scalar (.extraOut f.a w)) rfl
          simpa only [readKPair, readKProduct, KUnitClass.toKUnit, Equiv.apply_symm_apply] using! hh.symm
      · rw [ite_eq_right hp]
        cases t <;>
          simp only [evalTestArray, relCommonOpOfTest, MatrixTest.assign,
            MatrixTest.relation, TestKIdx.supportsEntry, TestKIdx.sourceLabel,
            TestKIdx.targetLabel, dite_true] at hp ⊢
        all_goals first | exact False.elim (hp trivial) | simp only [ite_eq_right hp, evalRelPoly_zero]
    · rw [dite_eq_left rfl, dite_eq_right hj]
      cases t <;>
        simp only [evalTestArray, relCommonOpOfTest, MatrixTest.assign,
          MatrixTest.relation, TestKIdx.sourceLabel, TestKIdx.targetLabel,
          dite_true] at hj ⊢ <;>
        simp only [dite_eq_right hj, evalRelPoly_zero]
  · rw [dite_eq_right hi]
    cases t <;>
      simp only [evalTestArray, relCommonOpOfTest, MatrixTest.assign,
        MatrixTest.relation, TestKIdx.sourceLabel] at hi ⊢ <;>
      simp only [dite_eq_right hi, evalRelPoly_zero]

end GorensteinSymmetry.Part1
