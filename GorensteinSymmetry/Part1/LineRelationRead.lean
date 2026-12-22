module

public import GorensteinSymmetry.Part1.LineBlockTestRead

/-! # Recovering the ordinary line-relation values from the block tests -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The entry read at the first input and the encoded output tag of a block. -/
@[expose] def readLineBlockEntry (I : LineInterval) (r : Fin b₀) (t : Tag m₀) : X.X I.1.src →ₗ[k] Y.X I.1.tgt :=
  longOp k Φ (lineBlockTestSlot I r) I.1.src I.1.tgt (posZero m₀_pos) (slotOnlyPosVec I.1.start t)

/-- The row assigned to an ordinary line relation by the block test. -/
@[expose] def readLineRelation : (a : LineRelIdx) → X.X a.interval.src →ₗ[k] Y.X a.interval.tgt
  | .short I s =>
      readLineBlockEntry k (Φ := Φ) ⟨I.1, Or.inl I.2⟩ (shortLawEmb s).1 (shortLawEmb s).2
  | .longStruct I s =>
      readLineBlockEntry k (Φ := Φ) ⟨I.1, Or.inr I.2⟩ (longLawEmb (.inl s)).1 (longLawEmb (.inl s)).2
  | .longTest I s =>
      readLineBlockEntry k (Φ := Φ) ⟨I.1, Or.inr I.2⟩ (longLawEmb (.inr s)).1 (longLawEmb (.inr s)).2

theorem decodeShortRow_eq_some {r : Fin b₀} {t : Tag m₀} {s : ShortLawSlot b₀ m₀} :
    decodeShortRow r t = some s ↔ shortLawEmb s = (r, t) := by
  constructor
  · intro h
    unfold decodeShortRow at h
    split at h
    · rename_i he
      rcases Option.some.inj h with rfl
      exact he.choose_spec
    · cases h
  · rintro h
    rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]
    exact decodeShortRow_shortLawEmb s

theorem decodeLongRow_eq_some {r : Fin b₀} {t : Tag m₀} {s : LongLawSlot b₀ m₀} :
    decodeLongRow r t = some s ↔ longLawEmb s = (r, t) := by
  constructor
  · intro h
    unfold decodeLongRow at h
    split at h
    · rename_i he
      rcases Option.some.inj h with rfl
      exact he.choose_spec
    · cases h
  · rintro h
    rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]
    exact decodeLongRow_longLawEmb s

/-- The entire line-block test value is the array of recovered ordinary
line-relation entries prescribed by substitution. -/
theorem lineBlockTest_read_array (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval)
    (r : Fin b₀) (i j : Vertex) (x z : PosVec m₀) :
    longOp k Φ (lineBlockTestSlot I r) i j x z =
      if hi : i = I.1.src then
        if hj : j = I.1.tgt then
          if lineBlockCond I x z then
            hi.symm ▸ hj.symm ▸
              if h2 : I.1.len = 2 then
                match decodeShortRow r (rowTagOfPos I z) with
                | none => 0
                | some s => readLineRelation k (Φ := Φ) (.short ⟨I.1, h2⟩ s)
              else
                have h6 : I.1.len = 6 := I.2.resolve_left h2
                match decodeLongRow r (rowTagOfPos I z) with
                | none => 0
                | some (.inl s) => readLineRelation k (Φ := Φ) (.longStruct ⟨I.1, h6⟩ s)
                | some (.inr s) => readLineRelation k (Φ := Φ) (.longTest ⟨I.1, h6⟩ s)
          else 0
        else 0
      else 0 := by
  split
  · rename_i hi
    split
    · rename_i hj
      split
      · rename_i h
        subst i j
        simp only
        split
        · rename_i h₂
          cases hd : decodeShortRow r (rowTagOfPos I z) with
          | none =>
            exact lineBlockTestValue_unusedRow k hΦ I r z (fun _ ↦ hd) (fun h₆ ↦ by omega) _ _ _
          | some s =>
            rw [lineBlockTest_entry_read k hΦ I r _ _ x z h]
            have he := decodeShortRow_eq_some.mp hd
            change readLineBlockEntry k (Φ := Φ) I r (rowTagOfPos I z) =
                readLineBlockEntry k (Φ := Φ) I (shortLawEmb s).1 (shortLawEmb s).2
            rw [he]
        · rename_i h₂
          cases hd : decodeLongRow r (rowTagOfPos I z) with
          | none =>
            exact lineBlockTestValue_unusedRow k hΦ I r z (fun h ↦ (h₂ h).elim) (fun _ ↦ hd) _ _ _
          | some s =>
            rw [lineBlockTest_entry_read k hΦ I r _ _ x z h]
            have he := decodeLongRow_eq_some.mp hd
            cases s with
            | inl s =>
              change readLineBlockEntry k (Φ := Φ) I r (rowTagOfPos I z) =
                readLineBlockEntry k (Φ := Φ) I (longLawEmb (.inl s)).1 (longLawEmb (.inl s)).2
              rw [he]
            | inr s =>
              change readLineBlockEntry k (Φ := Φ) I r (rowTagOfPos I z) =
                readLineBlockEntry k (Φ := Φ) I (longLawEmb (.inr s)).1 (longLawEmb (.inr s)).2
              rw [he]
      · rename_i h
        by_contra hn
        exact h (lineBlockTest_entry_support k hΦ I r i j x z hn).2.2
    · rename_i hj
      by_contra hn
      exact hj (lineBlockTest_entry_support k hΦ I r i j x z hn).2.1
  · rename_i hi
    by_contra hn
    exact hi (lineBlockTest_entry_support k hΦ I r i j x z hn).1

end GorensteinSymmetry.Part1
