module

public import GorensteinSymmetry.Part1.LinePathWords

/-! # Row coordinates for blocks with fixed preceding and following words -/

public noncomputable section

namespace GorensteinSymmetry.Part1

set_option maxRecDepth 12000

/-- The two words around a block in the stack. -/
structure StackWordFrame {J : MultiInterval} (I : StackSub J) where
  before : Fin I.beforeLength → Tag m₀
  after : Fin I.afterLength → Tag m₀

namespace StackWordFrame

variable {J : MultiInterval} {I : StackSub J} (f : StackWordFrame I)

/-- Fill the center of the frame and read the entire ambient word. -/
@[expose] def word (w : Fin I.1.1.len → Tag m₀) : Fin J.1.len → Tag m₀ :=
  fun j ↦ Fin.append (Fin.append f.before w) f.after (Fin.cast I.length_eq.symm j)

theorem word_list (w : Fin I.1.1.len → Tag m₀) :
    List.ofFn (f.word w) = List.ofFn f.before ++ List.ofFn w ++ List.ofFn f.after := by
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append]
  exact (List.ofFn_congr I.length_eq (Fin.append (Fin.append f.before w) f.after)).symm

theorem word_before (w : Fin I.1.1.len → Tag m₀) (j : Fin J.1.len) (hj : j.val < I.beforeLength) :
    f.word w j = f.before ⟨j.val, hj⟩ := by
  rw [word]
  have he : Fin.cast I.length_eq.symm j =
      Fin.castAdd I.afterLength (Fin.castAdd I.1.1.len (⟨j.val, hj⟩ : Fin I.beforeLength)) := Fin.ext rfl
  rw [he, Fin.append_left, Fin.append_left]

theorem word_center (w : Fin I.1.1.len → Tag m₀) (j : Fin I.1.1.len) :
    f.word w ⟨I.beforeLength + j.val, by have := I.length_eq; have := j.isLt; omega⟩ = w j := by
  rw [word]
  have he : Fin.cast I.length_eq.symm (⟨I.beforeLength + j.val, by
      have := I.length_eq; have := j.isLt; omega⟩ : Fin J.1.len) =
      Fin.castAdd I.afterLength (Fin.natAdd I.beforeLength j) := Fin.ext rfl
  rw [he, Fin.append_left, Fin.append_right]

theorem word_after (w : Fin I.1.1.len → Tag m₀) (j : Fin I.afterLength) :
    f.word w ⟨I.beforeLength + I.1.1.len + j.val, by have := I.length_eq; have := j.isLt; omega⟩ = f.after j := by
  rw [word]
  have he : Fin.cast I.length_eq.symm (⟨I.beforeLength + I.1.1.len + j.val, by
      have := I.length_eq; have := j.isLt; omega⟩ : Fin J.1.len) =
      Fin.natAdd (I.beforeLength + I.1.1.len) j := Fin.ext rfl
  rw [he, Fin.append_right]

/-- The vector of the ambient word, with zero auxiliary positions. -/
@[expose] def pos (w : Fin I.1.1.len → Tag m₀) : PosVec m₀ :=
  wordToPos J.1 (posZero m₀_pos) (f.word w)

theorem pos_off (w : Fin I.1.1.len → Tag m₀) (p : Fin 26) (hp : p ∉ J.1.activePos) :
    f.pos w p = positionZero :=
  wordToPos_apply_off J.1 (posZero m₀_pos) (f.word w) hp

theorem posToWord_center (w : Fin I.1.1.len → Tag m₀) :
    posToWord I.1.1 (f.pos w) = w := by
  funext j
  have hlen := I.length_eq
  have h := congrFun (posToWord_wordToPos J.1 (posZero m₀_pos) (f.word w))
    ⟨I.beforeLength + j.val, by have := j.isLt; omega⟩
  rw [word_center] at h
  have hi : (⟨I.1.1.start.val + j.val, by
      have := I.1.1.hbound; have := j.isLt; omega⟩ : Fin 12) =
    ⟨J.1.start.val + (I.beforeLength + j.val), by
      have := I.1.1.hbound; have := I.bounds; have := j.isLt
      simp only [StackSub.beforeLength]
      omega⟩ := by
    apply Fin.ext
    have := I.bounds
    simp only [StackSub.beforeLength]
    omega
  simpa only [posToWord, pos, hi] using h

private theorem pos_indep_off_center (w w' : Fin I.1.1.len → Tag m₀)
    (p : Fin 26) (hp : p ∉ I.1.1.activePos) :
    f.pos w p = f.pos w' p := by
  by_cases hj : p ∈ J.1.activePos
  · rw [StepInterval.activePos, Finset.mem_filter] at hj hp
    simp only [Finset.mem_univ, true_and] at hj hp
    have hb := I.bounds
    have hlen := I.length_eq
    let i : Fin J.1.len := ⟨(p.val - 2 * J.1.start.val) / 2, by omega⟩
    have hi : f.word w i = f.word w' i := by
      by_cases he : i.val < I.beforeLength
      · rw [f.word_before w i he, f.word_before w' i he]
      · let j : Fin I.afterLength := ⟨i.val - (I.beforeLength + I.1.1.len), by
          have hi := i.isLt
          have hge : I.beforeLength + I.1.1.len ≤ i.val := by
            simp only [i, StackSub.beforeLength] at he ⊢
            omega
          omega⟩
        have hh : i = ⟨I.beforeLength + I.1.1.len + j.val, by have := j.isLt; omega⟩ := by
          apply Fin.ext
          simp only [j, i, StackSub.beforeLength] at he ⊢
          omega
        rw [hh, word_after, word_after]
    unfold pos wordToPos
    rw [dite_eq_left hj, dite_eq_left hj]
    change (if _ then (f.word w i).1 else (f.word w i).2) =
      (if _ then (f.word w' i).1 else (f.word w' i).2)
    rw [hi]
  · rw [f.pos_off w p hj, f.pos_off w' p hj]

/-- Overwriting the central coordinates gives the ambient vector with the
same frame. -/
theorem pos_replace (w w' : Fin I.1.1.len → Tag m₀) :
    wordToPos I.1.1 (f.pos w) w' = f.pos w' := by
  have h := wordToPos_posToWord I.1.1 (fun p hp ↦ f.pos_indep_off_center w' w p hp)
  rw [f.posToWord_center] at h
  exact h

end StackWordFrame

end GorensteinSymmetry.Part1
