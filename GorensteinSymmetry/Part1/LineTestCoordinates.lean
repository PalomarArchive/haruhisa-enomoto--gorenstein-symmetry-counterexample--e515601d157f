module

public import GorensteinSymmetry.Part1.LineBlockTestValues

/-! # Reading coordinates of test values that intertwine position units -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable {k : Type u} [Field k]

namespace HomOp

variable {L L' : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]

/-- Right multiplication by a position unit selects the column and
replaces its value at that position. -/
theorem rmul_posUnit (M : HomOp k L L') (p : Fin 26) (a b : Fin m₀)
    (i j : Vertex) (x z : PosVec m₀) :
    rmul M (EndOp.ofUniformPosMat (posUnit p a b)) i j x z =
      if x p = b then M i j (Function.update x p a) z else 0 := by
  unfold EndOp.ofUniformPosMat
  rw [rmul_ofPosMat]
  exact posUnit_sum p a b x (fun y ↦ M i j y z)

/-- Left multiplication by a position unit selects the row and
replaces its value at that position. -/
theorem posUnit_lmul (M : HomOp k L L') (p : Fin 26) (a b : Fin m₀)
    (i j : Vertex) (x z : PosVec m₀) :
    lmul (EndOp.ofUniformPosMat (posUnit p a b)) M i j x z =
      if z p = a then M i j x (Function.update z p b) else 0 := by
  unfold EndOp.ofUniformPosMat
  rw [ofPosMat_lmul]
  exact sum_posUnit p a b z (M i j x)

/-- Intertwining the diagonal at a position forces agreement of the
input and output coordinates wherever the value is nonzero. -/
theorem entry_eq_zero_of_posD (M : HomOp k L L') (p : Fin 26)
    (h : ∀ a, lmul (EndOp.ofUniformPosMat (posD p a)) M =
      rmul M (EndOp.ofUniformPosMat (posD p a)))
    (i j : Vertex) (x z : PosVec m₀) (hxz : x p ≠ z p) :
    M i j x z = 0 := by
  have h' := congrArg (fun T : HomOp k L L' ↦ T i j x z) (h (x p))
  rw [posD, posUnit_lmul, rmul_posUnit, ite_eq_right (Ne.symm hxz), ite_eq_left rfl,
    Function.update_eq_self] at h'
  exact h'.symm

/-- Intertwining the first column units makes simultaneous changes in
the input and output of a shared position immaterial. -/
theorem entry_eq_zeroCoord_of_posColumn (M : HomOp k L L') (p : Fin 26)
    (h : ∀ a, lmul (EndOp.ofUniformPosMat (posUnit p a positionZero)) M =
      rmul M (EndOp.ofUniformPosMat (posUnit p a positionZero)))
    (i j : Vertex) (x z : PosVec m₀) (hxz : x p = z p) :
    M i j x z = M i j (Function.update x p positionZero) (Function.update z p positionZero) := by
  let x₀ := Function.update x p positionZero
  have h' := congrArg (fun T : HomOp k L L' ↦ T i j x₀ z) (h (x p))
  rw [posUnit_lmul, rmul_posUnit, ite_eq_left hxz.symm] at h'
  have hs : x₀ p = positionZero := Function.update_self _ _ _
  rw [ite_eq_left hs] at h'
  have he : Function.update x₀ p (x p) = x := by
    rw [show x₀ = Function.update x p positionZero from rfl, Function.update_idem, Function.update_eq_self]
  rw [he] at h'
  exact h'.symm

/-- If the first column units on a finite set of positions intertwine a
value, all those matched positions can be set to zero at once. -/
theorem entry_eq_zeroCoords_of_posColumns (M : HomOp k L L') (S : Finset (Fin 26))
    (h : ∀ p ∈ S, ∀ a, lmul (EndOp.ofUniformPosMat (posUnit p a positionZero)) M =
      rmul M (EndOp.ofUniformPosMat (posUnit p a positionZero)))
    (i j : Vertex) (x z : PosVec m₀) (hxz : ∀ p ∈ S, x p = z p) :
    M i j x z = M i j (fun p ↦ if p ∈ S then positionZero else x p)
      (fun p ↦ if p ∈ S then positionZero else z p) := by
  induction S using Finset.induction_on generalizing x z with
  | empty => simp
  | insert p S hp ih =>
    have hs := entry_eq_zeroCoord_of_posColumn M p (h p (Finset.mem_insert_self _ _)) i j x z
      (hxz p (Finset.mem_insert_self _ _))
    rw [hs]
    have hz (v : PosVec m₀) : (fun q ↦ if q ∈ S then positionZero else Function.update v p positionZero q) =
        (fun q ↦ if q ∈ insert p S then positionZero else v q) := by
      funext q
      by_cases hqp : q = p
      · subst q
        simp [hp]
      · simp [hqp, Function.update_of_ne]
    rw [ih (fun q hq ↦ h q (Finset.mem_insert_of_mem hq)) _ _ (by
      intro q hq
      have hqp : q ≠ p := fun he ↦ hp (he ▸ hq)
      simp only [Function.update_of_ne hqp]
      exact hxz q (Finset.mem_insert_of_mem hq)), hz, hz]

end HomOp

variable (k)
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

/-- A line-block value has only matched entries on positions outside the block. -/
theorem lineBlockTest_offPosition_zero (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (r : Fin b₀)
    (p : Fin 26) (hp : p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2)
    (i j : Vertex) (x z : PosVec m₀) (hxz : x p ≠ z p) :
    longOp k Φ (lineBlockTestSlot I r) i j x z = 0 := by
  apply HomOp.entry_eq_zero_of_posD _ p _ i j x z hxz
  intro a
  have h := lineBlockTest_positionComm k I r hΦ p (.d a) hp
  change HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagD p a))) _ =
    HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagD p a))) at h
  rwa [diagEval k X, diagEval k Y] at h

/-- Matched coordinates outside a block and away from its auxiliary positions
can be normalized to the first vector without changing the block value. -/
theorem lineBlockTest_offPositions_read (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (r : Fin b₀)
    (S : Finset (Fin 26)) (hS : ∀ p ∈ S, p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2)
    (i j : Vertex) (x z : PosVec m₀) (hxz : ∀ p ∈ S, x p = z p) :
    longOp k Φ (lineBlockTestSlot I r) i j x z =
      longOp k Φ (lineBlockTestSlot I r) i j (fun p ↦ if p ∈ S then positionZero else x p)
        (fun p ↦ if p ∈ S then positionZero else z p) := by
  apply HomOp.entry_eq_zeroCoords_of_posColumns _ S _ i j x z hxz
  intro p hp a
  have h := lineBlockTest_positionComm k I r hΦ p (positionColumnKind a) (hS p hp)
  change HomOp.lmul (positionUnitEval k Y p (positionColumnKind a)) _ =
    HomOp.rmul _ (positionUnitEval k X p (positionColumnKind a)) at h
  rw [positionColumnKind_eval, positionColumnKind_eval] at h
  unfold fullPositionEval at h
  rwa [evalCommonOp_ofUniformPosMat, evalCommonOp_ofUniformPosMat] at h

end GorensteinSymmetry.Part1
