module

public import GorensteinSymmetry.Part1.LineStructuralWords
public import GorensteinSymmetry.Part1.MatrixUnitDerivations

/-! # Product identities for the values of position commutations -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k}
variable {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

/-- The common block of a commutation with a named position unit. -/
abbrev positionCommValue (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u : PosUnitKind m₀) :
    HomOp k X.X Y.X := longOp k Φ (positionCommSlot y p u)

/-- The operator given by a named unit at a position. -/
abbrev positionUnitEval (Z : ARep k) (p : Fin 26) (u : PosUnitKind m₀) : EndOp k Z.X :=
  Z.toCRep.evalCommonOp (substTagOp k (tagPosUnit p u))

/-- Comparing commutation through a named product with the corresponding
short product equation gives the Leibniz rule on the named units. -/
theorem positionCommValue_product (hΦ : IsPreLineClean k X Y Φ)
    (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (hy : positionCommActive y p)
    (u v : PosUnitKind m₀) (w : Option (PosUnitKind m₀)) (hprod : posUnitProd? m₀_pos u v = some w) :
    HomOp.rmul (positionCommValue k (Φ := Φ) y p u) (positionUnitEval k X p v) +
      HomOp.lmul (positionUnitEval k Y p u) (positionCommValue k (Φ := Φ) y p v) =
      w.elim 0 (positionCommValue k (Φ := Φ) y p) := by
  let a := positionCommTag y
  let b := tagPosUnit p u
  let c := tagPosUnit p v
  let W := FreeWordAlg.word k
  let d := positionCommValue k (Φ := Φ) y p
  have h₁ : HasVal k Φ (W [a, b, c] - W [b, a, c]) (HomOp.rmul (d u) (positionUnitEval k X p v)) := by
    simpa only [List.nil_append, List.cons_append, evalTagList_cons, evalTagList_nil, mul_one, HomOp.one_lmul] using
      HasVal.positionComm k Φ y p u hy [] [c] (by simp)
  have h₂ : HasVal k Φ (W [b, a, c] - W [b, c, a]) (HomOp.lmul (positionUnitEval k Y p u) (d v)) := by
    simpa only [List.cons_append, List.nil_append, List.append_nil, evalTagList_cons, evalTagList_nil,
      mul_one, HomOp.rmul_one] using
      HasVal.positionComm k Φ y p v hy [b] [] (by simp)
  have h₃ := HasVal.posUnitProduct k Φ p u v w hprod [a] [] (by simp)
  have h₄ := HasVal.posUnitProduct k Φ p u v w hprod [] [a] (by simp)
  refine (h₁.trans h₂).eq_of_same_poly hΦ ?_
  cases w with
  | none =>
    change HasVal k Φ (W [a, b, c] - 0) 0 at h₃
    change HasVal k Φ (W [b, c, a] - 0) 0 at h₄
    have hn : HasVal k Φ (0 - W [b, c, a]) 0 := by simpa only [neg_sub, neg_zero] using h₄.neg
    simpa only [zero_add, Option.elim] using h₃.trans hn
  | some z =>
    let e := tagPosUnit p z
    change HasVal k Φ (W [a, b, c] - W [a, e]) 0 at h₃
    change HasVal k Φ (W [b, c, a] - W [e, a]) 0 at h₄
    have hm : HasVal k Φ (W [a, e] - W [e, a]) (d z) := by
      simpa only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] using
        HasVal.positionComm k Φ y p z hy [] [] (by simp)
    have hn : HasVal k Φ (W [e, a] - W [b, c, a]) 0 := by simpa only [neg_sub, neg_zero] using h₄.neg
    simpa only [zero_add, add_zero, Option.elim] using (h₃.trans hm).trans hn

/-- The value obtained by commuting a letter through a word of position units. -/
def positionWordValue (y : ScalarArrowIdx ⊕ StepInterval) : List (Fin 26 × PosUnitKind m₀) → HomOp k X.X Y.X
  | [] => 0
  | (p, u) :: w =>
      HomOp.rmul (positionCommValue k (Φ := Φ) y p u)
        (evalTagList k X.toCRep (w.map fun v ↦ tagPosUnit v.1 v.2)) +
        HomOp.lmul (positionUnitEval k Y p u) (positionWordValue y w)

theorem positionWordValue_pair (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u v : PosUnitKind m₀) :
    positionWordValue k (Φ := Φ) y [(p, u), (p, v)] =
      HomOp.rmul (positionCommValue k (Φ := Φ) y p u) (positionUnitEval k X p v) +
      HomOp.lmul (positionUnitEval k Y p u) (positionCommValue k (Φ := Φ) y p v) := by
  simp only [positionWordValue, List.map_cons, List.map_nil, evalTagList_cons, evalTagList_nil,
    HomOp.rmul_one, HomOp.lmul_zero, add_zero, mul_one]

theorem positionWordValue_append (y : ScalarArrowIdx ⊕ StepInterval) (l r : List (Fin 26 × PosUnitKind m₀)) :
    positionWordValue k (Φ := Φ) y (l ++ r) =
      HomOp.rmul (positionWordValue k (Φ := Φ) y l) (evalTagList k X.toCRep (r.map fun v ↦ tagPosUnit v.1 v.2)) +
      HomOp.lmul (evalTagList k Y.toCRep (l.map fun v ↦ tagPosUnit v.1 v.2)) (positionWordValue k (Φ := Φ) y r) := by
  induction l with
  | nil => simp only [List.nil_append, positionWordValue, List.map_nil, evalTagList_nil,
      HomOp.zero_rmul, HomOp.one_lmul, zero_add]
  | cons a l ih =>
    rcases a with ⟨p, u⟩
    simp only [List.cons_append, positionWordValue, List.map_append, List.map_cons, evalTagList_append,
      evalTagList_cons, ih, HomOp.rmul_assoc, HomOp.lmul_assoc, HomOp.lmul_add, HomOp.add_rmul,
      HomOp.lmul_rmul_assoc]
    abel

/-- A position word can be moved past the variable letter by the named
commutations, with the bound on context checked for every occurrence. -/
theorem HasVal.positionWordComm (y : ScalarArrowIdx ⊕ StepInterval) (w : List (Fin 26 × PosUnitKind m₀))
    (hy : ∀ v ∈ w, positionCommActive y v.1) (l r : List (Tag m₀))
    (hc : l.length + w.length + 5 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ positionCommTag y :: (w.map fun v ↦ tagPosUnit v.1 v.2) ++ r) -
      FreeWordAlg.word k (l ++ (w.map fun v ↦ tagPosUnit v.1 v.2) ++ positionCommTag y :: r))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (positionWordValue k (Φ := Φ) y w) (evalTagList k X.toCRep r))) := by
  induction w generalizing l with
  | nil =>
    simp only [List.map_nil, List.append_assoc, List.nil_append, List.singleton_append, sub_self,
      positionWordValue, HomOp.zero_rmul, HomOp.lmul_zero]
    exact HasVal.zero (k := k)
  | cons a w ih =>
    rcases a with ⟨p, u⟩
    let b := tagPosUnit p u
    let tail := w.map fun v ↦ tagPosUnit v.1 v.2
    have hp := hy (p, u) List.mem_cons_self
    have h₁ := HasVal.positionComm k Φ y p u hp l (tail ++ r) (by
      simp only [tail, List.length_append, List.length_map]
      simp only [List.length_cons] at hc
      omega)
    have h₂ := ih (fun v hv ↦ hy v (List.mem_cons_of_mem _ hv)) (l ++ [b]) (by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hc
      omega)
    simp only [tail, List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂
    have h := h₁.trans h₂
    simp only [evalTagList_append, evalTagList_cons,
      evalTagList_nil, mul_one, HomOp.lmul_assoc, HomOp.rmul_assoc, HomOp.lmul_rmul_assoc] at h
    simp only [List.map_cons, List.append_assoc, List.cons_append, positionWordValue, HomOp.add_rmul, HomOp.lmul_add,
      HomOp.lmul_rmul_assoc]
    exact h

end GorensteinSymmetry.Part1
