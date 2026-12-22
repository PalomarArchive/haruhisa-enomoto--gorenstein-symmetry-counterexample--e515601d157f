module

public import GorensteinSymmetry.Part1.PositionCommutatorValues

/-! # Full matrix units represented by short words in the named units -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

set_option maxRecDepth 12000

abbrev positionZero : Fin m₀ := ⟨0, m₀_pos⟩

/-- The column unit at index zero uses the named diagonal unit. -/
def positionColumnKind (i : Fin m₀) : PosUnitKind m₀ :=
  if h : i.val = 0 then .d positionZero else .x ⟨i, h⟩

/-- The row unit at index zero uses the named diagonal unit. -/
@[expose] def positionRowKind (i : Fin m₀) : PosUnitKind m₀ :=
  if h : i.val = 0 then .d positionZero else .f ⟨i, h⟩

theorem positionRow_column_prod (i j : Fin m₀) :
    posUnitProd? m₀_pos (positionRowKind i) (positionColumnKind j) =
      some (if i = j then some (.d positionZero) else none) := by
  by_cases hi : i.val = 0
  · have hei : i = positionZero := Fin.ext hi
    subst i
    by_cases hj : j.val = 0
    · have hej : j = positionZero := Fin.ext hj
      subst j
      simp [positionRowKind, positionColumnKind, posUnitProd?]
    · have hj' : positionZero ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
      simp [positionRowKind, positionColumnKind, posUnitProd?, hj, hj']
  · by_cases hj : j.val = 0
    · have hej : j = positionZero := Fin.ext hj
      subst j
      have hi' : i ≠ positionZero := fun h ↦ hi (congrArg Fin.val h)
      simp [positionRowKind, positionColumnKind, posUnitProd?, hi, hi']
    · by_cases h : i = j <;> simp [positionRowKind, positionColumnKind, posUnitProd?, hi, hj, h]

theorem positionColumn_diagZero_prod (i : Fin m₀) :
    posUnitProd? m₀_pos (positionColumnKind i) (.d positionZero) = some (some (positionColumnKind i)) := by
  by_cases hi : i.val = 0 <;> simp [positionColumnKind, posUnitProd?, hi]

theorem positionDiagZero_row_prod (i : Fin m₀) :
    posUnitProd? m₀_pos (.d positionZero) (positionRowKind i) = some (some (positionRowKind i)) := by
  by_cases hi : i.val = 0 <;> simp [positionRowKind, posUnitProd?, hi]

theorem positionDiag_column_prod (i : Fin m₀) :
    posUnitProd? m₀_pos (.d i) (positionColumnKind i) = some (some (positionColumnKind i)) := by
  by_cases hi : i.val = 0
  · have hei : i = positionZero := Fin.ext hi
    subst i
    simp [positionColumnKind, posUnitProd?]
  · simp [positionColumnKind, posUnitProd?, hi]

theorem positionRow_diag_prod (i : Fin m₀) :
    posUnitProd? m₀_pos (positionRowKind i) (.d i) = some (some (positionRowKind i)) := by
  by_cases hi : i.val = 0
  · have hei : i = positionZero := Fin.ext hi
    subst i
    simp [positionRowKind, posUnitProd?]
  · simp [positionRowKind, posUnitProd?, hi]

/-- The word for the full matrix unit `Eᵢⱼ` is `xᵢ fⱼ`. -/
def fullPositionWord (p : Fin 26) (i j : Fin m₀) : List (Fin 26 × PosUnitKind m₀) :=
  [(p, positionColumnKind i), (p, positionRowKind j)]

/-- Evaluation of a full position unit on the common block. -/
@[expose] def fullPositionEval (Z : ARep k) (p : Fin 26) (i j : Fin m₀) : EndOp k Z.X :=
  Z.toCRep.evalCommonOp (CommonOp.ofUniformPosMat (posUnit p i j))

private theorem positionColumnKind_mat (p : Fin 26) (i : Fin m₀) :
    posUnitKindMat k p (positionColumnKind i) = posX m₀_pos p i := by
  by_cases hi : i.val = 0
  · have he : i = positionZero := Fin.ext hi
    subst i
    rw [positionColumnKind, dite_eq_left (show positionZero.val = 0 from rfl)]
    rfl
  · simp only [positionColumnKind, dite_eq_right hi, posUnitKindMat]

private theorem positionRowKind_mat (p : Fin 26) (i : Fin m₀) :
    posUnitKindMat k p (positionRowKind i) = posF m₀_pos p i := by
  by_cases hi : i.val = 0
  · have he : i = positionZero := Fin.ext hi
    subst i
    rw [positionRowKind, dite_eq_left (show positionZero.val = 0 from rfl)]
    rfl
  · simp only [positionRowKind, dite_eq_right hi, posUnitKindMat]

theorem positionColumnKind_eval (Z : ARep k) (p : Fin 26) (i : Fin m₀) :
    positionUnitEval k Z p (positionColumnKind i) = fullPositionEval k Z p i positionZero := by
  dsimp only [positionUnitEval, fullPositionEval]
  rw [substTagOp_tagPosUnit, positionColumnKind_mat]
  rfl

theorem positionRowKind_eval (Z : ARep k) (p : Fin 26) (i : Fin m₀) :
    positionUnitEval k Z p (positionRowKind i) = fullPositionEval k Z p positionZero i := by
  dsimp only [positionUnitEval, fullPositionEval]
  rw [substTagOp_tagPosUnit, positionRowKind_mat]
  rfl

theorem positionDiagKind_eval (Z : ARep k) (p : Fin 26) (i : Fin m₀) :
    positionUnitEval k Z p (.d i) = fullPositionEval k Z p i i := by
  dsimp only [positionUnitEval, fullPositionEval]
  rw [substTagOp_tagPosUnit]
  rfl

theorem positionUnitEval_mul_named (Z : ARep k) (p : Fin 26) (u v w : PosUnitKind m₀)
    (h : posUnitProd? m₀_pos u v = some (some w)) :
    positionUnitEval k Z p u * positionUnitEval k Z p v = positionUnitEval k Z p w := by
  dsimp only [positionUnitEval]
  simp only [substTagOp_tagPosUnit, ← map_mul, CommonOp.ofUniformPosMat, ← CommonOp.ofPosMat_mul]
  have hv := posUnitKindMat_mul_same k p u v
  rw [h] at hv
  simp only [hv]

theorem fullPositionEval_eq_word (Z : ARep k) (p : Fin 26) (i j : Fin m₀) :
    evalTagList k Z.toCRep ((fullPositionWord p i j).map fun v ↦ tagPosUnit v.1 v.2) = fullPositionEval k Z p i j := by
  simp only [fullPositionWord, List.map_cons, List.map_nil, evalTagList_cons, evalTagList_nil, mul_one,
    substTagOp_tagPosUnit, positionColumnKind_mat, positionRowKind_mat]
  rw [fullPositionEval, ← map_mul]
  unfold CommonOp.ofUniformPosMat
  rw [← CommonOp.ofPosMat_mul]
  simp_rw [posX_mul_posF]

theorem fullPositionEval_mul (Z : ARep k) (p : Fin 26) (i j a b : Fin m₀) :
    fullPositionEval k Z p i j * fullPositionEval k Z p a b =
      if j = a then fullPositionEval k Z p i b else 0 := by
  unfold fullPositionEval CommonOp.ofUniformPosMat
  rw [← map_mul, ← CommonOp.ofPosMat_mul]
  simp_rw [posUnit_mul_same]
  split_ifs <;> simp

theorem fullPositionEval_comm (Z : ARep k) (p q : Fin 26) (h : p ≠ q) (i j a b : Fin m₀) :
    fullPositionEval k Z p i j * fullPositionEval k Z q a b =
      fullPositionEval k Z q a b * fullPositionEval k Z p i j := by
  unfold fullPositionEval CommonOp.ofUniformPosMat
  rw [← map_mul, ← map_mul, ← CommonOp.ofPosMat_mul, ← CommonOp.ofPosMat_mul]
  exact congrArg (fun M : PosMat k m₀ ↦ Z.toCRep.evalCommonOp (CommonOp.ofPosMat (fun _ ↦ M)))
    (posUnit_comm_of_ne h i j a b)

theorem fullPositionEval_diag_sum (Z : ARep k) (p : Fin 26) : ∑ i, fullPositionEval k Z p i i = 1 := by
  unfold fullPositionEval CommonOp.ofUniformPosMat
  rw [← map_sum, ← CommonOp.ofPosMat_sum]
  have h : (fun _ : Vertex ↦ ∑ i : Fin m₀, posUnit (k := k) p i i) = fun _ ↦ 1 :=
    funext fun _ ↦ sum_posD p
  rw [h, CommonOp.ofPosMat_one, map_one]

section Values

variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

/-- The commutator value of the word representing a full position unit. -/
abbrev fullPositionValue (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (i j : Fin m₀) :
    HomOp k X.X Y.X := positionWordValue k (Φ := Φ) y (fullPositionWord p i j)

private theorem fullPositionWord_active (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (i j : Fin m₀)
    (hp : positionCommActive y p) : ∀ v ∈ fullPositionWord p i j, positionCommActive y v.1 := by
  intro v hv
  simp only [fullPositionWord, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact hp

/-- The product rule on the virtual full matrix units follows by reducing
the middle row-column product and then absorbing the diagonal at zero. -/
theorem fullPositionValue_mul (hΦ : IsPreLineClean k X Y Φ)
    (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (hp : positionCommActive y p) (i j a b : Fin m₀) :
    HomOp.lmul (fullPositionEval k Y p i j) (fullPositionValue k (Φ := Φ) y p a b) +
      HomOp.rmul (fullPositionValue k (Φ := Φ) y p i j) (fullPositionEval k X p a b) =
      if j = a then fullPositionValue k (Φ := Φ) y p i b else 0 := by
  let y₀ := positionCommTag y
  let x₁ := tagPosUnit p (positionColumnKind i)
  let f₁ := tagPosUnit p (positionRowKind j)
  let x₂ := tagPosUnit p (positionColumnKind a)
  let f₂ := tagPosUnit p (positionRowKind b)
  let W := FreeWordAlg.word k
  let D := fullPositionValue k (Φ := Φ) y p
  have h := HasVal.positionWordComm k (Φ := Φ) y (fullPositionWord p i j ++ fullPositionWord p a b)
    (fun v hv ↦ (List.mem_append.mp hv).elim (fullPositionWord_active y p i j hp v) (fullPositionWord_active y p a b hp v))
    [] [] (by simp [fullPositionWord])
  simp only [evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one, positionWordValue_append, fullPositionEval_eq_word] at h
  change HasVal k Φ (W [y₀, x₁, f₁, x₂, f₂] - W [x₁, f₁, x₂, f₂, y₀])
    (HomOp.rmul (D i j) (fullPositionEval k X p a b) + HomOp.lmul (fullPositionEval k Y p i j) (D a b)) at h
  rw [add_comm]
  apply h.eq_of_same_poly hΦ
  by_cases hja : j = a
  · rw [ite_eq_left hja]
    let z := tagPosUnit p (.d positionZero)
    have hprod : posUnitProd? m₀_pos (positionRowKind j) (positionColumnKind a) = some (some (.d positionZero)) := by
      rw [positionRow_column_prod, ite_eq_left hja]
    have h₁ : HasVal k Φ (W [y₀, x₁, f₁, x₂, f₂] - W [y₀, x₁, z, f₂]) 0 :=
      HasVal.posUnitProduct k Φ p (positionRowKind j) (positionColumnKind a) (some (.d positionZero)) hprod [y₀, x₁] [f₂] (by simp)
    have h₂ : HasVal k Φ (W [x₁, f₁, x₂, f₂, y₀] - W [x₁, z, f₂, y₀]) 0 :=
      HasVal.posUnitProduct k Φ p (positionRowKind j) (positionColumnKind a) (some (.d positionZero)) hprod [x₁] [f₂, y₀] (by simp)
    have h₃ : HasVal k Φ (W [y₀, x₁, z, f₂] - W [y₀, x₁, f₂]) 0 :=
      HasVal.posUnitProduct k Φ p (positionColumnKind i) (.d positionZero) (some (positionColumnKind i))
        (positionColumn_diagZero_prod i) [y₀] [f₂] (by simp)
    have h₄ : HasVal k Φ (W [x₁, z, f₂, y₀] - W [x₁, f₂, y₀]) 0 :=
      HasVal.posUnitProduct k Φ p (positionColumnKind i) (.d positionZero) (some (positionColumnKind i))
        (positionColumn_diagZero_prod i) [] [f₂, y₀] (by simp)
    have h₅ : HasVal k Φ (W [y₀, x₁, f₂] - W [x₁, f₂, y₀]) (D i b) := by
      have h := HasVal.positionWordComm k (Φ := Φ) y (fullPositionWord p i b)
        (fullPositionWord_active y p i b hp) [] [] (by simp [fullPositionWord])
      simp only [evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] at h
      exact h
    have hr := (h₂.trans h₄).neg
    simp only [neg_sub, add_zero, neg_zero] at hr
    simpa only [add_zero, zero_add] using ((h₁.trans h₃).trans h₅).trans hr
  · rw [ite_eq_right hja]
    have hprod : posUnitProd? m₀_pos (positionRowKind j) (positionColumnKind a) = some none := by
      rw [positionRow_column_prod, ite_eq_right hja]
    have h₁ : HasVal k Φ (W [y₀, x₁, f₁, x₂, f₂] - 0) 0 :=
      HasVal.posUnitProduct k Φ p (positionRowKind j) (positionColumnKind a) none hprod [y₀, x₁] [f₂] (by simp)
    have h₂ : HasVal k Φ (W [x₁, f₁, x₂, f₂, y₀] - 0) 0 :=
      HasVal.posUnitProduct k Φ p (positionRowKind j) (positionColumnKind a) none hprod [x₁] [f₂, y₀] (by simp)
    have hr := h₂.neg
    simp only [neg_sub, neg_zero] at hr
    simpa only [add_zero] using h₁.trans hr

private theorem fullPositionWord_swap (p q : Fin 26) (hpq : p ≠ q) (i j a b : Fin m₀)
    (l r : List (Tag m₀)) (hc : l.length + 4 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagPosUnit p (positionColumnKind i), tagPosUnit p (positionRowKind j),
      tagPosUnit q (positionColumnKind a), tagPosUnit q (positionRowKind b)] ++ r) -
      FreeWordAlg.word k (l ++ [tagPosUnit q (positionColumnKind a), tagPosUnit q (positionRowKind b),
        tagPosUnit p (positionColumnKind i), tagPosUnit p (positionRowKind j)] ++ r)) 0 := by
  let x := positionColumnKind i
  let f := positionRowKind j
  let x' := positionColumnKind a
  let f' := positionRowKind b
  let X₁ := tagPosUnit p x
  let F₁ := tagPosUnit p f
  let X₂ := tagPosUnit q x'
  let F₂ := tagPosUnit q f'
  let W := FreeWordAlg.word k
  have h₁ : HasVal k Φ (W (l ++ [X₁, F₁, X₂, F₂] ++ r) - W (l ++ [X₁, X₂, F₁, F₂] ++ r)) 0 := by
    have h := HasVal.posUnitComm k Φ p q hpq f x' (l ++ [X₁]) (F₂ :: r) (by simp; omega)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  have h₂ : HasVal k Φ (W (l ++ [X₁, X₂, F₁, F₂] ++ r) - W (l ++ [X₂, X₁, F₁, F₂] ++ r)) 0 := by
    have h := HasVal.posUnitComm k Φ p q hpq x x' l (F₁ :: F₂ :: r) (by simp; omega)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  have h₃ : HasVal k Φ (W (l ++ [X₂, X₁, F₁, F₂] ++ r) - W (l ++ [X₂, X₁, F₂, F₁] ++ r)) 0 := by
    have h := HasVal.posUnitComm k Φ p q hpq f f' (l ++ [X₂, X₁]) r (by simp; omega)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  have h₄ : HasVal k Φ (W (l ++ [X₂, X₁, F₂, F₁] ++ r) - W (l ++ [X₂, F₂, X₁, F₁] ++ r)) 0 := by
    have h := HasVal.posUnitComm k Φ p q hpq x f' (l ++ [X₂]) (F₁ :: r) (by simp; omega)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  simpa only [add_zero] using ((h₁.trans h₂).trans h₃).trans h₄

set_option maxHeartbeats 1200000 in
/-- Cross-position compatibility also holds on the full units. The two
words of length two commute by four applications of the short commutations. -/
theorem fullPositionValue_comm (hΦ : IsPreLineClean k X Y Φ)
    (y : ScalarArrowIdx ⊕ StepInterval) (p q : Fin 26) (hpq : p ≠ q)
    (hp : positionCommActive y p) (hq : positionCommActive y q) (i j a b : Fin m₀) :
    HomOp.unitCommutator (fullPositionEval k X p i j) (fullPositionEval k Y p i j)
      (fullPositionValue k (Φ := Φ) y q a b) =
    HomOp.unitCommutator (fullPositionEval k X q a b) (fullPositionEval k Y q a b)
      (fullPositionValue k (Φ := Φ) y p i j) := by
  let t := positionCommTag y
  let P := fullPositionWord p i j
  let Q := fullPositionWord q a b
  let A := P.map fun v ↦ tagPosUnit v.1 v.2
  let B := Q.map fun v ↦ tagPosUnit v.1 v.2
  let W := FreeWordAlg.word k
  let dp := fullPositionValue k (Φ := Φ) y p i j
  let dq := fullPositionValue k (Φ := Φ) y q a b
  let rp := HomOp.rmul dp (fullPositionEval k X q a b)
  let rq := HomOp.rmul dq (fullPositionEval k X p i j)
  let lp := HomOp.lmul (fullPositionEval k Y q a b) dp
  let lq := HomOp.lmul (fullPositionEval k Y p i j) dq
  have hp' := fullPositionWord_active y p i j hp
  have hq' := fullPositionWord_active y q a b hq
  have h₁ : HasVal k Φ (W ([t] ++ A ++ B) - W (A ++ [t] ++ B)) rp := by
    have h := HasVal.positionWordComm k (Φ := Φ) y P hp' [] B (by simp [P, B, Q, fullPositionWord])
    simp only [evalTagList_nil, HomOp.one_lmul] at h
    rw [show evalTagList k X.toCRep B = fullPositionEval k X q a b from fullPositionEval_eq_word k X q a b] at h
    simpa only [W, t, A, B, P, Q, rp, dp, fullPositionValue, fullPositionWord, List.map_cons, List.map_nil, List.append_assoc,
      List.nil_append, List.cons_append] using h
  have h₂ : HasVal k Φ (W (A ++ [t] ++ B) - W (A ++ B ++ [t])) lq := by
    have h := HasVal.positionWordComm k (Φ := Φ) y Q hq' A [] (by simp [A, P, Q, fullPositionWord])
    simp only [evalTagList_nil, HomOp.rmul_one] at h
    rw [show evalTagList k Y.toCRep A = fullPositionEval k Y p i j from fullPositionEval_eq_word k Y p i j] at h
    simpa only [W, t, A, B, P, Q, lq, dq, fullPositionValue, fullPositionWord, List.map_cons, List.map_nil, List.append_assoc,
      List.nil_append, List.cons_append, List.append_nil] using h
  have h₃ : HasVal k Φ (W ([t] ++ B ++ A) - W (B ++ [t] ++ A)) rq := by
    have h := HasVal.positionWordComm k (Φ := Φ) y Q hq' [] A (by simp [A, P, Q, fullPositionWord])
    simp only [evalTagList_nil, HomOp.one_lmul] at h
    rw [show evalTagList k X.toCRep A = fullPositionEval k X p i j from fullPositionEval_eq_word k X p i j] at h
    simpa only [W, t, A, B, P, Q, rq, dq, fullPositionValue, fullPositionWord, List.map_cons, List.map_nil, List.append_assoc,
      List.nil_append, List.cons_append] using h
  have h₄ : HasVal k Φ (W (B ++ [t] ++ A) - W (B ++ A ++ [t])) lp := by
    have h := HasVal.positionWordComm k (Φ := Φ) y P hp' B [] (by simp [P, B, Q, fullPositionWord])
    simp only [evalTagList_nil, HomOp.rmul_one] at h
    rw [show evalTagList k Y.toCRep B = fullPositionEval k Y q a b from fullPositionEval_eq_word k Y q a b] at h
    simpa only [W, t, A, B, P, Q, lp, dp, fullPositionValue, fullPositionWord, List.map_cons, List.map_nil, List.append_assoc,
      List.nil_append, List.cons_append, List.append_nil] using h
  have h₅ : HasVal k Φ (W ([t] ++ A ++ B) - W ([t] ++ B ++ A)) 0 :=
    fullPositionWord_swap k p q hpq i j a b [t] [] (by simp)
  have h₆ : HasVal k Φ (W (B ++ A ++ [t]) - W (A ++ B ++ [t])) 0 :=
    fullPositionWord_swap k q p hpq.symm a b i j [] [t] (by simp)
  have h := (h₁.trans h₂).eq_of_same_poly hΦ ((h₅.trans (h₃.trans h₄)).trans h₆)
  simp only [zero_add, add_zero] at h
  change lq - rq = lp - rp
  calc
    lq - rq = (rp + lq) - (rp + rq) := by abel
    _ = (rq + lp) - (rp + rq) := congrArg (· - (rp + rq)) h
    _ = lp - rp := by abel

private theorem fullPositionValue_column (hΦ : IsPreLineClean k X Y Φ)
    (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (hp : positionCommActive y p) (i : Fin m₀) :
    fullPositionValue k (Φ := Φ) y p i positionZero = positionCommValue k (Φ := Φ) y p (positionColumnKind i) := by
  unfold fullPositionValue fullPositionWord
  rw [show positionRowKind positionZero = .d positionZero by rfl, positionWordValue_pair]
  exact positionCommValue_product k hΦ y p hp (positionColumnKind i) (.d positionZero)
    (some (positionColumnKind i)) (positionColumn_diagZero_prod i)

private theorem fullPositionValue_row (hΦ : IsPreLineClean k X Y Φ)
    (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (hp : positionCommActive y p) (i : Fin m₀) :
    fullPositionValue k (Φ := Φ) y p positionZero i = positionCommValue k (Φ := Φ) y p (positionRowKind i) := by
  unfold fullPositionValue fullPositionWord
  rw [show positionColumnKind positionZero = .d positionZero by rfl, positionWordValue_pair]
  exact positionCommValue_product k hΦ y p hp (.d positionZero) (positionRowKind i)
    (some (positionRowKind i)) (positionDiagZero_row_prod i)

/-- For one variable letter, a single operator gives its commutator values
at every active position and for every named unit. -/
theorem positionCommValue_exists_inner (hΦ : IsPreLineClean k X Y Φ) (y : ScalarArrowIdx ⊕ StepInterval) :
    ∃ N : HomOp k X.X Y.X, ∀ p, positionCommActive y p → ∀ u,
      positionCommValue k (Φ := Φ) y p u =
        HomOp.unitCommutator (positionUnitEval k X p u) (positionUnitEval k Y p u) N := by
  classical
  let P := {p : Fin 26 // positionCommActive y p}
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨N, hN⟩ := HomOp.exists_inner_of_commuting_matrixUnitDerivations positionZero
    (fun p : P ↦ fullPositionEval k X p.1) (fun p : P ↦ fullPositionEval k Y p.1)
    (fun p : P ↦ fullPositionValue k (Φ := Φ) y p.1)
    (fun p ↦ fullPositionEval_mul k X p.1) (fun p ↦ fullPositionEval_mul k Y p.1)
    (fun p ↦ fullPositionEval_diag_sum k Y p.1)
    (fun p ↦ fullPositionValue_mul k hΦ y p.1 p.2)
    (fun p q h ↦ fullPositionEval_comm k X p.1 q.1 (fun h' ↦ h (Subtype.ext h')))
    (fun p q h ↦ fullPositionEval_comm k Y p.1 q.1 (fun h' ↦ h (Subtype.ext h')))
    (fun p q h ↦ fullPositionValue_comm k hΦ y p.1 q.1 (fun h' ↦ h (Subtype.ext h')) p.2 q.2)
  refine ⟨N, fun p hp u ↦ ?_⟩
  let d := positionCommValue k (Φ := Φ) y p
  let E := positionUnitEval k X p
  let F := positionUnitEval k Y p
  let r (u : PosUnitKind m₀) := d u - HomOp.unitCommutator (E u) (F u) N
  have hprod : ∀ a b c, posUnitProd? m₀_pos a b = some (some c) →
      HomOp.rmul (r a) (E b) + HomOp.lmul (F a) (r b) = r c := by
    intro a b c hab
    have h₁ : HomOp.rmul (d a) (E b) + HomOp.lmul (F a) (d b) = d c :=
      positionCommValue_product k hΦ y p hp a b (some c) hab
    unfold r
    rw [HomOp.sub_rmul, HomOp.lmul_sub, sub_add_sub_comm, h₁]
    have h₂ := HomOp.unitCommutator_mul (E a) (E b) (F a) (F b) N
    change HomOp.unitCommutator (positionUnitEval k X p a * positionUnitEval k X p b)
      (positionUnitEval k Y p a * positionUnitEval k Y p b) N = _ at h₂
    rw [positionUnitEval_mul_named k X p a b c hab, positionUnitEval_mul_named k Y p a b c hab, add_comm] at h₂
    rw [← h₂]
  have hx (i : Fin m₀) : r (positionColumnKind i) = 0 := by
    have h := hN ⟨p, hp⟩ i positionZero
    change fullPositionValue k (Φ := Φ) y p i positionZero = _ at h
    rw [fullPositionValue_column k hΦ y p hp, ← positionColumnKind_eval k X p i,
      ← positionColumnKind_eval k Y p i] at h
    exact sub_eq_zero.mpr h
  have hf (i : Fin m₀) : r (positionRowKind i) = 0 := by
    have h := hN ⟨p, hp⟩ positionZero i
    change fullPositionValue k (Φ := Φ) y p positionZero i = _ at h
    rw [fullPositionValue_row k hΦ y p hp, ← positionRowKind_eval k X p i,
      ← positionRowKind_eval k Y p i] at h
    exact sub_eq_zero.mpr h
  have hdiag (i : Fin m₀) : r (.d i) = 0 := by
    have h₁ := hprod (.d i) (positionColumnKind i) (positionColumnKind i) (positionDiag_column_prod i)
    have h₂ := hprod (positionRowKind i) (.d i) (positionRowKind i) (positionRow_diag_prod i)
    rw [hx, HomOp.lmul_zero, add_zero] at h₁
    rw [hf, HomOp.zero_rmul, zero_add] at h₂
    have he (Z : ARep k) : positionUnitEval k Z p (positionColumnKind i) * positionUnitEval k Z p (positionRowKind i) =
        positionUnitEval k Z p (.d i) := by
      rw [positionColumnKind_eval, positionRowKind_eval, fullPositionEval_mul, ite_eq_left rfl, positionDiagKind_eval]
    have hr : HomOp.rmul (r (.d i)) (E (.d i)) = 0 := by
      change HomOp.rmul (r (.d i)) (positionUnitEval k X p (.d i)) = 0
      rw [← he X, HomOp.rmul_assoc]
      change HomOp.rmul (HomOp.rmul (r (.d i)) (E (positionColumnKind i))) (E (positionRowKind i)) = 0
      rw [h₁, HomOp.zero_rmul]
    have hl : HomOp.lmul (F (.d i)) (r (.d i)) = 0 := by
      change HomOp.lmul (positionUnitEval k Y p (.d i)) (r (.d i)) = 0
      rw [← he Y, HomOp.lmul_assoc]
      change HomOp.lmul (F (positionColumnKind i)) (HomOp.lmul (F (positionRowKind i)) (r (.d i))) = 0
      rw [h₂, HomOp.lmul_zero]
    have h₃ := hprod (.d i) (.d i) (.d i) (by simp [posUnitProd?])
    rw [hr, hl, add_zero] at h₃
    exact h₃.symm
  apply sub_eq_zero.mp
  change r u = 0
  cases u with
  | d i => exact hdiag i
  | x i =>
    have h := hx i.1
    rwa [show positionColumnKind i.1 = .x i by unfold positionColumnKind; rw [dite_eq_right i.2]] at h
  | f i =>
    have h := hf i.1
    rwa [show positionRowKind i.1 = .f i by unfold positionRowKind; rw [dite_eq_right i.2]] at h

/-- A uniform variation changes a named position commutation by the
commutator of the negative change in its variable letter. -/
theorem positionCommWord_variation (Δ : Tag m₀ → HomOp k X.X Y.X)
    (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u : PosUnitKind m₀) (hp : positionCommActive y p) :
    evalFreeWordVariation k Δ (wordLawUnpad k (longLawWord (positionCommSlot y p u))) =
      -HomOp.unitCommutator (positionUnitEval k X p u) (positionUnitEval k Y p u) (Δ (positionCommTag y)) := by
  rw [positionCommWord k y p u hp, map_sub, evalFreeWordVariation_word, evalFreeWordVariation_word]
  simp only [evalTagListVariation, evalTagList_cons, evalTagList_nil, isConstTag_positionCommTag,
    isConstTag_tagPosUnit, Bool.false_eq_true, ite_false, ite_true, mul_one, HomOp.lmul_zero,
    HomOp.zero_rmul, HomOp.rmul_one, zero_add, add_zero, HomOp.unitCommutator, neg_sub]

/-- The first long structural normalization removes all position
commutator values by a uniform variation of the scalar and step letters. -/
theorem exists_uniformLineVariation_zero_positionComm (hΦ : IsPreLineClean k X Y Φ) :
    ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ ∀ y p u, longOp k Ψ (positionCommSlot y p u) = 0 := by
  classical
  choose N hN using fun y ↦ positionCommValue_exists_inner k hΦ y
  let Δ (t : Tag m₀) := if h : ∃ y, positionCommTag y = t then -N (Classical.choose h) else 0
  have hΔ (y : ScalarArrowIdx ⊕ StepInterval) : Δ (positionCommTag y) = -N y := by
    let h : ∃ z, positionCommTag z = positionCommTag y := ⟨y, rfl⟩
    dsimp only [Δ]
    rw [dite_eq_left h]
    exact congrArg (fun z ↦ -N z) (positionCommTag_injective (Classical.choose_spec h))
  refine ⟨Δ, hΦ.sub_uniformLine k Δ, fun y p u ↦ ?_⟩
  let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
  change longOp k Ψ (positionCommSlot y p u) = 0
  by_cases hp : positionCommActive y p
  · rw [longOp_sub_uniformLine k hΦ Δ, positionCommWord_variation k Δ y p u hp, hΔ]
    simp only [HomOp.unitCommutator, HomOp.lmul_neg, HomOp.neg_rmul, neg_sub]
    have h := hN y p hp u
    change longOp k Φ (positionCommSlot y p u) = _ at h
    rw [h]
    unfold HomOp.unitCommutator
    abel
  · have hw : longLawWord (positionCommSlot y p u) = zeroWordLaw 6 m₀ := by
      cases y with
      | inl _ => exact (hp trivial).elim
      | inr J =>
        have hj : ¬p ∉ J.activePos := hp
        simp only [longLawWord, longStructLawWord, ite_eq_right hj]
    have h := HasVal.ofLong (k := k) (Φ := Ψ) [] [] (positionCommSlot y p u) (by simp)
    simp only [hw, wordLawUnpad_zero, FreeWordAlg.wrap_zero, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] at h
    exact h.eq_zero (hΦ.sub_uniformLine k Δ)

end Values

end GorensteinSymmetry.Part1
