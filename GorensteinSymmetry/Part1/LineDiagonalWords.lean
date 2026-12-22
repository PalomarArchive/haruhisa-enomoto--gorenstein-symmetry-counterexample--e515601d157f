module

public import GorensteinSymmetry.Part1.LineStructuralWords

/-! # Short reductions of diagonal words -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- A product of named diagonal units in a specified position order. -/
@[expose] def diagonalWord (S : List (Fin 26)) (x : PosVec m₀) : List (Tag m₀) :=
  S.map fun p ↦ tagD p (x p)

@[simp] theorem length_diagonalWord (S : List (Fin 26)) (x : PosVec m₀) :
    (diagonalWord S x).length = S.length := List.length_map _

private theorem diagonalWord_cons (p : Fin 26) (S : List (Fin 26)) (x : PosVec m₀) :
    diagonalWord (p :: S) x = tagD p (x p) :: diagonalWord S x := rfl

private theorem HasVal.diagonalComm (p q : Fin 26) (a b : Fin m₀) (l r : List (Tag m₀))
    (h : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagD p a, tagD q b] ++ r) -
      FreeWordAlg.word k (l ++ [tagD q b, tagD p a] ++ r)) 0 := by
  by_cases hp : p = q
  · subst q
    by_cases hab : a = b
    · subst b
      rw [sub_self]
      exact HasVal.zero
    · have h₁ := HasVal.posUnitProduct k Φ p (.d a) (.d b) none (by simp [posUnitProd?, hab]) l r h
      have hba : b ≠ a := Ne.symm hab
      have h₂ := HasVal.posUnitProduct k Φ p (.d b) (.d a) none (by simp [posUnitProd?, hba]) l r h
      simpa only [Option.elim, sub_zero, tagD, tagPosUnit] using h₁.sub h₂
  · exact HasVal.posUnitComm k Φ p q hp (.d a) (.d b) l r h

/-- A named diagonal commutes through a product of diagonals at short-law cost. -/
theorem HasVal.diagonalWordComm (S : List (Fin 26)) (x : PosVec m₀)
    (p : Fin 26) (a : Fin m₀) (l r : List (Tag m₀)) (hc : l.length + (S.length + 1) + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagD p a] ++ diagonalWord S x ++ r) -
      FreeWordAlg.word k (l ++ diagonalWord S x ++ [tagD p a] ++ r)) 0 := by
  induction S generalizing l with
  | nil =>
    simp only [diagonalWord, List.map_nil, List.append_nil, sub_self]
    exact HasVal.zero
  | cons q S ih =>
    have h₁ := HasVal.diagonalComm k (Φ := Φ) p q a (x q) l (diagonalWord S x ++ r) (by
      simp only [List.length_append, length_diagonalWord]
      simp only [List.length_cons] at hc
      omega)
    have h₂ := ih (l ++ [tagD q (x q)]) (by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hc
      omega)
    simp only [diagonalWord_cons, List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
    simpa only [add_zero] using h₁.trans h₂

/-- Multiplying two products of diagonals with the same position list gives
the first product if the coordinates match, and zero otherwise. -/
theorem HasVal.diagonalWordProduct (S : List (Fin 26)) (x y : PosVec m₀)
    (l r : List (Tag m₀)) (hc : l.length + 2 * S.length + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ diagonalWord S x ++ diagonalWord S y ++ r) -
      (if ∀ p ∈ S, x p = y p then FreeWordAlg.word k (l ++ diagonalWord S x ++ r) else 0)) 0 := by
  induction S generalizing l with
  | nil =>
    simp only [diagonalWord, List.map_nil, List.append_nil, List.not_mem_nil, false_implies, implies_true,
      ite_true, sub_self]
    exact HasVal.zero
  | cons p S ih =>
    let l' := l ++ [tagD p (x p)]
    let r' := diagonalWord S y ++ r
    have hc' : l.length + 2 * S.length + 2 + r.length ≤ 12 := by
      simp only [List.length_cons, Nat.mul_succ] at hc
      omega
    have h₁ := (HasVal.diagonalWordComm k (Φ := Φ) S x p (y p) l' r' (by
      simp only [l', r', List.length_append, List.length_singleton, length_diagonalWord]
      omega)).neg
    rw [neg_sub, neg_zero] at h₁
    by_cases hp : x p = y p
    · have h₂ := HasVal.posUnitProduct k Φ p (.d (x p)) (.d (y p)) (some (.d (x p))) (by
        simp [posUnitProd?, hp]) l (diagonalWord S x ++ r') (by
        simp only [r', List.length_append, length_diagonalWord]
        omega)
      have h₃ := ih l' (by
        simp only [l', List.length_append, List.length_singleton]
        omega)
      simp only [l', r', Option.elim, List.append_assoc, List.cons_append, List.nil_append, tagD, tagPosUnit] at h₁ h₂ h₃
      have hcond : (∀ q ∈ p :: S, x q = y q) ↔ ∀ q ∈ S, x q = y q := by
        simp [hp]
      rw [if_congr hcond rfl rfl]
      simp only [diagonalWord_cons, List.append_assoc, List.cons_append, tagD]
      simpa only [add_zero] using (h₁.trans h₂).trans h₃
    · have h₂ := HasVal.posUnitProduct k Φ p (.d (x p)) (.d (y p)) none (by
        simp [posUnitProd?, hp]) l (diagonalWord S x ++ r') (by
        simp only [r', List.length_append, length_diagonalWord]
        omega)
      have hcond : ¬ ∀ q ∈ p :: S, x q = y q := fun h ↦ hp (h p List.mem_cons_self)
      rw [ite_eq_right hcond]
      simp only [l', r', Option.elim, List.append_assoc, List.cons_append, List.nil_append, tagD, tagPosUnit] at h₁ h₂
      simp only [diagonalWord_cons, List.append_assoc, List.cons_append, tagD]
      simpa only [add_zero] using h₁.trans h₂

end GorensteinSymmetry.Part1
