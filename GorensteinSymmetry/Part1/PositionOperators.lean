module

public import GorensteinSymmetry.Part1.LinePaths

/-! # Elementary position operators and the minor inverse -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

section PosOperators

variable {k : Type u} [Field k] {m : ℕ}

/-- Elementary matrix unit `E_{i, j}` acting on tensor position `pos : Fin 26` and as identity
on all other positions. -/
def posUnit (pos : Fin 26) (i j : Fin m) : PosMat k m :=
  fun y x ↦ if y = Function.update x pos i ∧ x pos = j then 1 else 0

/-- Reversing a change of one coordinate exchanges the two matrix indices. -/
lemma posUnit_swap (p : Fin 26) (a b : Fin m) (x y : PosVec m) :
    posUnit (k := k) p a b x y = posUnit p b a y x := by
  have he : (x = Function.update y p a ∧ y p = b) ↔ (y = Function.update x p b ∧ x p = a) := by
    constructor <;> rintro ⟨rfl, h⟩ <;> simp [Function.update_idem, ← h, Function.update_eq_self]
  simp only [posUnit, he]

lemma posUnit_sum {E : Type*} [AddCommMonoid E] [Module k E] (p : Fin 26)
    (a b : Fin m) (x : PosVec m) (f : PosVec m → E) :
    ∑ y, posUnit (k := k) p a b y x • f y = if x p = b then f (Function.update x p a) else 0 := by
  rw [Finset.sum_eq_single_of_mem (Function.update x p a) (Finset.mem_univ _)]
  · by_cases h : x p = b <;> simp [posUnit, h]
  · intro y _ hy; simp [posUnit, hy]

lemma sum_posUnit {E : Type*} [AddCommMonoid E] [Module k E] (p : Fin 26)
    (a b : Fin m) (x : PosVec m) (f : PosVec m → E) :
    ∑ y, posUnit (k := k) p a b x y • f y = if x p = a then f (Function.update x p b) else 0 := by
  simp_rw [posUnit_swap p a b x]
  exact posUnit_sum _ _ _ _ _

lemma mul_posUnit_apply (M : PosMat k m) (p : Fin 26) (a b : Fin m) (x y : PosVec m) :
    (M * posUnit (k := k) p a b) y x = if x p = b then M y (Function.update x p a) else 0 := by
  simpa only [Matrix.mul_apply, smul_eq_mul, mul_comm] using
    posUnit_sum (k := k) p a b x (fun z ↦ M y z)

lemma posUnit_mul_same (pos : Fin 26) (i j r s : Fin m) :
    posUnit (k := k) pos i j * posUnit pos r s =
      if j = r then posUnit pos i s else 0 := by
  ext y x
  rw [mul_posUnit_apply]
  by_cases h : j = r <;> by_cases h' : x pos = s <;>
    simp [posUnit, h, h', Function.update_idem, eq_comm (a := r) (b := j)]

lemma posUnit_comm_of_ne {p₁ p₂ : Fin 26} (hne : p₁ ≠ p₂) (i j r s : Fin m) :
    posUnit (k := k) p₁ i j * posUnit p₂ r s = posUnit p₂ r s * posUnit p₁ i j := by
  ext y x
  rw [mul_posUnit_apply, mul_posUnit_apply]
  by_cases h : x p₁ = j <;> by_cases h' : x p₂ = s <;>
    simp [posUnit, h, h', Function.update_of_ne hne, Function.update_of_ne hne.symm,
      Function.update_comm hne]

/-- Diagonal unit `d_i = E_{i, i}` on position `pos`. -/
def posD (pos : Fin 26) (i : Fin m) : PosMat k m := posUnit pos i i

/-- Column unit `x_i = E_{i, 0}` on position `pos`. -/
def posX (hm : 0 < m) (pos : Fin 26) (i : Fin m) : PosMat k m := posUnit pos i ⟨0, hm⟩

/-- Row unit `f_i = E_{0, i}` on position `pos`. -/
def posF (hm : 0 < m) (pos : Fin 26) (i : Fin m) : PosMat k m := posUnit pos ⟨0, hm⟩ i

lemma posX_zero (hm : 0 < m) (pos : Fin 26) :
    posX (k := k) hm pos ⟨0, hm⟩ = posD pos ⟨0, hm⟩ := rfl

lemma posF_zero (hm : 0 < m) (pos : Fin 26) :
    posF (k := k) hm pos ⟨0, hm⟩ = posD pos ⟨0, hm⟩ := rfl

lemma posX_mul_posF (hm : 0 < m) (pos : Fin 26) (i j : Fin m) :
    posX (k := k) hm pos i * posF hm pos j = posUnit pos i j := by
  simp [posX, posF, posUnit_mul_same]

lemma sum_posD (pos : Fin 26) :
    (∑ i : Fin m, posD (k := k) pos i) = 1 := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x pos)]
  · simp [posD, posUnit, Function.update_eq_self]
  · intro i _ hi
    simp [posD, posUnit, Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Diagonal projection onto vectors whose coordinates in `S` are all `0`. -/
def projZeroSet (hm : 0 < m) (S : Finset (Fin 26)) : PosMat k m :=
  Matrix.diagonal (fun x ↦ if ∀ p ∈ S, x p = ⟨0, hm⟩ then (1 : k) else 0)

lemma projZeroSet_singleton (hm : 0 < m) (p : Fin 26) :
    projZeroSet (k := k) hm {p} = posD p ⟨0, hm⟩ := by
  ext y x
  by_cases h : y = x
  · subst h; simp [projZeroSet, Matrix.diagonal, posD, posUnit]
  · simp only [projZeroSet, Matrix.diagonal_apply_ne _ h, posD, posUnit]
    symm
    rw [ite_eq_right_iff]
    rintro ⟨hy, hx⟩
    exact absurd (by rw [hy, ← hx, Function.update_eq_self]) h

lemma projZeroSet_mul (hm : 0 < m) (S T : Finset (Fin 26)) :
    projZeroSet (k := k) hm S * projZeroSet hm T = projZeroSet hm (S ∪ T) := by
  rw [projZeroSet, projZeroSet, projZeroSet, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext y
  by_cases hS : ∀ p ∈ S, y p = ⟨0, hm⟩ <;>
  by_cases hT : ∀ p ∈ T, y p = ⟨0, hm⟩
  · simp only [Finset.mem_union, or_imp, forall_and]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h), ite_eq_left_iff.mpr (fun h ↦ absurd hT h),
      mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hS, hT⟩ h)]
  · simp [hT, Finset.mem_union, or_imp, forall_and]
  · simp [hS, Finset.mem_union, or_imp, forall_and]
  · simp [hS, hT, Finset.mem_union, or_imp, forall_and]

lemma projZeroSet_idem (hm : 0 < m) (S : Finset (Fin 26)) :
    projZeroSet (k := k) hm S * projZeroSet hm S = projZeroSet hm S := by
  rw [projZeroSet_mul, Finset.union_self]

lemma projZeroSet_comm (hm : 0 < m) (S T : Finset (Fin 26)) :
    projZeroSet (k := k) hm S * projZeroSet hm T = projZeroSet hm T * projZeroSet hm S := by
  rw [projZeroSet_mul, projZeroSet_mul, Finset.union_comm]

lemma projZeroSet_absorb_left (hm : 0 < m) {S T : Finset (Fin 26)} (hST : S ⊆ T) :
    projZeroSet (k := k) hm T * projZeroSet hm S = projZeroSet hm T := by
  rw [projZeroSet_mul, Finset.union_eq_left.mpr hST]

lemma projZeroSet_absorb_right (hm : 0 < m) {S T : Finset (Fin 26)} (hST : S ⊆ T) :
    projZeroSet (k := k) hm S * projZeroSet hm T = projZeroSet hm T := by
  rw [projZeroSet_mul, Finset.union_eq_right.mpr hST]

lemma projZeroSet_comm_posUnit (hm : 0 < m) {S : Finset (Fin 26)} {p : Fin 26} (hp : p ∉ S)
    (i j : Fin m) :
    projZeroSet (k := k) hm S * posUnit p i j = posUnit p i j * projZeroSet hm S := by
  ext y x
  simp only [projZeroSet, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : y = Function.update x p i ∧ x p = j
  · rcases h with ⟨hy, hx⟩
    have hiff : (∀ q ∈ S, y q = ⟨0, hm⟩) ↔ (∀ q ∈ S, x q = ⟨0, hm⟩) := by
      constructor <;> intro hq q hqS
      · have hne : q ≠ p := fun hqp ↦ hp (hqp ▸ hqS)
        have := hq q hqS
        rwa [hy, Function.update_of_ne hne] at this
      · have hne : q ≠ p := fun hqp ↦ hp (hqp ▸ hqS)
        rw [hy, Function.update_of_ne hne]
        exact hq q hqS
    have hpos : posUnit (k := k) p i j y x = 1 := by simp [posUnit, hy, hx]
    rw [hpos, mul_one, one_mul]
    by_cases hS : ∀ q ∈ S, x q = ⟨0, hm⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hS) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hS),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]
  · have h0 : posUnit (k := k) p i j y x = 0 := by simp [posUnit, h]
    rw [h0, mul_zero, zero_mul]

/-- First-tag projection `P_a` on active slot `W_a`. -/
def projSlot (hm : 0 < m) (a : Fin 12) : PosMat k m :=
  projZeroSet hm {slotPos1 a, slotPos2 a}

/-- First-vector projection `Π` on auxiliary slot `W'`. -/
def projAux (hm : 0 < m) : PosMat k m :=
  projZeroSet hm {auxPos1, auxPos2}

/-- First-vector projection `P★` on all of `H`. -/
def projStar (hm : 0 < m) : PosMat k m :=
  projZeroSet hm Finset.univ

lemma projSlot_eq_mul (hm : 0 < m) (a : Fin 12) :
    projSlot (k := k) hm a = posD (slotPos1 a) ⟨0, hm⟩ * posD (slotPos2 a) ⟨0, hm⟩ := by
  rw [← projZeroSet_singleton, ← projZeroSet_singleton, projZeroSet_mul]
  rfl

lemma projAux_eq_mul (hm : 0 < m) :
    projAux (k := k) hm = posD auxPos1 ⟨0, hm⟩ * posD auxPos2 ⟨0, hm⟩ := by
  rw [← projZeroSet_singleton, ← projZeroSet_singleton, projZeroSet_mul]
  rfl

/-- Row-sum operator `L_j = ∑_i f_{j, i}` on position `j`. -/
def opL (hm : 0 < m) (j : Fin 26) : PosMat k m :=
  ∑ i : Fin m, posF (k := k) hm j i

/-- Column-sum operator `R_p = ∑_i x_{p, i}` on auxiliary position `p`. -/
def opR (hm : 0 < m) (p : Fin 26) : PosMat k m :=
  ∑ i : Fin m, posX (k := k) hm p i

/-- Transfer operator `U_{j, p} = ∑_i x_{j, i} * f_{p, i}` from auxiliary position `p` to
active position `j`. -/
def opU (hm : 0 < m) (j p : Fin 26) : PosMat k m :=
  ∑ i : Fin m, posX (k := k) hm j i * posF (k := k) hm p i

lemma opL_mul_posD (hm : 0 < m) (j : Fin 26) (i : Fin m) :
    opL (k := k) hm j * posD j i = posF hm j i := by
  simp only [opL, Finset.sum_mul, posF, posD, posUnit_mul_same]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma posD_zero_mul_opL (hm : 0 < m) (j : Fin 26) :
    posD j ⟨0, hm⟩ * opL (k := k) hm j = opL hm j := by
  simp only [opL, Finset.mul_sum, posD, posF, posUnit_mul_same, ↓reduceIte]

lemma posF_mul_opU (hm : 0 < m) (j p : Fin 26) (i : Fin m) :
    posF (k := k) hm j i * opU hm j p = posD j ⟨0, hm⟩ * posF hm p i := by
  simp only [opU, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc, posF, posX, posUnit_mul_same, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; rfl
  · intro r _ hr
    rw [← Matrix.mul_assoc, posF, posX, posUnit_mul_same,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hr), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma posF_mul_opR (hm : 0 < m) (p : Fin 26) (i : Fin m) :
    posF (k := k) hm p i * opR hm p = posD p ⟨0, hm⟩ := by
  simp only [opR, Finset.mul_sum, posF, posX, posUnit_mul_same]
  rw [Finset.sum_eq_single i]
  · simp [posD]
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma opL_comm_posUnit (hm : 0 < m) {j q : Fin 26} (hne : j ≠ q) (i r : Fin m) :
    opL (k := k) hm j * posUnit q i r = posUnit q i r * opL hm j := by
  simp only [opL, Finset.sum_mul, Finset.mul_sum, posF]
  refine Finset.sum_congr rfl fun s _ ↦ posUnit_comm_of_ne hne _ _ _ _

lemma opR_comm_posUnit (hm : 0 < m) {p q : Fin 26} (hne : p ≠ q) (i r : Fin m) :
    opR (k := k) hm p * posUnit q i r = posUnit q i r * opR hm p := by
  simp only [opR, Finset.sum_mul, Finset.mul_sum, posX]
  refine Finset.sum_congr rfl fun s _ ↦ posUnit_comm_of_ne hne _ _ _ _

lemma opU_comm_posUnit (hm : 0 < m) {j p q : Fin 26} (hj : j ≠ q) (hp : p ≠ q) (i r : Fin m) :
    opU (k := k) hm j p * posUnit q i r = posUnit q i r * opU hm j p := by
  simp only [opU, Finset.sum_mul, Finset.mul_sum, posX, posF]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_assoc, posUnit_comm_of_ne hp, ← Matrix.mul_assoc, posUnit_comm_of_ne hj,
    Matrix.mul_assoc]

/-- Diagonal mask on `PosVec m` defined by a Boolean predicate `mask : PosVec m → Bool`. -/
def diagMask (mask : PosVec m → Bool) : PosMat k m :=
  Matrix.diagonal (fun x ↦ if mask x then (1 : k) else 0)

lemma diagMask_idem (mask : PosVec m → Bool) :
    diagMask (k := k) mask * diagMask mask = diagMask mask := by
  rw [diagMask, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext y
  cases mask y <;> simp

lemma diagMask_comm_posD (mask : PosVec m → Bool) (p : Fin 26) (i : Fin m) :
    diagMask (k := k) mask * posD p i = posD p i * diagMask mask := by
  ext y x
  simp only [diagMask, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : y = x
  · subst h; rw [mul_comm]
  · have h0 : posD (k := k) p i y x = 0 := by
      simp only [posD, posUnit, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro hy hx
      exact h (by rw [hy, ← hx, Function.update_eq_self])
    rw [h0, mul_zero, zero_mul]

lemma diagMask_comm_posUnit_of_indep (mask : PosVec m → Bool) {p : Fin 26}
    (hind : ∀ x i, mask (Function.update x p i) = mask x) (i j : Fin m) :
    diagMask (k := k) mask * posUnit p i j = posUnit p i j * diagMask mask := by
  ext y x
  simp only [diagMask, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : y = Function.update x p i ∧ x p = j
  · rcases h with ⟨hy, hx⟩
    rw [hy, hind]
    simp [posUnit, hx]
  · have h0 : posUnit (k := k) p i j y x = 0 := by simp [posUnit, h]
    rw [h0, mul_zero, zero_mul]

lemma opL_apply (hm : 0 < m) (j : Fin 26) (y x : PosVec m) :
    opL (k := k) hm j y x = if y = Function.update x j ⟨0, hm⟩ then 1 else 0 := by
  simp only [opL, Matrix.sum_apply, posF, posUnit]
  rw [Finset.sum_eq_single (x j)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma opR_apply (hm : 0 < m) (p : Fin 26) (y x : PosVec m) :
    opR (k := k) hm p y x = if y = Function.update x p (y p) ∧ x p = ⟨0, hm⟩ then 1 else 0 := by
  simp only [opR, Matrix.sum_apply, posX, posUnit]
  refine Finset.sum_eq_single (y p) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
  intro i _ hi
  rw [ite_eq_right_iff]
  rintro ⟨hy, _⟩
  exact absurd (by rw [hy, Function.update_self]) hi

lemma opU_apply (hm : 0 < m) {j p : Fin 26} (hne : j ≠ p) (y x : PosVec m) :
    opU (k := k) hm j p y x =
      if y = Function.update (Function.update x p ⟨0, hm⟩) j (x p) ∧ x j = ⟨0, hm⟩
      then 1 else 0 := by
  simp only [opU, Matrix.sum_apply]
  have hterm : ∀ i : Fin m,
      (posX (k := k) hm j i * posF (k := k) hm p i) y x =
        if y = Function.update (Function.update x p ⟨0, hm⟩) j i ∧ x p = i ∧ x j = ⟨0, hm⟩
        then 1 else 0 := by
    intro i
    rw [Matrix.mul_apply]
    by_cases hxp : x p = i
    · rw [Finset.sum_eq_single (Function.update x p ⟨0, hm⟩)]
      · simp [posX, posF, posUnit, hxp, Function.update_of_ne hne]
      · intro z _ hz; simp [posF, posUnit, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hxp]
      · intro z _; simp [posF, posUnit, hxp]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (x p)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Full auxiliary `R = R_{24} * R_{25}`. -/
def opRFull (hm : 0 < m) : PosMat k m :=
  opR (k := k) hm auxPos1 * opR (k := k) hm auxPos2

/-- Slot transfer `U_a = U_{2a, 24} * U_{2a+1, 25}`. -/
def opUSlot (hm : 0 < m) (a : Fin 12) : PosMat k m :=
  opU (k := k) hm (slotPos1 a) auxPos1 * opU (k := k) hm (slotPos2 a) auxPos2

/-- Ordered product of `opL` over positions `s, s + 1, …, s + len - 1` (`s + len ≤ 24`). -/
def opLRange (hm : 0 < m) (s : ℕ) : (len : ℕ) → s + len ≤ 24 → PosMat k m
  | 0, _ => 1
  | len + 1, h => opLRange hm s len (by omega) * opL (k := k) hm ⟨s + len, by omega⟩

lemma opLRange_apply (hm : 0 < m) (s : ℕ) :
    ∀ (len : ℕ) (h : s + len ≤ 24) (y x : PosVec m),
      opLRange (k := k) hm s len h y x =
        if y = (fun p ↦ if s ≤ p.val ∧ p.val < s + len then ⟨0, hm⟩ else x p)
        then 1 else 0
  | 0, _, y, x => by
    simp only [opLRange, Matrix.one_apply]
    have hfun : (fun p : Fin 26 ↦ if s ≤ p.val ∧ p.val < s + 0 then ⟨0, hm⟩ else x p) = x := by
      funext p; split_ifs with hp <;> [omega; rfl]
    rw [hfun]
  | len + 1, h, y, x => by
    rw [opLRange, Matrix.mul_apply]
    let pLast : Fin 26 := ⟨s + len, by omega⟩
    rw [Finset.sum_eq_single (Function.update x pLast ⟨0, hm⟩)]
    · rw [opLRange_apply hm s len (by omega), opL_apply]
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), mul_one]
      have hfun :
          (fun p : Fin 26 ↦
            if s ≤ p.val ∧ p.val < s + len then ⟨0, hm⟩
            else Function.update x pLast ⟨0, hm⟩ p) =
          (fun p : Fin 26 ↦ if s ≤ p.val ∧ p.val < s + (len + 1) then ⟨0, hm⟩ else x p) := by
        funext p
        by_cases h1 : s ≤ p.val ∧ p.val < s + len
        · have h2 : s ≤ p.val ∧ p.val < s + (len + 1) := ⟨h1.1, by omega⟩
          simp [h1, h2]
        · by_cases heq : p = pLast
          · subst heq
            have h2 : s ≤ pLast.val ∧ pLast.val < s + (len + 1) := by simp [pLast]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), Function.update_self]
          · have h2 : ¬ (s ≤ p.val ∧ p.val < s + (len + 1)) := by
              intro h2; apply h1
              refine ⟨h2.1, ?_⟩
              have : p.val ≠ s + len := fun hv ↦ heq (Fin.ext hv)
              omega
            simp [h1, h2, Function.update_of_ne heq]
      rw [hfun]
    · intro z _ hz
      rw [opL_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hz), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma opLRange_comm_posUnit (hm : 0 < m) (s : ℕ) :
    ∀ (len : ℕ) (h : s + len ≤ 24) {q : Fin 26} (_ : ¬ (s ≤ q.val ∧ q.val < s + len))
      (i r : Fin m),
      opLRange (k := k) hm s len h * posUnit q i r = posUnit q i r * opLRange hm s len h
  | 0, _, _, _, _, _ => by simp [opLRange]
  | len + 1, h, q, hq, i, r => by
    have hq1 : ¬ (s ≤ q.val ∧ q.val < s + len) := fun h1 ↦ hq ⟨h1.1, by omega⟩
    have hne : (⟨s + len, by omega⟩ : Fin 26) ≠ q := fun heq ↦ by
      apply hq
      have hqv : q.val = s + len := congrArg Fin.val heq.symm
      exact ⟨by omega, by omega⟩
    rw [opLRange, Matrix.mul_assoc, opL_comm_posUnit hm hne, ← Matrix.mul_assoc,
      opLRange_comm_posUnit hm s len (by omega) hq1, Matrix.mul_assoc]

lemma posD_zero_mul_opLRange (hm : 0 < m) (s : ℕ) :
    ∀ (len : ℕ) (h : s + len ≤ 24) {q : Fin 26} (_ : s ≤ q.val ∧ q.val < s + len),
      posD q ⟨0, hm⟩ * opLRange (k := k) hm s len h = opLRange hm s len h
  | 0, _, _, hq => by omega
  | len + 1, h, q, hq => by
    by_cases hlast : q.val = s + len
    · have hqeq : q = ⟨s + len, by omega⟩ := Fin.ext hlast
      rw [hqeq, opLRange, ← Matrix.mul_assoc]
      have hnot : ¬ (s ≤ (⟨s + len, by omega⟩ : Fin 26).val ∧
          (⟨s + len, by omega⟩ : Fin 26).val < s + len) := by simp
      rw [posD, ← opLRange_comm_posUnit hm s len (by omega) hnot, Matrix.mul_assoc]
      exact congrArg (opLRange hm s len (by omega) * ·) (posD_zero_mul_opL hm ⟨s + len, by omega⟩)
    · have hq1 : s ≤ q.val ∧ q.val < s + len := ⟨hq.1, by omega⟩
      rw [opLRange, ← Matrix.mul_assoc, posD_zero_mul_opLRange hm s len (by omega) hq1]

lemma opRFull_apply (hm : 0 < m) (z x : PosVec m) :
    opRFull (k := k) hm z x =
      if (∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → z p = x p) ∧
         x auxPos1 = ⟨0, hm⟩ ∧ x auxPos2 = ⟨0, hm⟩
      then 1 else 0 := by
  rw [opRFull, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Function.update x auxPos2 (z auxPos2))]
  · rw [opR_apply, opR_apply]
    by_cases hx2 : x auxPos2 = ⟨0, hm⟩
    · simp only [hx2, Function.update_of_ne auxPos1_ne_auxPos2, Function.update_self,
        and_true, ↓reduceIte, mul_one]
      have hcond :
          (z = Function.update (Function.update x auxPos2 (z auxPos2)) auxPos1 (z auxPos1) ∧
            x auxPos1 = ⟨0, hm⟩) ↔
          ((∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → z p = x p) ∧ x auxPos1 = ⟨0, hm⟩) := by
        constructor
        · rintro ⟨hz, hx1⟩
          refine ⟨fun p hp1 hp2 ↦ ?_, hx1⟩
          rw [hz, Function.update_of_ne hp1, Function.update_of_ne hp2]
        · rintro ⟨hz, hx1⟩
          refine ⟨?_, hx1⟩
          funext p
          by_cases hp1 : p = auxPos1
          · subst hp1; simp
          · by_cases hp2 : p = auxPos2
            · subst hp2; simp [auxPos1_ne_auxPos2.symm]
            · simp [hp1, hp2, hz p hp1 hp2]
      by_cases h1 : (∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → z p = x p) ∧ x auxPos1 = ⟨0, hm⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr h1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    · simp [hx2]
  · intro w _ hw
    rw [opR_apply, opR_apply]
    by_cases h2 : w = Function.update x auxPos2 (w auxPos2) ∧ x auxPos2 = ⟨0, hm⟩
    · by_cases h1 : z = Function.update w auxPos1 (z auxPos1) ∧ w auxPos1 = ⟨0, hm⟩
      · exfalso
        apply hw
        have hw2 : w auxPos2 = z auxPos2 := by
          have := congrFun h1.1 auxPos2
          rw [Function.update_of_ne auxPos1_ne_auxPos2.symm] at this
          exact this.symm
        rw [← hw2]
        exact h2.1
      · simp [h1]
    · simp [h2]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma opUSlot_apply (hm : 0 < m) (a : Fin 12) (y z : PosVec m) :
    opUSlot (k := k) hm a y z =
      if y = Function.update (Function.update (Function.update (Function.update z auxPos2 ⟨0, hm⟩)
            (slotPos2 a) (z auxPos2)) auxPos1 ⟨0, hm⟩) (slotPos1 a) (z auxPos1) ∧
         z (slotPos1 a) = ⟨0, hm⟩ ∧ z (slotPos2 a) = ⟨0, hm⟩
      then 1 else 0 := by
  rw [opUSlot, Matrix.mul_apply]
  let w0 : PosVec m :=
    Function.update (Function.update z auxPos2 ⟨0, hm⟩) (slotPos2 a) (z auxPos2)
  rw [Finset.sum_eq_single w0]
  · rw [opU_apply hm (slotPos1_ne_auxPos1 a), opU_apply hm (slotPos2_ne_auxPos2 a)]
    have hw0_s1 : w0 (slotPos1 a) = z (slotPos1 a) := by
      simp [w0, slotPos1_ne_slotPos2 a a, slotPos1_ne_auxPos2 a]
    have hw0_a1 : w0 auxPos1 = z auxPos1 := by
      simp [w0, (slotPos2_ne_auxPos1 a).symm, auxPos1_ne_auxPos2]
    rw [hw0_s1, hw0_a1]
    by_cases hzs2 : z (slotPos2 a) = ⟨0, hm⟩
    · have hw0_eq : w0 = Function.update (Function.update z auxPos2 ⟨0, hm⟩) (slotPos2 a) (z auxPos2) := rfl
      simp only [hzs2, hw0_eq, and_true, ↓reduceIte, mul_one]
    · simp [hzs2]
  · intro w _ hw
    rw [opU_apply hm (slotPos2_ne_auxPos2 a)]
    simp [w0, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact entry evaluation of the block operator `U_a * L_{[2a, 2(a+len))} * diagMask M * R`. -/
theorem blockMaskOp_apply (hm : 0 < m) (a : Fin 12) (len : ℕ) (hlen : 1 ≤ len)
    (hbound : a.val + len ≤ 12) (mask : PosVec m → Bool)
    (y x : PosVec m) :
    (opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
      diagMask (k := k) mask * opRFull (k := k) hm) y x =
      if x auxPos1 = ⟨0, hm⟩ ∧ x auxPos2 = ⟨0, hm⟩ ∧
         y auxPos1 = ⟨0, hm⟩ ∧ y auxPos2 = ⟨0, hm⟩ ∧
         (∀ p : Fin 26, 2 * a.val + 2 ≤ p.val → p.val < 2 * (a.val + len) → y p = ⟨0, hm⟩) ∧
         (∀ p : Fin 26, ¬ (2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len)) →
           p ≠ auxPos1 → p ≠ auxPos2 → y p = x p)
      then
        if mask (Function.update (Function.update x auxPos1 (y (slotPos1 a))) auxPos2 (y (slotPos2 a)))
        then 1 else 0
      else 0 := by
  let x' : PosVec m :=
    Function.update (Function.update x auxPos1 (y (slotPos1 a))) auxPos2 (y (slotPos2 a))
  have h1 :
      (opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
        diagMask (k := k) mask * opRFull (k := k) hm) y x =
      ∑ w : PosVec m,
        ((opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega)) y w *
          (if mask w then 1 else 0)) * opRFull (k := k) hm w x := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [diagMask, Matrix.mul_diagonal]
  rw [h1]
  have hUL : ∀ w : PosVec m,
      (opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega)) y w =
        if y = (fun p ↦
          if p = slotPos1 a then w auxPos1
          else if p = slotPos2 a then w auxPos2
          else if p = auxPos1 ∨ p = auxPos2 then ⟨0, hm⟩
          else if 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len) then ⟨0, hm⟩
          else w p)
        then 1 else 0 := by
    intro w
    rw [Matrix.mul_apply]
    let zw : PosVec m :=
      fun p ↦ if 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len) then ⟨0, hm⟩ else w p
    have hzw_len : 2 * a.val + 2 * len = 2 * (a.val + len) := by omega
    rw [Finset.sum_eq_single zw]
    · rw [opLRange_apply, opUSlot_apply]
      have hzw_eq :
          (fun p : Fin 26 ↦ if 2 * a.val ≤ p.val ∧ p.val < 2 * a.val + 2 * len then ⟨0, hm⟩ else w p) = zw := by
        funext p; simp [zw, hzw_len]
      rw [hzw_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      have hzs1 : zw (slotPos1 a) = ⟨0, hm⟩ := by
        have hlt : 2 * a.val ≤ (slotPos1 a).val ∧ (slotPos1 a).val < 2 * (a.val + len) := by
          simp [slotPos1]; omega
        simp [zw, hlt]
      have hzs2 : zw (slotPos2 a) = ⟨0, hm⟩ := by
        have hlt : 2 * a.val ≤ (slotPos2 a).val ∧ (slotPos2 a).val < 2 * (a.val + len) := by
          simp [slotPos2]; omega
        simp [zw, hlt]
      have hza1 : zw auxPos1 = w auxPos1 := by
        have hlt : ¬ (2 * a.val ≤ auxPos1.val ∧ auxPos1.val < 2 * (a.val + len)) := by
          simp [auxPos1]; omega
        simp [zw, hlt]
      have hza2 : zw auxPos2 = w auxPos2 := by
        have hlt : ¬ (2 * a.val ≤ auxPos2.val ∧ auxPos2.val < 2 * (a.val + len)) := by
          simp [auxPos2]; omega
        simp [zw, hlt]
      simp only [hzs1, hzs2, hza1, hza2, and_self, and_true]
      congr 1
      apply propext
      constructor <;> intro hy <;> rw [hy] <;> funext p
      · by_cases h1 : p = slotPos1 a
        · subst h1; simp
        · by_cases h2 : p = slotPos2 a
          · subst h2
            simp [h1, (slotPos2_ne_auxPos1 a)]
          · by_cases h3 : p = auxPos1
            · subst h3; simp [h1, h2]
            · by_cases h4 : p = auxPos2
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4, zw]
      · by_cases h1 : p = slotPos1 a
        · subst h1; simp
        · by_cases h2 : p = slotPos2 a
          · subst h2
            simp [h1, (slotPos2_ne_auxPos1 a)]
          · by_cases h3 : p = auxPos1
            · subst h3; simp [h1, h2]
            · by_cases h4 : p = auxPos2
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4, zw]
    · intro z _ hz
      rw [opLRange_apply]
      have hzw_eq :
          (fun p : Fin 26 ↦ if 2 * a.val ≤ p.val ∧ p.val < 2 * a.val + 2 * len then ⟨0, hm⟩ else w p) = zw := by
        funext p; simp [zw, hzw_len]
      rw [hzw_eq, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hz), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single x']
  · rw [hUL, opRFull_apply]
    have hx'_other : ∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → x' p = x p := by
      intro p hp1 hp2
      simp [x', hp1, hp2]
    have hx'_a1 : x' auxPos1 = y (slotPos1 a) := by
      simp [x', auxPos1_ne_auxPos2]
    have hx'_a2 : x' auxPos2 = y (slotPos2 a) := by
      simp [x']
    have hy_iff :
        (y = (fun p ↦
          if p = slotPos1 a then x' auxPos1
          else if p = slotPos2 a then x' auxPos2
          else if p = auxPos1 ∨ p = auxPos2 then ⟨0, hm⟩
          else if 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len) then ⟨0, hm⟩
          else x' p)) ↔
        (y auxPos1 = ⟨0, hm⟩ ∧ y auxPos2 = ⟨0, hm⟩ ∧
          (∀ p : Fin 26, 2 * a.val + 2 ≤ p.val → p.val < 2 * (a.val + len) → y p = ⟨0, hm⟩) ∧
          (∀ p : Fin 26, ¬ (2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len)) →
            p ≠ auxPos1 → p ≠ auxPos2 → y p = x p)) := by
      constructor
      · intro hy
        refine ⟨?_, ?_, ?_, ?_⟩
        · have := congrFun hy auxPos1
          simpa [(slotPos1_ne_auxPos1 a).symm, (slotPos2_ne_auxPos1 a).symm] using this
        · have := congrFun hy auxPos2
          simpa [(slotPos1_ne_auxPos2 a).symm, (slotPos2_ne_auxPos2 a).symm] using this
        · intro p hp1 hp2
          have := congrFun hy p
          have hns1 : p ≠ slotPos1 a := fun h ↦ by subst h; simp only [slotPos1] at hp1; omega
          have hns2 : p ≠ slotPos2 a := fun h ↦ by subst h; simp only [slotPos2] at hp1; omega
          have hna1 : p ≠ auxPos1 := fun h ↦ by subst h; simp only [auxPos1] at hp2; omega
          have hna2 : p ≠ auxPos2 := fun h ↦ by subst h; simp only [auxPos2] at hp2; omega
          have hin : 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len) := ⟨by omega, hp2⟩
          simpa [hns1, hns2, hna1, hna2, hin] using this
        · intro p hout hp1 hp2
          have := congrFun hy p
          have hns1 : p ≠ slotPos1 a := fun h ↦ hout (by subst h; simp [slotPos1]; omega)
          have hns2 : p ≠ slotPos2 a := fun h ↦ hout (by subst h; simp [slotPos2]; omega)
          simpa [hns1, hns2, hp1, hp2, hout, hx'_other p hp1 hp2] using this
      · rintro ⟨hya1, hya2, hyin, hyout⟩
        funext p
        by_cases hs1 : p = slotPos1 a
        · subst hs1; simp [hx'_a1]
        · by_cases hs2 : p = slotPos2 a
          · subst hs2; simp [hs1, hx'_a2]
          · by_cases ha1 : p = auxPos1
            · subst ha1; simp [hs1, hs2, hya1]
            · by_cases ha2 : p = auxPos2
              · subst ha2; simp [hs1, hs2, ha1, hya2]
              · by_cases hin : 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len)
                · have hge : 2 * a.val + 2 ≤ p.val := by
                    have hne1 : p.val ≠ 2 * a.val := fun h ↦ hs1 (Fin.ext h)
                    have hne2 : p.val ≠ 2 * a.val + 1 := fun h ↦ hs2 (Fin.ext h)
                    omega
                  simp [hs1, hs2, ha1, ha2, hin, hyin p hge hin.2]
                · simp [hs1, hs2, ha1, ha2, hin, hx'_other p ha1 ha2, hyout p hin ha1 ha2]
    by_cases hx1 : x auxPos1 = ⟨0, hm⟩
    · by_cases hx2 : x auxPos2 = ⟨0, hm⟩
      · have hR1 :
            (if (∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → x' p = x p) ∧
              x auxPos1 = ⟨0, hm⟩ ∧ x auxPos2 = ⟨0, hm⟩ then (1 : k) else 0) = 1 :=
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx'_other, hx1, hx2⟩ h)
        rw [hR1, mul_one]
        by_cases hyc :
            y auxPos1 = ⟨0, hm⟩ ∧ y auxPos2 = ⟨0, hm⟩ ∧
            (∀ p : Fin 26, 2 * a.val + 2 ≤ p.val → p.val < 2 * (a.val + len) → y p = ⟨0, hm⟩) ∧
            (∀ p : Fin 26, ¬ (2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len)) →
              p ≠ auxPos1 → p ≠ auxPos2 → y p = x p)
        · have hL1 : (if y = (fun p ↦
              if p = slotPos1 a then x' auxPos1
              else if p = slotPos2 a then x' auxPos2
              else if p = auxPos1 ∨ p = auxPos2 then ⟨0, hm⟩
              else if 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len) then ⟨0, hm⟩
              else x' p) then (1 : k) else 0) = 1 :=
            ite_eq_left_iff.mpr (fun h ↦ absurd (hy_iff.mpr hyc) h)
          rw [hL1, one_mul]
          symm
          exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx1, hx2, hyc⟩ h)
        · have hL0 : (if y = (fun p ↦
              if p = slotPos1 a then x' auxPos1
              else if p = slotPos2 a then x' auxPos2
              else if p = auxPos1 ∨ p = auxPos2 then ⟨0, hm⟩
              else if 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len) then ⟨0, hm⟩
              else x' p) then (1 : k) else 0) = 0 :=
            ite_eq_right_iff.mpr (fun h ↦ absurd (hy_iff.mp h) hyc)
          rw [hL0, zero_mul]
          symm
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hyc)
      · simp [hx2]
    · simp [hx1]
  · intro w _ hw
    rw [hUL, opRFull_apply]
    by_cases hR : (∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → w p = x p) ∧
        x auxPos1 = ⟨0, hm⟩ ∧ x auxPos2 = ⟨0, hm⟩
    · by_cases hL :
          y = (fun p ↦
            if p = slotPos1 a then w auxPos1
            else if p = slotPos2 a then w auxPos2
            else if p = auxPos1 ∨ p = auxPos2 then ⟨0, hm⟩
            else if 2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + len) then ⟨0, hm⟩
            else w p)
      · exfalso
        apply hw
        funext p
        by_cases hp2 : p = auxPos2
        · subst hp2
          have := congrFun hL (slotPos2 a)
          simp only [(slotPos1_ne_slotPos2 a a).symm, ↓reduceIte] at this
          simp [x', this]
        · by_cases hp1 : p = auxPos1
          · subst hp1
            have := congrFun hL (slotPos1 a)
            simp only [↓reduceIte] at this
            simp [x', auxPos1_ne_auxPos2, this]
          · simp [x', hp1, hp2, hR.1 p hp1 hp2]
      · simp [hL]
    · simp [hR]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma blockMaskOp_projAux (hm : 0 < m) (a : Fin 12) (len : ℕ) (hlen : 1 ≤ len)
    (hbound : a.val + len ≤ 12) (mask : PosVec m → Bool) :
    projAux (k := k) hm * (opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
      diagMask (k := k) mask * opRFull (k := k) hm) =
    opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
      diagMask (k := k) mask * opRFull (k := k) hm ∧
    (opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
      diagMask (k := k) mask * opRFull (k := k) hm) * projAux (k := k) hm =
    opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
      diagMask (k := k) mask * opRFull (k := k) hm := by
  constructor
  · ext y x
    rw [projAux, projZeroSet, Matrix.diagonal_mul, blockMaskOp_apply hm a len hlen hbound mask]
    by_cases h1 : ∀ p ∈ ({auxPos1, auxPos2} : Finset (Fin 26)), y p = ⟨0, hm⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
      symm
      rw [ite_eq_right_iff]
      intro hc
      exact absurd (by simp [hc.2.2.1, hc.2.2.2.1]) h1
  · ext y x
    rw [projAux, projZeroSet, Matrix.mul_diagonal, blockMaskOp_apply hm a len hlen hbound mask]
    by_cases h1 : ∀ p ∈ ({auxPos1, auxPos2} : Finset (Fin 26)), x p = ⟨0, hm⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), mul_zero]
      symm
      rw [ite_eq_right_iff]
      intro hc
      exact absurd (by simp [hc.1, hc.2.1]) h1

lemma blockMaskOp_comm_posUnit_outside (hm : 0 < m) (a : Fin 12) (len : ℕ) (hlen : 1 ≤ len)
    (hbound : a.val + len ≤ 12) (mask : PosVec m → Bool)
    {q : Fin 26} (hq : ¬ (2 * a.val ≤ q.val ∧ q.val < 2 * (a.val + len)))
    (hq1 : q ≠ auxPos1) (hq2 : q ≠ auxPos2)
    (hind : ∀ x i, mask (Function.update x q i) = mask x) (i j : Fin m) :
    (opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
      diagMask (k := k) mask * opRFull (k := k) hm) * posUnit (k := k) q i j =
    posUnit (k := k) q i j * (opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
      diagMask (k := k) mask * opRFull (k := k) hm) := by
  have hqs1 : slotPos1 a ≠ q := fun h ↦ hq (by rw [← h]; simp [slotPos1]; omega)
  have hqs2 : slotPos2 a ≠ q := fun h ↦ hq (by rw [← h]; simp [slotPos2]; omega)
  have hR : opRFull (k := k) hm * posUnit (k := k) q i j = posUnit (k := k) q i j * opRFull (k := k) hm := by
    rw [opRFull, Matrix.mul_assoc, opR_comm_posUnit hm hq2.symm, ← Matrix.mul_assoc,
      opR_comm_posUnit hm hq1.symm, Matrix.mul_assoc]
  have hZ : diagMask (k := k) mask * posUnit (k := k) q i j = posUnit (k := k) q i j * diagMask (k := k) mask :=
    diagMask_comm_posUnit_of_indep mask hind i j
  have hL : opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) * posUnit (k := k) q i j =
      posUnit (k := k) q i j * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) :=
    opLRange_comm_posUnit hm (2 * a.val) (2 * len) (by omega) (by omega) i j
  have hU : opUSlot (k := k) hm a * posUnit (k := k) q i j = posUnit (k := k) q i j * opUSlot (k := k) hm a := by
    rw [opUSlot, Matrix.mul_assoc, opU_comm_posUnit hm hqs2 hq2.symm, ← Matrix.mul_assoc,
      opU_comm_posUnit hm hqs1 hq1.symm, Matrix.mul_assoc]
  calc
    opUSlot (k := k) hm a * opLRange (k := k) hm (2 * a.val) (2 * len) (by omega) *
        diagMask (k := k) mask * opRFull (k := k) hm * posUnit (k := k) q i j
      = opUSlot hm a * opLRange hm (2 * a.val) (2 * len) (by omega) * diagMask mask *
          (opRFull hm * posUnit q i j) := by simp [Matrix.mul_assoc]
    _ = opUSlot hm a * opLRange hm (2 * a.val) (2 * len) (by omega) *
          (diagMask mask * posUnit q i j) * opRFull hm := by rw [hR]; simp [Matrix.mul_assoc]
    _ = opUSlot hm a * (opLRange hm (2 * a.val) (2 * len) (by omega) * posUnit q i j) *
          diagMask mask * opRFull hm := by rw [hZ]; simp [Matrix.mul_assoc]
    _ = (opUSlot hm a * posUnit q i j) * opLRange hm (2 * a.val) (2 * len) (by omega) *
          diagMask mask * opRFull hm := by rw [hL]; simp [Matrix.mul_assoc]
    _ = posUnit q i j * (opUSlot hm a * opLRange hm (2 * a.val) (2 * len) (by omega) *
          diagMask mask * opRFull hm) := by rw [hU]; simp [Matrix.mul_assoc]

/-! ### 22 distinguished special coordinates in `PosVec m` (for `2 ≤ m`) and `moveOp` -/

/-- For `2 ≤ m` and `idx : Fin 22`, the basis vector of `PosVec m` encoding `idx` in binary
on positions `0..4` and `0` on positions `5..25`. -/
def specialPosVec {m : ℕ} (hm2 : 2 ≤ m) (idx : Fin 22) : PosVec m :=
  fun p ↦
    if p.val < 5 then
      if idx.val.testBit p.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else ⟨0, by omega⟩

lemma specialPosVec_injective {m : ℕ} (hm2 : 2 ≤ m) :
    Function.Injective (specialPosVec hm2) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · have h := congrFun hab ⟨i, by omega⟩
    simp only [specialPosVec, hi, ↓reduceIte] at h
    by_cases ha : a.val.testBit i <;> by_cases hb : b.val.testBit i
    · simp [ha, hb]
    · simp [ha, hb] at h
    · simp [ha, hb] at h
    · simp [ha, hb]
  · have ha : a.val < 2 ^ i := lt_of_lt_of_le (by have := a.isLt; omega)
      (Nat.pow_le_pow_right (by decide) (by omega : 5 ≤ i))
    have hb : b.val < 2 ^ i := lt_of_lt_of_le (by have := b.isLt; omega)
      (Nat.pow_le_pow_right (by decide) (by omega : 5 ≤ i))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

/-- Product of `posX j 1` over `j < n` (`n ≤ 5`) where bit `j` of `idx` is set. -/
def moveOpPrefix {m : ℕ} (hm2 : 2 ≤ m) (idx : Fin 22) : (n : ℕ) → n ≤ 5 → PosMat k m
  | 0, _ => 1
  | n + 1, hn =>
      moveOpPrefix hm2 idx n (by omega) *
        if idx.val.testBit n then posX (k := k) (by omega) ⟨n, by omega⟩ ⟨1, by omega⟩
        else 1

/-- Operator moving `posZero` to `specialPosVec hm2 idx` (and killing vectors with nonzero bits
at positions where `idx` has bit `1`). -/
def moveOpMat {m : ℕ} (hm2 : 2 ≤ m) (idx : Fin 22) : PosMat k m :=
  moveOpPrefix hm2 idx 5 le_rfl

lemma moveOpPrefix_apply {m : ℕ} (hm2 : 2 ≤ m) (idx : Fin 22) :
    ∀ (n : ℕ) (hn : n ≤ 5) (y x : PosVec m),
      moveOpPrefix (k := k) hm2 idx n hn y x =
        if y = (fun p ↦ if p.val < n ∧ idx.val.testBit p.val then ⟨1, by omega⟩ else x p) ∧
           (∀ p : Fin 26, p.val < n → idx.val.testBit p.val → x p = ⟨0, by omega⟩)
        then 1 else 0
  | 0, _, y, x => by
    simp only [moveOpPrefix, Matrix.one_apply, Nat.not_lt_zero, false_and, ↓reduceIte,
      IsEmpty.forall_iff, forall_const, and_true]
  | n + 1, hn, y, x => by
    rw [moveOpPrefix]
    by_cases hbit : idx.val.testBit n
    · simp only [hbit, ↓reduceIte]
      rw [Matrix.mul_apply]
      let pn : Fin 26 := ⟨n, by omega⟩
      by_cases hxn : x pn = ⟨0, by omega⟩
      · rw [Finset.sum_eq_single (Function.update x pn ⟨1, by omega⟩)]
        · rw [moveOpPrefix_apply hm2 idx n (by omega)]
          have hpos : posX (k := k) (by omega) pn ⟨1, by omega⟩ (Function.update x pn ⟨1, by omega⟩) x = 1 := by
            simp [posX, posUnit, hxn]
          rw [hpos, mul_one]
          congr 1
          apply propext
          constructor
          · rintro ⟨hy, hall⟩
            refine ⟨?_, ?_⟩
            · rw [hy]; funext p
              by_cases hlt : p.val < n
              · have hne : p ≠ pn := fun h ↦ by have := congrArg Fin.val h; simp [pn] at this; omega
                have hlt' : p.val < n + 1 := by omega
                simp [hlt, hlt', Function.update_of_ne hne]
              · by_cases heq : p.val = n
                · have hp : p = pn := Fin.ext heq
                  subst hp; simp [pn, hbit]
                · have hne : p ≠ pn := fun h ↦ heq (congrArg Fin.val h)
                  have hlt' : ¬ p.val < n + 1 := by omega
                  simp [hlt, hlt', Function.update_of_ne hne]
            · intro p hplt hpbit
              by_cases hlt : p.val < n
              · have hne : p ≠ pn := fun h ↦ by have := congrArg Fin.val h; simp [pn] at this; omega
                have := hall p hlt hpbit
                rwa [Function.update_of_ne hne] at this
              · have hp : p = pn := Fin.ext (by simp [pn]; omega)
                subst hp; exact hxn
          · rintro ⟨hy, hall⟩
            refine ⟨?_, ?_⟩
            · rw [hy]; funext p
              by_cases hlt : p.val < n
              · have hne : p ≠ pn := fun h ↦ by have := congrArg Fin.val h; simp [pn] at this; omega
                have hlt' : p.val < n + 1 := by omega
                simp [hlt, hlt', Function.update_of_ne hne]
              · by_cases heq : p.val = n
                · have hp : p = pn := Fin.ext heq
                  subst hp; simp [pn, hbit]
                · have hne : p ≠ pn := fun h ↦ heq (congrArg Fin.val h)
                  have hlt' : ¬ p.val < n + 1 := by omega
                  simp [hlt, hlt', Function.update_of_ne hne]
            · intro p hplt hpbit
              have hne : p ≠ pn := fun h ↦ by have := congrArg Fin.val h; simp [pn] at this; omega
              rw [Function.update_of_ne hne]
              exact hall p (by omega) hpbit
        · intro z _ hz
          have h0 : posX (k := k) (by omega) pn ⟨1, by omega⟩ z x = 0 := by
            simp [posX, posUnit, hz]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · symm
          rw [ite_eq_right_iff]
          rintro ⟨_, hall⟩
          exact absurd (hall pn (by simp [pn]) hbit) hxn
        · intro z _
          have h0 : posX (k := k) (by omega) pn ⟨1, by omega⟩ z x = 0 := by
            simp [posX, posUnit, hxn]
          rw [h0, mul_zero]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [moveOpPrefix_apply hm2 idx n (by omega)]
      congr 1
      apply propext
      constructor
      · rintro ⟨hy, hall⟩
        refine ⟨?_, ?_⟩
        · rw [hy]; funext p
          by_cases heq : p.val = n
          · simp [heq, hbit]
          · have hiff : p.val < n ↔ p.val < n + 1 := by omega
            simp [hiff]
        · intro p hplt hpbit
          have hne : p.val ≠ n := fun heq ↦ by rw [heq] at hpbit; exact hbit hpbit
          exact hall p (by omega) hpbit
      · rintro ⟨hy, hall⟩
        refine ⟨?_, ?_⟩
        · rw [hy]; funext p
          by_cases heq : p.val = n
          · simp [heq, hbit]
          · have hiff : p.val < n ↔ p.val < n + 1 := by omega
            simp [hiff]
        · intro p hplt hpbit
          exact hall p (by omega) hpbit

lemma moveOpMat_apply_posZero {m : ℕ} (hm2 : 2 ≤ m) (idx : Fin 22) (y : PosVec m) :
    moveOpMat (k := k) hm2 idx y (posZero (by omega)) =
      if y = specialPosVec hm2 idx then 1 else 0 := by
  rw [moveOpMat, moveOpPrefix_apply]
  have hall : ∀ p : Fin 26, p.val < 5 → idx.val.testBit p.val = true →
      posZero (by omega : 0 < m) p = ⟨0, by omega⟩ := fun _ _ _ ↦ rfl
  have hfun :
      (fun p : Fin 26 ↦ if p.val < 5 ∧ idx.val.testBit p.val then (⟨1, by omega⟩ : Fin m)
        else posZero (by omega) p) = specialPosVec hm2 idx := by
    funext p
    by_cases hp : p.val < 5 <;> by_cases hb : idx.val.testBit p.val <;>
      simp [specialPosVec, posZero, hp, hb]
  rw [hfun]
  by_cases hy : y = specialPosVec hm2 idx
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy, hall⟩ h), ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
  · simp only [hy, false_and, ↓reduceIte]

/-! ### Minor-inverse theorem over any field `k` -/

/-- Helper: extract a linearly independent spanning subset of indices from a family of vectors
in a vector space over `k`. -/
private lemma exists_finset_basis_of_family {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module k V] (f : ι → V) :
    ∃ S : Finset ι,
      LinearIndependent k (fun x : S ↦ f x.1) ∧
      Submodule.span k (Set.range (fun x : S ↦ f x.1)) = Submodule.span k (Set.range f) := by
  classical
  obtain ⟨s, hs_sub, hspan, hli⟩ := exists_linearIndependent k (Set.range f)
  have hpick : ∀ w : s, ∃ i : ι, f i = w.1 := fun w ↦ hs_sub w.2
  choose g hg using hpick
  have hginj : Function.Injective g := fun w₁ w₂ heq ↦
    Subtype.ext (by rw [← hg w₁, ← hg w₂, heq])
  let S : Finset ι := (Set.range g).toFinset
  have hmem : ∀ i, i ∈ S ↔ ∃ w : s, g w = i := fun i ↦ by
    simp [S]
  let e : s ≃ S :=
    { toFun := fun w ↦ ⟨g w, (hmem _).mpr ⟨w, rfl⟩⟩
      invFun := fun i ↦ Classical.choose ((hmem i.1).mp i.2)
      left_inv := fun w ↦ hginj (Classical.choose_spec ((hmem (g w)).mp ((hmem _).mpr ⟨w, rfl⟩)))
      right_inv := fun i ↦ Subtype.ext (Classical.choose_spec ((hmem i.1).mp i.2)) }
  have hfe : (fun x : S ↦ f x.1) ∘ e = (fun w : s ↦ w.1) := by
    funext w; exact hg w
  have hliS : LinearIndependent k (fun x : S ↦ f x.1) := by
    have h1 : LinearIndependent k ((fun w : s ↦ w.1) ∘ e.symm) :=
      hli.comp e.symm e.symm.injective
    have h2 : (fun w : s ↦ w.1) ∘ e.symm = (fun x : S ↦ f x.1) := by
      funext x
      have := congrFun hfe (e.symm x)
      simpa using this.symm
    rwa [h2] at h1
  have hrange : Set.range (fun x : S ↦ f x.1) = s := by
    ext v; constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨w, hw⟩ := (hmem x.1).mp x.2
      dsimp only
      rw [← hw, hg w]; exact w.2
    · intro hv
      refine ⟨e ⟨v, hv⟩, hg ⟨v, hv⟩⟩
  exact ⟨S, hliS, by rw [hrange, hspan]⟩

/-- **Minor-inverse theorem over an arbitrary field `k`**: for any matrix `Q : Matrix α β k`
between finite types, there exist row and column subsets `S_row, S_col` (diagonal 0-1 masks
`P, R₀`) and a matrix `M : Matrix β α k` such that `C₀ = P * Q * R₀`, `M = R₀ * M * P`,
`M * C₀ = R₀`, `C₀ * M = P`, and `Q * M * Q = Q`. -/
theorem exists_minor_inverse {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Q : Matrix α β k) :
    ∃ (S_row : Finset α) (S_col : Finset β) (M : Matrix β α k),
      let P : Matrix α α k := Matrix.diagonal (fun a ↦ if a ∈ S_row then 1 else 0)
      let R₀ : Matrix β β k := Matrix.diagonal (fun b ↦ if b ∈ S_col then 1 else 0)
      let C₀ : Matrix α β k := P * Q * R₀
      M = R₀ * M * P ∧ M * C₀ = R₀ ∧ C₀ * M = P ∧ Q * M * Q = Q := by
  classical
  -- Step 1: Choose a basis `S_col` of the column space `W` from the columns of `Q`.
  let col : β → (α → k) := fun b a ↦ Q a b
  obtain ⟨S_col, hcol_li, hcol_span⟩ := exists_finset_basis_of_family (k := k) col
  -- Step 2: The rows of `Q` restricted to `S_col` span all of `S_col → k`.
  let rowSub : α → (S_col → k) := fun a b ↦ Q a b.1
  have hrow_span_top : Submodule.span k (Set.range rowSub) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_zero⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span k (Set.range rowSub)) (lt_top_iff_ne_top.mpr hne)
    let v : S_col → k := fun b ↦ φ (Pi.single b 1)
    have hv_zero : ∀ a : α, ∑ b : S_col, v b * Q a b.1 = 0 := by
      intro a
      have h1 : φ (rowSub a) = 0 := hφ_zero (Submodule.subset_span ⟨a, rfl⟩)
      have hdecomp : rowSub a = ∑ b : S_col, (Q a b.1) • Pi.single b (1 : k) := by
        funext b
        simp [rowSub, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at h1
      simpa only [map_smul, smul_eq_mul, mul_comm, v] using h1
    have hlin : ∑ b : S_col, v b • col b.1 = 0 := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col]
      exact hv_zero a
    have hv_all_zero : ∀ b : S_col, v b = 0 :=
      Fintype.linearIndependent_iff.mp hcol_li v hlin
    apply hφ_ne
    apply LinearMap.ext; intro w
    have hw : w = ∑ b : S_col, w b • Pi.single b (1 : k) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    simp [map_smul, v, hv_all_zero]
  -- Step 3: Choose a basis `S_row` of `S_col → k` from `rowSub`.
  obtain ⟨S_row, hB_li, hB_span'⟩ := exists_finset_basis_of_family (k := k) rowSub
  have hB_span : Submodule.span k (Set.range (fun a : S_row ↦ rowSub a.1)) = ⊤ :=
    hB_span'.trans hrow_span_top
  let B : Matrix S_row S_col k := fun a b ↦ Q a.1 b.1
  let bas : Module.Basis S_row k (S_col → k) := Module.Basis.mk hB_li (le_of_eq hB_span.symm)
  let eqv : (S_row → k) ≃ₗ[k] (S_col → k) := bas.equivFun.symm
  have heqv_apply : ∀ u : S_row → k, eqv u = B.vecMul u := by
    intro u
    have hu : eqv u = ∑ a : S_row, u a • rowSub a.1 := by
      simp [eqv, bas, Module.Basis.equivFun_symm_apply]
    rw [hu]
    funext b
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, rowSub, B]
  -- Represent `eqv.symm` as a matrix `Binv : Matrix S_col S_row k` with `B * Binv = 1` and `Binv * B = 1`.
  let Binv : Matrix S_col S_row k := fun b a ↦ eqv.symm (Pi.single b 1) a
  have hBinv_vecMul : ∀ w : S_col → k, Binv.vecMul w = eqv.symm w := by
    intro w
    have hw : w = ∑ b : S_col, w b • Pi.single b (1 : k) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    funext a
    simp [Matrix.vecMul, dotProduct, Binv, Finset.sum_apply]
  have hBBinv : B * Binv = 1 := by
    ext a₁ a₂
    have h := congrFun (eqv.symm_apply_apply (Pi.single a₁ (1 : k))) a₂
    rw [heqv_apply, ← hBinv_vecMul, Matrix.vecMul_vecMul] at h
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h
  have hBinvB : Binv * B = 1 := by
    ext b₁ b₂
    have h := congrFun (eqv.apply_symm_apply (Pi.single b₁ (1 : k))) b₂
    rw [heqv_apply, ← hBinv_vecMul, Matrix.vecMul_vecMul] at h
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h
  -- Step 4: Extend `Binv` by zero to `M : Matrix β α k`.
  let M : Matrix β α k := fun b a ↦
    if hb : b ∈ S_col then if ha : a ∈ S_row then Binv ⟨b, hb⟩ ⟨a, ha⟩ else 0 else 0
  refine ⟨S_row, S_col, M, ?_, ?_, ?_, ?_⟩
  · -- `M = R₀ * M * P`
    ext b a
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [M]
    by_cases hb : b ∈ S_col <;> by_cases ha : a ∈ S_row <;> simp [hb, ha]
  · -- `M * C₀ = R₀`
    ext b₁ b₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hb1 : b₁ ∈ S_col
    · by_cases hb2 : b₂ ∈ S_col
      · have hsum :
            ∑ a : α, M b₁ a * ((if a ∈ S_row then (1 : k) else 0) * Q a b₂ *
              if b₂ ∈ S_col then 1 else 0) =
            ∑ a : S_row, Binv ⟨b₁, hb1⟩ a * B a ⟨b₂, hb2⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ S_row) (fun a _ ha ↦ by simp [M, hb1, ha])]
          rw [← Finset.sum_coe_sort S_row (fun a ↦ M b₁ a * ((if a ∈ S_row then (1 : k) else 0) * Q a b₂ * if b₂ ∈ S_col then 1 else 0))]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [M, hb1, hb2, a.2, B]
        rw [hsum]
        have h := congrFun (congrFun hBinvB ⟨b₁, hb1⟩) ⟨b₂, hb2⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at h
        rw [h]
        by_cases heq : b₁ = b₂
        · subst heq; simp [Matrix.diagonal, hb1]
        · simp [Matrix.diagonal, heq]
      · rw [Finset.sum_eq_zero]
        · have hne : b₁ ≠ b₂ := fun h ↦ hb2 (h ▸ hb1)
          simp [Matrix.diagonal, hne]
        · intro a _; simp [hb2]
    · rw [Finset.sum_eq_zero]
      · by_cases heq : b₁ = b₂
        · subst heq; simp [Matrix.diagonal, hb1]
        · simp [Matrix.diagonal, heq]
      · intro a _; simp [M, hb1]
  · -- `C₀ * M = P`
    ext a₁ a₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases ha1 : a₁ ∈ S_row
    · by_cases ha2 : a₂ ∈ S_row
      · have hsum :
            ∑ b : β, ((if a₁ ∈ S_row then (1 : k) else 0) * Q a₁ b *
              (if b ∈ S_col then 1 else 0)) * M b a₂ =
            ∑ b : S_col, B ⟨a₁, ha1⟩ b * Binv b ⟨a₂, ha2⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ S_col) (fun b _ hb ↦ by simp [M, hb])]
          rw [← Finset.sum_coe_sort S_col (fun b ↦ ((if a₁ ∈ S_row then (1 : k) else 0) * Q a₁ b * (if b ∈ S_col then 1 else 0)) * M b a₂)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [M, ha1, ha2, b.2, B]
        rw [hsum]
        have h := congrFun (congrFun hBBinv ⟨a₁, ha1⟩) ⟨a₂, ha2⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at h
        rw [h]
        by_cases heq : a₁ = a₂
        · subst heq; simp [Matrix.diagonal, ha1]
        · simp [Matrix.diagonal, heq]
      · rw [Finset.sum_eq_zero]
        · have hne : a₁ ≠ a₂ := fun h ↦ ha2 (h ▸ ha1)
          simp [Matrix.diagonal, hne]
        · intro b _; simp [M, ha2]
    · rw [Finset.sum_eq_zero]
      · by_cases heq : a₁ = a₂
        · subst heq; simp [Matrix.diagonal, ha1]
        · simp [Matrix.diagonal, heq]
      · intro b _; simp [ha1]
  · -- `Q * M * Q = Q`
    have hfix_col : ∀ b ∈ S_col, (Q * M).mulVec (col b) = col b := by
      intro b hbS
      funext a
      have hMQ : ∀ b' : β, (M * Q) b' b = if b' = b then 1 else 0 := by
        intro b'
        rw [Matrix.mul_apply]
        by_cases hb' : b' ∈ S_col
        · have hsum : ∑ a' : α, M b' a' * Q a' b = ∑ a' : S_row, Binv ⟨b', hb'⟩ a' * B a' ⟨b, hbS⟩ := by
            rw [← Finset.sum_subset (Finset.subset_univ S_row) (fun a' _ ha' ↦ by simp [M, hb', ha'])]
            rw [← Finset.sum_coe_sort S_row (fun a' ↦ M b' a' * Q a' b)]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            simp [M, hb', a'.2, B]
          rw [hsum]
          have h := congrFun (congrFun hBinvB ⟨b', hb'⟩) ⟨b, hbS⟩
          simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at h
          exact h
        · rw [Finset.sum_eq_zero]
          · have hne : b' ≠ b := fun h ↦ hb' (h ▸ hbS)
            simp [hne]
          · intro a' _; simp [M, hb']
      change ((Q * M) * Q) a b = Q a b
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [Finset.sum_eq_single b]
      · rw [hMQ b, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · intro b' _ hb'; rw [hMQ b', ite_eq_right_iff.mpr (fun h ↦ absurd h hb'), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfix_all : ∀ b : β, (Q * M).mulVec (col b) = col b := by
      intro b
      have hmem : col b ∈ Submodule.span k (Set.range (fun x : S_col ↦ col x.1)) := by
        rw [hcol_span]
        exact Submodule.subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ ↦ (Q * M).mulVec w = w) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨x, rfl⟩; exact hfix_col x.1 x.2
      · simp
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add, hx, hy]
      · intro c x _ hx; rw [Matrix.mulVec_smul, hx]
    ext a b
    exact congrFun (hfix_all b) a

/-- Block-form minor-inverse data for a finite stack of matrices `Q : ι → PosMat k m` over `k`. -/
structure BlockMinorData (k : Type u) [Field k] (m : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (Q : ι → PosMat k m) where
  maskP : ι → PosVec m → Bool
  maskR0 : PosVec m → Bool
  M : ι → PosMat k m
  C0 : ι → PosMat k m
  PQ : ι → PosMat k m
  RM : ι → PosMat k m
  MC : ι → PosMat k m
  MQ : ι → PosMat k m
  N : PosMat k m
  hPQ : ∀ i, PQ i = diagMask (maskP i) * Q i
  hC0 : ∀ i, C0 i = PQ i * diagMask maskR0
  hRM : ∀ i, RM i = diagMask maskR0 * M i
  hM : ∀ i, M i = RM i * diagMask (maskP i)
  hMC : ∀ i, MC i = M i * C0 i
  hSumMC : ∑ i, MC i = diagMask maskR0
  hC0M : ∀ i j, C0 i * M j = if i = j then diagMask (maskP i) else 0
  hMQ : ∀ i, MQ i = M i * Q i
  hN : N = ∑ i, MQ i
  hQN : ∀ i, Q i * N = Q i

/-- Existence of `BlockMinorData` for any finite stack of matrices `Q : ι → PosMat k m` over `k`. -/
theorem exists_block_minor_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → PosMat k m) : Nonempty (BlockMinorData k m ι Q) := by
  let Qstack : Matrix (ι × PosVec m) (PosVec m) k := fun ix y ↦ Q ix.1 ix.2 y
  obtain ⟨S_row, S_col, Mstack, hM_eq, hMC_eq, hCM_eq, hQMQ_eq⟩ :=
    exists_minor_inverse Qstack
  let maskP : ι → PosVec m → Bool := fun i x ↦ decide ((i, x) ∈ S_row)
  let maskR0 : PosVec m → Bool := fun x ↦ decide (x ∈ S_col)
  let Mblk : ι → PosMat k m := fun i x y ↦ Mstack x (i, y)
  let PQblk : ι → PosMat k m := fun i ↦ diagMask (maskP i) * Q i
  let C0blk : ι → PosMat k m := fun i ↦ PQblk i * diagMask maskR0
  let RMblk : ι → PosMat k m := fun i ↦ diagMask maskR0 * Mblk i
  let MCblk : ι → PosMat k m := fun i ↦ Mblk i * C0blk i
  let MQblk : ι → PosMat k m := fun i ↦ Mblk i * Q i
  let Nmat : PosMat k m := ∑ i, MQblk i
  refine ⟨{
    maskP := maskP
    maskR0 := maskR0
    M := Mblk
    C0 := C0blk
    PQ := PQblk
    RM := RMblk
    MC := MCblk
    MQ := MQblk
    N := Nmat
    hPQ := fun _ ↦ rfl
    hC0 := fun _ ↦ rfl
    hRM := fun _ ↦ rfl
    hM := fun i ↦ by
      ext x y
      have h := congrFun (congrFun hM_eq x) (i, y)
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      show Mblk i x y = (RMblk i * diagMask (k := k) (maskP i)) x y
      rw [diagMask, Matrix.mul_diagonal]
      change Mblk i x y = (diagMask (k := k) maskR0 * Mblk i) x y * _
      rw [diagMask, Matrix.diagonal_mul]
      simpa only [Mblk, maskP, maskR0, decide_eq_true_eq] using h
    hMC := fun _ ↦ rfl
    hSumMC := by
      ext x y
      have h := congrFun (congrFun hMC_eq x) y
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      rw [Matrix.sum_apply]
      have hL : ∀ i : ι, MCblk i x y =
          ∑ z : PosVec m, Mstack x (i, z) *
            ((if (i, z) ∈ S_row then (1 : k) else 0) * Q i z y * if y ∈ S_col then 1 else 0) := by
        intro i
        show (Mblk i * C0blk i) x y = _
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        change Mblk i x z * (PQblk i * diagMask (k := k) maskR0) z y = _
        rw [diagMask, Matrix.mul_diagonal]
        change Mblk i x z * ((diagMask (k := k) (maskP i) * Q i) z y * _) = _
        rw [diagMask, Matrix.diagonal_mul]
        simp [Mblk, maskP, maskR0]
      simp_rw [hL]
      simpa only [Qstack, diagMask, maskR0, decide_eq_true_eq] using h
    hC0M := fun i j ↦ by
      ext x y
      have h := congrFun (congrFun hCM_eq (i, x)) (j, y)
      rw [Matrix.mul_apply] at h
      simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hL : (C0blk i * Mblk j) x y =
          ∑ z : PosVec m,
            ((if (i, x) ∈ S_row then (1 : k) else 0) * Q i x z * if z ∈ S_col then 1 else 0) *
              Mstack z (j, y) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        change (PQblk i * diagMask (k := k) maskR0) x z * Mblk j z y = _
        rw [diagMask, Matrix.mul_diagonal]
        change ((diagMask (k := k) (maskP i) * Q i) x z * _) * Mblk j z y = _
        rw [diagMask, Matrix.diagonal_mul]
        simp [Mblk, maskP, maskR0]
      rw [hL]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
        rw [h]
        by_cases hxy : x = y
        · subst hxy; simp [diagMask, maskP, Matrix.diagonal]
        · have hne : (i, x) ≠ (i, y) := fun hp ↦ hxy (Prod.mk.inj hp).2
          simp [diagMask, Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hxy]
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hij), Matrix.zero_apply, h]
        have hne : (i, x) ≠ (j, y) := fun hp ↦ hij (Prod.mk.inj hp).1
        simp [Matrix.diagonal_apply_ne _ hne]
    hMQ := fun _ ↦ rfl
    hN := rfl
    hQN := fun i ↦ by
      ext x y
      have h := congrFun (congrFun hQMQ_eq (i, x)) y
      simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h
      calc
        (Q i * Nmat) x y
          = ∑ z : PosVec m, Q i x z * ∑ j : ι, ∑ w : PosVec m, Mblk j z w * Q j w y := by
              simp [Nmat, MQblk, Matrix.mul_apply, Matrix.sum_apply]
        _ = ∑ j : ι, ∑ w : PosVec m, (∑ z : PosVec m, Q i x z * Mblk j z w) * Q j w y := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              refine Finset.sum_congr rfl fun z _ ↦ (mul_assoc _ _ _).symm
        _ = Q i x y := h
  }⟩

end PosOperators

end GorensteinSymmetry.Part1
