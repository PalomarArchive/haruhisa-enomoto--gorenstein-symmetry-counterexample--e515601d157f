module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import GorensteinSymmetry.Part1.MatrixCategory

/-! # The 17-vertex quiver, paths and word laws -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-- A vector of 26 tensor-factor indices (`2 * 12` active positions + `2` auxiliary positions). -/
abbrev PosVec (m : ℕ) : Type := Fin 26 → Fin m

/-- The first position `2 * a` of active slot `a : Fin 12`. -/
def slotPos1 (a : Fin 12) : Fin 26 := ⟨2 * a.val, by omega⟩

/-- The second position `2 * a + 1` of active slot `a : Fin 12`. -/
def slotPos2 (a : Fin 12) : Fin 26 := ⟨2 * a.val + 1, by omega⟩

/-- The first auxiliary position `24` (in `W'`). -/
def auxPos1 : Fin 26 := ⟨24, by decide⟩

/-- The second auxiliary position `25` (in `W'`). -/
def auxPos2 : Fin 26 := ⟨25, by decide⟩

lemma slotPos1_ne_slotPos2 (a b : Fin 12) : slotPos1 a ≠ slotPos2 b := by
  intro h
  have := congrArg Fin.val h
  simp only [slotPos1, slotPos2] at this
  omega

lemma slotPos1_ne_auxPos1 (a : Fin 12) : slotPos1 a ≠ auxPos1 := by
  intro h; have := congrArg Fin.val h; simp only [slotPos1, auxPos1] at this; omega

lemma slotPos1_ne_auxPos2 (a : Fin 12) : slotPos1 a ≠ auxPos2 := by
  intro h; have := congrArg Fin.val h; simp only [slotPos1, auxPos2] at this; omega

lemma slotPos2_ne_auxPos1 (a : Fin 12) : slotPos2 a ≠ auxPos1 := by
  intro h; have := congrArg Fin.val h; simp only [slotPos2, auxPos1] at this; omega

lemma slotPos2_ne_auxPos2 (a : Fin 12) : slotPos2 a ≠ auxPos2 := by
  intro h; have := congrArg Fin.val h; simp only [slotPos2, auxPos2] at this; omega

lemma auxPos1_ne_auxPos2 : auxPos1 ≠ auxPos2 := by decide

/-- Equivalence identifying `HIdx m = (Fin 12 → Tag m) × Tag m` with `Fin 26 → Fin m`. -/
def hIdxEquivPos (m : ℕ) : HIdx m ≃ PosVec m where
  toFun h p :=
    if hp : p.val < 24 then
      let a : Fin 12 := ⟨p.val / 2, by omega⟩
      if p.val % 2 = 0 then (h.1 a).1 else (h.1 a).2
    else if p.val = 24 then h.2.1
    else h.2.2
  invFun f :=
    (fun a : Fin 12 ↦ (f (slotPos1 a), f (slotPos2 a)), (f auxPos1, f auxPos2))
  left_inv h := by
    rcases h with ⟨s, t⟩
    refine Prod.ext (funext fun a ↦ Prod.ext ?_ ?_) (Prod.ext rfl rfl)
    · have h1 : 2 * a.val < 24 := by omega
      have h2 : (2 * a.val) % 2 = 0 := by omega
      have h3 : (⟨(2 * a.val) / 2, by omega⟩ : Fin 12) = a := Fin.ext (by change 2 * a.val / 2 = a.val; omega)
      simp only [slotPos1, h1, ↓reduceDIte, h2, ↓reduceIte, h3]
    · have h1 : 2 * a.val + 1 < 24 := by omega
      have h2 : (2 * a.val + 1) % 2 ≠ 0 := by omega
      have h3 : (⟨(2 * a.val + 1) / 2, by omega⟩ : Fin 12) = a := Fin.ext (by change (2 * a.val + 1) / 2 = a.val; omega)
      simp only [slotPos2, h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  right_inv f := by
    funext p
    by_cases hp : p.val < 24
    · by_cases hmod : p.val % 2 = 0
      · have hslot : slotPos1 ⟨p.val / 2, by omega⟩ = p := Fin.ext (by simp [slotPos1]; omega)
        simp [hp, hmod, hslot]
      · have hslot : slotPos2 ⟨p.val / 2, by omega⟩ = p := Fin.ext (by simp [slotPos2]; omega)
        simp [hp, hmod, hslot]
    · by_cases h24 : p.val = 24
      · have hp' : p = auxPos1 := Fin.ext h24
        subst hp'; rfl
      · have hp' : p = auxPos2 := Fin.ext (by simp only [auxPos2]; omega)
        subst hp'; rfl

/-- The zero position vector `fun _ ↦ 0` when `0 < m`. -/
def posZero {m : ℕ} (hm : 0 < m) : PosVec m := fun _ ↦ ⟨0, hm⟩

/-- Matrices on `PosVec m = (Fin 26 → Fin m)`. -/
abbrev PosMat (k : Type u) (m : ℕ) : Type u := Matrix (PosVec m) (PosVec m) k

/-- Matrices on `HIdx m`. -/
abbrev HMat (k : Type u) (m : ℕ) : Type u := Matrix (HIdx m) (HIdx m) k

/-- Ring isomorphism identifying `PosMat k m` with `HMat k m` via `hIdxEquivPos`. -/
def posMatEquivHMat (k : Type u) [Semiring k] (m : ℕ) : PosMat k m ≃+* HMat k m :=
  Matrix.reindexRingEquiv k (hIdxEquivPos m).symm

/-! ## Section 2: Quiver `C`, paths, free path algebra `PathPoly`, step intervals, and word laws -/

/-- Arrows of the finite directed 17-vertex quiver `C`:
all `K`-arrows between strictly increasing levels, plus step arrows `a → a + 1` indexed by `Tag m`. -/
inductive CArrow (m : ℕ) (v w : Vertex) : Type
  | kUnit (hvw : level v < level w) (e : KUnit m v w) : CArrow m v w
  | step (a : Fin 12) (y : Tag m) (hv : v = .line a.castSucc) (hw : w = .line a.succ) : CArrow m v w
  deriving DecidableEq

lemma CArrow.src_lt_tgt {m : ℕ} {v w : Vertex} (α : CArrow m v w) : v < w := by
  cases α with
  | kUnit hvw _ => exact Vertex.level_lt_imp_lt hvw
  | step a _ hv hw =>
    subst hv; subst hw
    show (Vertex.idx (.line a.castSucc)).val < (Vertex.idx (.line a.succ)).val
    simp [Vertex.idx, Vertex.toFin]

instance instFintypeKUnit (m : ℕ) (v w : Vertex) : Fintype (KUnit m v w) :=
  Fintype.ofEquiv (Σ i : Vertex, CoordIdx m v i × CoordIdx m w i)
    { toFun := fun ⟨i, α, β⟩ ↦ ⟨i, α, β⟩
      invFun := fun ⟨i, α, β⟩ ↦ ⟨i, α, β⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Equivalence classifying `CArrow m v w` into `K`-arrows and step arrows. -/
def cArrowEquiv (m : ℕ) (v w : Vertex) :
    CArrow m v w ≃
      (PLift (level v < level w) × KUnit m v w) ⊕
      (Σ a : Fin 12, PLift (v = .line a.castSucc ∧ w = .line a.succ) × Tag m) where
  toFun
    | .kUnit hvw e => Sum.inl (⟨hvw⟩, e)
    | .step a y hv hw => Sum.inr ⟨a, ⟨⟨hv, hw⟩⟩, y⟩
  invFun
    | Sum.inl (⟨hvw⟩, e) => .kUnit hvw e
    | Sum.inr ⟨a, ⟨⟨hv, hw⟩⟩, y⟩ => .step a y hv hw
  left_inv
    | .kUnit _ _ => rfl
    | .step _ _ _ _ => rfl
  right_inv
    | Sum.inl (⟨_⟩, _) => rfl
    | Sum.inr ⟨_, ⟨⟨_, _⟩⟩, _⟩ => rfl

instance instFintypeCArrow (m : ℕ) (v w : Vertex) : Fintype (CArrow m v w) := by
  classical
  exact Fintype.ofEquiv _ (cArrowEquiv m v w).symm

/-- Paths in the quiver `C` in composition order (`cons α p` represents `α ∘ p`). -/
inductive CPath (m : ℕ) (u : Vertex) : Vertex → Type
  | nil : CPath m u u
  | cons {v w : Vertex} (α : CArrow m v w) (p : CPath m u v) : CPath m u w

def decEqCPath (m : ℕ) (u : Vertex) : ∀ {w : Vertex} (p q : CPath m u w), Decidable (p = q)
  | _, .nil, .nil => isTrue rfl
  | _, .nil, .cons _ _ => isFalse fun h ↦ by cases h
  | _, .cons _ _, .nil => isFalse fun h ↦ by cases h
  | _, .cons (v := v₁) α p, .cons (v := v₂) β q =>
    if hv : v₁ = v₂ then by
      subst hv
      cases decEq α β with
      | isFalse hα => exact isFalse fun h ↦ by cases h; exact hα rfl
      | isTrue hα =>
        subst hα
        cases decEqCPath m u p q with
        | isFalse hp => exact isFalse fun h ↦ by cases h; exact hp rfl
        | isTrue hp => subst hp; exact isTrue rfl
    else isFalse fun h ↦ by cases h; exact hv rfl

instance instDecidableEqCPath (m : ℕ) (u w : Vertex) : DecidableEq (CPath m u w) :=
  decEqCPath m u

namespace CPath

/-- Single-arrow path. -/
def single {m : ℕ} {v w : Vertex} (α : CArrow m v w) : CPath m v w :=
  .cons α .nil

/-- Composition of paths (`comp q p` is `q ∘ p`). -/
def comp {m : ℕ} {u v w : Vertex} : CPath m v w → CPath m u v → CPath m u w
  | .nil, p => p
  | .cons α q, p => .cons α (comp q p)

@[simp]
lemma nil_comp {m : ℕ} {u v : Vertex} (p : CPath m u v) : comp .nil p = p := rfl

@[simp]
lemma comp_nil {m : ℕ} {u v : Vertex} (p : CPath m u v) : comp p .nil = p := by
  induction p with
  | nil => rfl
  | cons α q ih => simp [comp, ih]

lemma comp_assoc {m : ℕ} {u v w z : Vertex}
    (r : CPath m w z) (q : CPath m v w) (p : CPath m u v) :
    comp (comp r q) p = comp r (comp q p) := by
  induction r with
  | nil => rfl
  | cons α r' ih => simp [comp, ih]

lemma src_le_tgt {m : ℕ} {u w : Vertex} (p : CPath m u w) : u ≤ w := by
  induction p with
  | nil => exact le_rfl
  | cons α _ ih => exact le_trans ih (le_of_lt α.src_lt_tgt)

end CPath

/-- Free path algebra polynomials from `u` to `w` over `k`, i.e., `k`-linear combinations of
paths `CPath m u w`. -/
abbrev PathPoly (k : Type u) [Field k] (m : ℕ) (u w : Vertex) : Type u :=
  CPath m u w →₀ k

namespace PathPoly

noncomputable section

variable {k : Type u} [Field k] {m : ℕ}

/-- Identity path polynomial `1_v` at vertex `v`. -/
def one (v : Vertex) : PathPoly k m v v :=
  Finsupp.single .nil 1

/-- Basis polynomial of a single path. -/
def ofPath {u w : Vertex} (p : CPath m u w) : PathPoly k m u w :=
  Finsupp.single p 1

/-- Basis polynomial of a single arrow. -/
def ofArrow {v w : Vertex} (α : CArrow m v w) : PathPoly k m v w :=
  ofPath (.single α)

/-- Bilinear composition of path polynomials in composition order (`comp Q P` is `Q ∘ P`). -/
def comp {u v w : Vertex} (Q : PathPoly k m v w) (P : PathPoly k m u v) : PathPoly k m u w :=
  Q.sum fun q c₂ ↦ P.sum fun p c₁ ↦ Finsupp.single (q.comp p) (c₂ * c₁)

@[simp]
lemma comp_zero {u v w : Vertex} (Q : PathPoly k m v w) :
    comp Q (0 : PathPoly k m u v) = 0 := by
  simp [comp]

@[simp]
lemma zero_comp {u v w : Vertex} (P : PathPoly k m u v) :
    comp (0 : PathPoly k m v w) P = 0 := by
  simp [comp]

lemma comp_single {u v w : Vertex} (q : CPath m v w) (c₂ : k) (p : CPath m u v) (c₁ : k) :
    comp (Finsupp.single q c₂) (Finsupp.single p c₁) =
      Finsupp.single (q.comp p) (c₂ * c₁) := by
  unfold comp
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

lemma comp_add {u v w : Vertex} (Q : PathPoly k m v w) (P₁ P₂ : PathPoly k m u v) :
    comp Q (P₁ + P₂) = comp Q P₁ + comp Q P₂ := by
  unfold comp
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])]

lemma add_comp {u v w : Vertex} (Q₁ Q₂ : PathPoly k m v w) (P : PathPoly k m u v) :
    comp (Q₁ + Q₂) P = comp Q₁ P + comp Q₂ P := by
  unfold comp
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun q a b ↦ by
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [add_mul, Finsupp.single_add])]

lemma comp_sub {u v w : Vertex} (Q : PathPoly k m v w) (P₁ P₂ : PathPoly k m u v) :
    comp Q (P₁ - P₂) = comp Q P₁ - comp Q P₂ := by
  have h := comp_add Q (P₁ - P₂) P₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma sub_comp {u v w : Vertex} (Q₁ Q₂ : PathPoly k m v w) (P : PathPoly k m u v) :
    comp (Q₁ - Q₂) P = comp Q₁ P - comp Q₂ P := by
  have h := add_comp (Q₁ - Q₂) Q₂ P
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma comp_smul {u v w : Vertex} (Q : PathPoly k m v w) (c : k) (P : PathPoly k m u v) :
    comp Q (c • P) = c • comp Q P := by
  unfold comp
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm]

lemma smul_comp {u v w : Vertex} (c : k) (Q : PathPoly k m v w) (P : PathPoly k m u v) :
    comp (c • Q) P = c • comp Q P := by
  unfold comp
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

lemma comp_sum {ι : Type*} (s : Finset ι) {u v w : Vertex}
    (Q : PathPoly k m v w) (f : ι → PathPoly k m u v) :
    comp Q (∑ i ∈ s, f i) = ∑ i ∈ s, comp Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, comp_add, ih]

lemma sum_comp {ι : Type*} (s : Finset ι) {u v w : Vertex}
    (f : ι → PathPoly k m v w) (P : PathPoly k m u v) :
    comp (∑ i ∈ s, f i) P = ∑ i ∈ s, comp (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_comp, ih]

@[simp]
lemma one_comp {u v : Vertex} (P : PathPoly k m u v) :
    comp (one v) P = P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [comp_add, hf, hg]
  | single p c => rw [one, comp_single, CPath.nil_comp, one_mul]

@[simp]
lemma comp_one {u v : Vertex} (P : PathPoly k m u v) :
    comp P (one u) = P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_comp, hf, hg]
  | single p c => rw [one, comp_single, CPath.comp_nil, mul_one]

lemma comp_assoc {u v w z : Vertex}
    (R : PathPoly k m w z) (Q : PathPoly k m v w) (P : PathPoly k m u v) :
    comp (comp R Q) P = comp R (comp Q P) := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => simp [add_comp, h₁, h₂]
  | single r c₃ =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ => simp [comp_add, add_comp, h₁, h₂]
    | single q c₂ =>
      induction P using Finsupp.induction_linear with
      | zero => simp
      | add p₁ p₂ h₁ h₂ => simp [comp_add, h₁, h₂]
      | single p c₁ =>
        simp [comp_single, CPath.comp_assoc, mul_assoc]

lemma ofPath_comp {u v w : Vertex} (q : CPath m v w) (p : CPath m u v) :
    comp (ofPath (k := k) q) (ofPath p) = ofPath (q.comp p) := by
  simp [ofPath, comp_single]

end

end PathPoly

/-- Matrix of path polynomials between coordinate spaces `CoordIdx m v` and `CoordIdx m w`. -/
abbrev PathMat (k : Type u) [Field k] (m : ℕ) (v w : Vertex) : Type u :=
  ∀ (i j : Vertex), CoordIdx m v i → CoordIdx m w j → PathPoly k m i j

namespace PathMat

noncomputable section

variable {k : Type u} [Field k] {m : ℕ}

/-- Identity matrix of path polynomials at vertex `v`. -/
def id (v : Vertex) : PathMat k m v v :=
  fun i j α β ↦
    if h : i = j then
      if (h ▸ α) = β then h ▸ PathPoly.one i else 0
    else 0

/-- Matrix multiplication of path-polynomial matrices (`mul B A` represents `B ∘ A`). -/
def mul {u v w : Vertex} (B : PathMat k m v w) (A : PathMat k m u v) : PathMat k m u w :=
  fun i l α γ ↦
    ∑ j : Vertex, ∑ β : CoordIdx m v j, PathPoly.comp (B j l β γ) (A i j α β)

lemma id_mul {u v : Vertex} (A : PathMat k m u v) : mul (id v) A = A := by
  funext i l α γ
  simp only [mul]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single γ]
    · simp [id]
    · intro β _ hβ; simp [id, hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    apply Finset.sum_eq_zero; intro β _
    simp [id, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_id {u v : Vertex} (A : PathMat k m u v) : mul A (id u) = A := by
  funext i l α γ
  simp only [mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single α]
    · simp [id]
    · intro β _ hβ; simp [id, Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    apply Finset.sum_eq_zero; intro β _
    simp [id, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_assoc {u v w z : Vertex}
    (C : PathMat k m w z) (B : PathMat k m v w) (A : PathMat k m u v) :
    mul (mul C B) A = mul C (mul B A) := by
  funext i l α δ
  simp only [mul]
  simp_rw [PathPoly.sum_comp, PathPoly.comp_sum, PathPoly.comp_assoc]
  have h1 : ∀ j₂ : Vertex, ∀ β₂ : CoordIdx m w j₂,
      (∑ j₁ : Vertex, ∑ β₁ : CoordIdx m v j₁,
        PathPoly.comp (C j₂ l β₂ δ) (PathPoly.comp (B j₁ j₂ β₁ β₂) (A i j₁ α β₁))) =
      ∑ y : Σ j₁ : Vertex, CoordIdx m v j₁,
        PathPoly.comp (C j₂ l β₂ δ) (PathPoly.comp (B y.1 j₂ y.2 β₂) (A i y.1 α y.2)) :=
    fun j₂ β₂ ↦ (Fintype.sum_sigma (fun y : Σ j₁ : Vertex, CoordIdx m v j₁ ↦
      PathPoly.comp (C j₂ l β₂ δ) (PathPoly.comp (B y.1 j₂ y.2 β₂) (A i y.1 α y.2)))).symm
  have h2 : ∀ j₁ : Vertex, ∀ β₁ : CoordIdx m v j₁,
      (∑ j₂ : Vertex, ∑ β₂ : CoordIdx m w j₂,
        PathPoly.comp (C j₂ l β₂ δ) (PathPoly.comp (B j₁ j₂ β₁ β₂) (A i j₁ α β₁))) =
      ∑ x : Σ j₂ : Vertex, CoordIdx m w j₂,
        PathPoly.comp (C x.1 l x.2 δ) (PathPoly.comp (B j₁ x.1 β₁ x.2) (A i j₁ α β₁)) :=
    fun j₁ β₁ ↦ (Fintype.sum_sigma (fun x : Σ j₂ : Vertex, CoordIdx m w j₂ ↦
      PathPoly.comp (C x.1 l x.2 δ) (PathPoly.comp (B j₁ x.1 β₁ x.2) (A i j₁ α β₁)))).symm
  have hL :
      (∑ j₂ : Vertex, ∑ β₂ : CoordIdx m w j₂, ∑ j₁ : Vertex, ∑ β₁ : CoordIdx m v j₁,
        PathPoly.comp (C j₂ l β₂ δ) (PathPoly.comp (B j₁ j₂ β₁ β₂) (A i j₁ α β₁))) =
      ∑ x : Σ j₂ : Vertex, CoordIdx m w j₂, ∑ y : Σ j₁ : Vertex, CoordIdx m v j₁,
        PathPoly.comp (C x.1 l x.2 δ) (PathPoly.comp (B y.1 x.1 y.2 x.2) (A i y.1 α y.2)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ h1 j₂ β₂
  have hR :
      (∑ j₁ : Vertex, ∑ β₁ : CoordIdx m v j₁, ∑ j₂ : Vertex, ∑ β₂ : CoordIdx m w j₂,
        PathPoly.comp (C j₂ l β₂ δ) (PathPoly.comp (B j₁ j₂ β₁ β₂) (A i j₁ α β₁))) =
      ∑ y : Σ j₁ : Vertex, CoordIdx m v j₁, ∑ x : Σ j₂ : Vertex, CoordIdx m w j₂,
        PathPoly.comp (C x.1 l x.2 δ) (PathPoly.comp (B y.1 x.1 y.2 x.2) (A i y.1 α y.2)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ h2 j₁ β₁
  rw [hL, hR, Finset.sum_comm]

lemma mul_add {u v w : Vertex} (B : PathMat k m v w) (A₁ A₂ : PathMat k m u v) :
    mul B (A₁ + A₂) = mul B A₁ + mul B A₂ := by
  funext i l α γ
  simp only [mul, Pi.add_apply, PathPoly.comp_add, Finset.sum_add_distrib]

lemma add_mul {u v w : Vertex} (B₁ B₂ : PathMat k m v w) (A : PathMat k m u v) :
    mul (B₁ + B₂) A = mul B₁ A + mul B₂ A := by
  funext i l α γ
  simp only [mul, Pi.add_apply, PathPoly.add_comp, Finset.sum_add_distrib]

lemma mul_smul {u v w : Vertex} (B : PathMat k m v w) (c : k) (A : PathMat k m u v) :
    mul B (c • A) = c • mul B A := by
  funext i l α γ
  simp only [mul, Pi.smul_apply, PathPoly.comp_smul, Finset.smul_sum]

lemma smul_mul {u v w : Vertex} (c : k) (B : PathMat k m v w) (A : PathMat k m u v) :
    mul (c • B) A = c • mul B A := by
  funext i l α γ
  simp only [mul, Pi.smul_apply, PathPoly.smul_comp, Finset.smul_sum]

@[simp]
lemma mul_zero {u v w : Vertex} (B : PathMat k m v w) :
    mul B (0 : PathMat k m u v) = 0 := by
  funext i l α γ; simp [mul]

@[simp]
lemma zero_mul {u v w : Vertex} (A : PathMat k m u v) :
    mul (0 : PathMat k m v w) A = 0 := by
  funext i l α γ; simp [mul]

lemma mul_sum {ι : Type*} (s : Finset ι) {u v w : Vertex}
    (B : PathMat k m v w) (f : ι → PathMat k m u v) :
    mul B (∑ i ∈ s, f i) = ∑ i ∈ s, mul B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mul_add, ih]

lemma sum_mul {ι : Type*} (s : Finset ι) {u v w : Vertex}
    (f : ι → PathMat k m v w) (A : PathMat k m u v) :
    mul (∑ i ∈ s, f i) A = ∑ i ∈ s, mul (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_mul, ih]

end

end PathMat

/-! ### Step intervals and word laws -/

/-- A nonempty interval of consecutive steps `[start, start + len)` on the 12-step line. -/
structure StepInterval : Type where
  start : Fin 12
  len : ℕ
  hpos : 1 ≤ len
  hbound : start.val + len ≤ 12
  deriving DecidableEq

namespace StepInterval

def equivSub : StepInterval ≃ { p : Fin 12 × Fin 13 // 1 ≤ p.2.val ∧ p.1.val + p.2.val ≤ 12 } where
  toFun J := ⟨(J.start, ⟨J.len, by have := J.hbound; omega⟩), J.hpos, J.hbound⟩
  invFun p := ⟨p.1.1, p.1.2.val, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype StepInterval := Fintype.ofEquiv _ equivSub.symm

/-- Starting line vertex `line start` of `J`. -/
def src (J : StepInterval) : Vertex := .line ⟨J.start.val, by omega⟩

/-- Ending line vertex `line (start + len)` of `J`. -/
def tgt (J : StepInterval) : Vertex := .line ⟨J.start.val + J.len, by have := J.hbound; omega⟩

/-- Singleton step interval `{a}`. -/
def singleton (a : Fin 12) : StepInterval := ⟨a, 1, le_rfl, by omega⟩

/-- Subinterval predicate `I ⊆ J`. -/
def isSubinterval (I J : StepInterval) : Bool :=
  decide (J.start.val ≤ I.start.val ∧ I.start.val + I.len ≤ J.start.val + J.len)

/-- Disjointness predicate `I ∩ J = ∅`. -/
def isDisjoint (I J : StepInterval) : Bool :=
  decide (I.start.val + I.len ≤ J.start.val ∨ J.start.val + J.len ≤ I.start.val)

/-- Whether active slot `a : Fin 12` belongs to `J`. -/
def hasSlot (J : StepInterval) (a : Fin 12) : Bool :=
  decide (J.start.val ≤ a.val ∧ a.val < J.start.val + J.len)

/-- Active tensor positions `2 * start, …, 2 * (start + len) - 1` of `J`. -/
def activePos (J : StepInterval) : Finset (Fin 26) :=
  Finset.univ.filter (fun p : Fin 26 ↦ 2 * J.start.val ≤ p.val ∧ p.val < 2 * (J.start.val + J.len))

/-- Path along step interval `[s, s + len)` with chronological tag word `w : Fin len → Tag m`
(`w 0` on step `s`, …, `w (len - 1)` on step `s + len - 1`). -/
def wordPathAux {m : ℕ} (s : ℕ) : (len : ℕ) → (h : s + len ≤ 12) → (Fin len → Tag m) →
    CPath m (.line ⟨s, by omega⟩) (.line ⟨s + len, by omega⟩)
  | 0, _, _ => .nil
  | len + 1, h, w =>
      let prev := wordPathAux s len (by omega) (fun i ↦ w i.castSucc)
      let a : Fin 12 := ⟨s + len, by omega⟩
      .cons (.step a (w ⟨len, by omega⟩) rfl rfl) prev

/-- Chronological word path on a `StepInterval`. -/
def wordPath {m : ℕ} (J : StepInterval) (w : Fin J.len → Tag m) : CPath m J.src J.tgt :=
  wordPathAux J.start.val J.len J.hbound w

end StepInterval

/-- Short intervals (`len = 2`). -/
abbrev ShortInterval : Type := { J : StepInterval // J.len = 2 }

/-- Long intervals (`len = 6`). -/
abbrev LongInterval : Type := { J : StepInterval // J.len = 6 }

/-- Line intervals (`len = 2` or `len = 6`). -/
abbrev LineInterval : Type := { J : StepInterval // J.len = 2 ∨ J.len = 6 }

/-- Multi-step intervals (`2 ≤ len`). -/
abbrev MultiInterval : Type := { J : StepInterval // 2 ≤ J.len }

/-- Signed coefficient in `{0, 1, -1}` for short and long line laws. -/
inductive SignedCoeff : Type
  | zero
  | pos
  | neg
  deriving DecidableEq, Repr

namespace SignedCoeff

def toField (k : Type u) [Ring k] : SignedCoeff → k
  | .zero => 0
  | .pos => 1
  | .neg => -1

def act {M : Type*} [AddCommGroup M] : SignedCoeff → M → M
  | .zero, _ => 0
  | .pos, x => x
  | .neg, x => -x

def isPos : SignedCoeff → Bool
  | .pos => true
  | _ => false

def isNeg : SignedCoeff → Bool
  | .neg => true
  | _ => false

lemma act_eq_smul {k : Type u} [Ring k] {M : Type*} [AddCommGroup M] [Module k M]
    (c : SignedCoeff) (x : M) : c.act x = c.toField k • x := by
  cases c <;> simp [act, toField]

lemma mask_diff (k : Type u) [Ring k] (c : SignedCoeff) :
    (if c.isPos then (1 : k) else 0) - (if c.isNeg then 1 else 0) = c.toField k := by
  cases c <;> simp [isPos, isNeg, toField]

end SignedCoeff

/-- A word law of length `len` over `Tag m` with coefficients in `{0, 1, -1}`. -/
abbrev WordLaw (len m : ℕ) : Type := (Fin len → Tag m) → SignedCoeff

/-- Pad a composition-order list of tags `[c_0, …, c_{r-1}]` (`c_0` outermost/latest,
`c_{r-1}` innermost/earliest) on the right with `u = tagZero hm` to chronological word
of length `len`. -/
def padRightWord {m : ℕ} (hm : 0 < m) (len : ℕ) (letters : List (Tag m)) : Fin len → Tag m :=
  fun i ↦ letters.getD (len - 1 - i.val) (tagZero hm)

lemma padRightWord_apply_of_lt {m : ℕ} (hm : 0 < m) (len : ℕ) (letters : List (Tag m))
    (i : Fin len) (h : len - 1 - i.val < letters.length) :
    padRightWord hm len letters i = letters[len - 1 - i.val] := by
  simp [padRightWord, List.getD_eq_getElem?_getD, h]

lemma padRightWord_apply_of_ge {m : ℕ} (hm : 0 < m) (len : ℕ) (letters : List (Tag m))
    (i : Fin len) (h : letters.length ≤ len - 1 - i.val) :
    padRightWord hm len letters i = tagZero hm := by
  simp [padRightWord, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Evaluate a chronological word `w : Fin len → Tag m` in a monoid `M` (composition order:
`f (w (len - 1)) * ⋯ * f (w 0)`). -/
def evalWordMonoid {M : Type*} [Monoid M] {m : ℕ} (f : Tag m → M) :
    ∀ {len : ℕ}, (Fin len → Tag m) → M
  | 0, _ => 1
  | _ + 1, w => f (w ⟨_, Nat.lt_succ_self _⟩) * evalWordMonoid f (fun i ↦ w i.castSucc)

lemma evalWordMonoid_padRight {M : Type*} [Monoid M] {m : ℕ} (hm : 0 < m)
    (f : Tag m → M) (hu : f (tagZero hm) = 1) :
    ∀ (len : ℕ) (letters : List (Tag m)), letters.length ≤ len →
      evalWordMonoid f (padRightWord hm len letters) = (letters.map f).prod
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | len + 1, [], _ => by
    rw [evalWordMonoid]
    have h0 : padRightWord hm (len + 1) [] ⟨len, Nat.lt_succ_self _⟩ = tagZero hm := rfl
    rw [h0, hu, one_mul]
    have hprev : (fun i : Fin len ↦ padRightWord hm (len + 1) [] i.castSucc) =
        padRightWord hm len [] := by
      funext i; rfl
    rw [hprev, evalWordMonoid_padRight hm f hu len [] (Nat.zero_le _)]
  | len + 1, a :: rest, h => by
    rw [evalWordMonoid]
    have h0 : padRightWord hm (len + 1) (a :: rest) ⟨len, Nat.lt_succ_self _⟩ = a := by
      simp [padRightWord]
    rw [h0]
    have hprev : (fun i : Fin len ↦ padRightWord hm (len + 1) (a :: rest) i.castSucc) =
        padRightWord hm len rest := by
      funext i
      simp only [padRightWord, Fin.val_castSucc]
      have hsub : len + 1 - 1 - i.val = (len - 1 - i.val) + 1 := by omega
      rw [hsub]
      rfl
    rw [hprev, evalWordMonoid_padRight hm f hu len rest (by simp at h; omega)]
    simp

namespace WordLaw

/-- Evaluate a `WordLaw` in any `AddCommGroup` given a word evaluator `evalW`. -/
def eval {M : Type*} [AddCommGroup M] {len m : ℕ}
    (L : WordLaw len m) (evalW : (Fin len → Tag m) → M) : M :=
  ∑ w : Fin len → Tag m, (L w).act (evalW w)

lemma eval_eq_smul {k : Type u} [Ring k] {M : Type*} [AddCommGroup M] [Module k M] {len m : ℕ}
    (L : WordLaw len m) (evalW : (Fin len → Tag m) → M) :
    L.eval evalW = ∑ w : Fin len → Tag m, (L w).toField k • evalW w := by
  unfold eval
  refine Finset.sum_congr rfl fun w _ ↦ SignedCoeff.act_eq_smul (k := k) _ _

/-- `+ w₀`. -/
def singlePos {len m : ℕ} (w₀ : Fin len → Tag m) : WordLaw len m :=
  fun w ↦ if w = w₀ then .pos else .zero

/-- `+ w₁ - w₂`. -/
def sub {len m : ℕ} (w₁ w₂ : Fin len → Tag m) : WordLaw len m :=
  fun w ↦ if w = w₁ then .pos else if w = w₂ then .neg else .zero

/-- `+ w₀ - ∑_{a, p a} f a`. -/
noncomputable def subPred {len m : ℕ} (w₀ : Fin len → Tag m) {α : Type*} [Fintype α]
    (p : α → Bool) (f : α → (Fin len → Tag m)) : WordLaw len m := by
  classical
  exact fun w ↦ if w = w₀ then .pos else if ∃ a : α, p a = true ∧ f a = w then .neg else .zero

/-- `+ w₀ - ∑_a f a`. -/
noncomputable def subSum {len m : ℕ} (w₀ : Fin len → Tag m) {α : Type*} [Fintype α]
    (f : α → (Fin len → Tag m)) : WordLaw len m :=
  subPred w₀ (fun _ ↦ true) f

/-- `+ w₀ - w₁ - w₂`. -/
def subTwo {len m : ℕ} (w₀ w₁ w₂ : Fin len → Tag m) : WordLaw len m :=
  fun w ↦ if w = w₀ then .pos else if w = w₁ ∨ w = w₂ then .neg else .zero

/-- `+ w₀ - w₁ - w₂ + w₃`. -/
def subTwoAddOne {len m : ℕ} (w₀ w₁ w₂ w₃ : Fin len → Tag m) : WordLaw len m :=
  fun w ↦ if w = w₀ ∨ w = w₃ then .pos else if w = w₁ ∨ w = w₂ then .neg else .zero

lemma eval_singlePos {M : Type*} [AddCommGroup M]
    {len m : ℕ} (w₀ : Fin len → Tag m) (evalW : (Fin len → Tag m) → M) :
    (singlePos w₀).eval evalW = evalW w₀ := by
  unfold eval singlePos
  rw [Finset.sum_eq_single w₀]
  · simp [SignedCoeff.act]
  · intro w _ hw; simp [hw, SignedCoeff.act]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma eval_sub {M : Type*} [AddCommGroup M]
    {len m : ℕ} {w₁ w₂ : Fin len → Tag m} (hne : w₁ ≠ w₂) (evalW : (Fin len → Tag m) → M) :
    (sub w₁ w₂).eval evalW = evalW w₁ - evalW w₂ := by
  unfold eval sub
  rw [← Finset.sum_subset (s₁ := {w₁, w₂}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne]
    simp [hne.symm, SignedCoeff.act, sub_eq_add_neg]
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [hw.1, hw.2, SignedCoeff.act]

lemma eval_subPred {M : Type*} [AddCommGroup M]
    {len m : ℕ} (w₀ : Fin len → Tag m) {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Bool) (f : α → (Fin len → Tag m))
    (hinj : Function.Injective f) (hne : ∀ a, f a ≠ w₀) (evalW : (Fin len → Tag m) → M) :
    (subPred w₀ p f).eval evalW =
      evalW w₀ - ∑ a : α, if p a then evalW (f a) else 0 := by
  classical
  unfold eval subPred
  let S : Finset (Fin len → Tag m) := (Finset.univ.filter (fun a ↦ p a = true)).image f
  have hw₀S : w₀ ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro a _ hfa; exact hne a hfa
  rw [← Finset.sum_subset (s₁ := insert w₀ S) (Finset.subset_univ _)]
  · rw [Finset.sum_insert hw₀S]
    have h0 : (if w₀ = w₀ then SignedCoeff.pos
        else if ∃ a : α, p a = true ∧ f a = w₀ then SignedCoeff.neg else SignedCoeff.zero).act
        (evalW w₀) = evalW w₀ := by simp [SignedCoeff.act]
    rw [h0]
    have hS :
        ∑ w ∈ S, (if w = w₀ then SignedCoeff.pos
            else if ∃ a : α, p a = true ∧ f a = w then SignedCoeff.neg else SignedCoeff.zero).act
            (evalW w) =
          - ∑ a : α, if p a then evalW (f a) else 0 := by
      rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ hinj h)]
      rw [← Finset.sum_filter (p := fun a ↦ p a = true) (f := fun a ↦ evalW (f a))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hpa : p a = true := (Finset.mem_filter.mp ha).2
      have hne_a : f a ≠ w₀ := hne a
      have hex : ∃ a' : α, p a' = true ∧ f a' = f a := ⟨a, hpa, rfl⟩
      simp [hne_a, hex, SignedCoeff.act]
    rw [hS, sub_eq_add_neg]
  · intro w _ hw
    simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, not_and] at hw
    have hnot : ¬ ∃ a : α, p a = true ∧ f a = w := fun ⟨a, hpa, hfa⟩ ↦ hw.2 a hpa hfa
    simp [hw.1, hnot, SignedCoeff.act]

lemma eval_subSum {M : Type*} [AddCommGroup M]
    {len m : ℕ} (w₀ : Fin len → Tag m) {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → (Fin len → Tag m))
    (hinj : Function.Injective f) (hne : ∀ a, f a ≠ w₀) (evalW : (Fin len → Tag m) → M) :
    (subSum w₀ f).eval evalW = evalW w₀ - ∑ a : α, evalW (f a) := by
  simpa [subSum] using eval_subPred w₀ (fun _ ↦ true) f hinj hne evalW

lemma eval_subTwo {M : Type*} [AddCommGroup M]
    {len m : ℕ} {w₀ w₁ w₂ : Fin len → Tag m} (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂)
    (evalW : (Fin len → Tag m) → M) :
    (subTwo w₀ w₁ w₂).eval evalW = evalW w₀ - evalW w₁ - evalW w₂ := by
  unfold eval subTwo
  rw [← Finset.sum_subset (s₁ := {w₀, w₁, w₂}) (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    simp [h01.symm, h02.symm, SignedCoeff.act, sub_eq_add_neg, add_assoc]
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [hw.1, hw.2.1, hw.2.2, SignedCoeff.act]

lemma eval_subTwoAddOne {M : Type*} [AddCommGroup M]
    {len m : ℕ} {w₀ w₁ w₂ w₃ : Fin len → Tag m}
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (evalW : (Fin len → Tag m) → M) :
    (subTwoAddOne w₀ w₁ w₂ w₃).eval evalW = evalW w₀ - evalW w₁ - evalW w₂ + evalW w₃ := by
  unfold eval subTwoAddOne
  rw [← Finset.sum_subset (s₁ := {w₀, w₁, w₂, w₃}) (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    simp only [true_or, or_true, ↓reduceIte, h01.symm, h13, h02.symm, h23, or_self,
      SignedCoeff.act]
    abel
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, SignedCoeff.act]

end WordLaw

lemma WordLaw.singlePos_ne_zero {len m : ℕ} {w₀ w : Fin len → Tag m}
    (h : WordLaw.singlePos w₀ w ≠ .zero) : w = w₀ := by
  unfold WordLaw.singlePos at h; split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

lemma WordLaw.sub_ne_zero {len m : ℕ} {w₀ w₁ w : Fin len → Tag m}
    (h : WordLaw.sub w₀ w₁ w ≠ .zero) : w = w₀ ∨ w = w₁ := by
  unfold WordLaw.sub at h; split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl h

lemma WordLaw.subSum_ne_zero {ι : Type*} [Fintype ι] {len m : ℕ}
    {w₀ : Fin len → Tag m} {f : ι → Fin len → Tag m} {w : Fin len → Tag m}
    (h : WordLaw.subSum w₀ f w ≠ .zero) : w = w₀ ∨ ∃ i, w = f i := by
  by_cases h1 : w = w₀
  · exact Or.inl h1
  · by_cases h2 : ∃ i, f i = w
    · rcases h2 with ⟨i, hi⟩; exact Or.inr ⟨i, hi.symm⟩
    · exfalso; apply h
      unfold WordLaw.subSum WordLaw.subPred
      simp only [h1, h2, true_and, ↓reduceIte]

end GorensteinSymmetry.Part1
