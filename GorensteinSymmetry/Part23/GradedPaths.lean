module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroAlgebra
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLeftPropertyP
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorFlip
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryIsoDetection
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCohomology
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.LeftModule
public import StacksFrontier.CategoryTheory.Localization.LiftNatTransCommShift
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-! # Free graded path algebras and differentials -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

/-! ### Section 1: Free graded quivers, paths, `PathAlg`, and `FreeGradedQuiverDGA` -/

/-- A finite graded quiver whose generators lie in nonpositive degrees and whose degree-`0` arrows
strictly increase a vertex ordering `ord : V → ℕ`. -/
structure FreeGradedQuiver where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  ord : V → ℕ
  G : Type
  [fintypeG : Fintype G]
  [decEqG : DecidableEq G]
  src : G → V
  tgt : G → V
  deg : G → ℤ
  deg_nonpos : ∀ g, deg g ≤ 0
  directed_zero : ∀ g, deg g = 0 → ord (src g) < ord (tgt g)

attribute [instance] FreeGradedQuiver.fintypeV FreeGradedQuiver.decEqV
  FreeGradedQuiver.fintypeG FreeGradedQuiver.decEqG

/-- Directed paths in a `FreeGradedQuiver`, written in diagrammatic order (left-to-right). -/
inductive GPath (Q : FreeGradedQuiver) : Q.V → Q.V → Type where
  | nil (v : Q.V) : GPath Q v v
  | cons {w : Q.V} (g : Q.G) (p : GPath Q (Q.tgt g) w) : GPath Q (Q.src g) w

namespace GPath

variable {Q : FreeGradedQuiver}

/-- A single-generator path `src g → tgt g`. -/
def single (g : Q.G) : GPath Q (Q.src g) (Q.tgt g) :=
  .cons g (.nil (Q.tgt g))

/-- Concatenation of paths in diagrammatic order: `p` followed by `q`. -/
def append : ∀ {u v w : Q.V}, GPath Q u v → GPath Q v w → GPath Q u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons g p, q => .cons g (append p q)

@[simp] lemma nil_append {u v : Q.V} (p : GPath Q u v) : append (.nil u) p = p := rfl

@[simp] lemma append_nil {u v : Q.V} (p : GPath Q u v) : append p (.nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons g p ih => simp [append, ih]

lemma append_assoc {u v w z : Q.V} (p : GPath Q u v) (q : GPath Q v w) (r : GPath Q w z) :
    append (append p q) r = append p (append q r) := by
  induction p with
  | nil _ => rfl
  | cons g p ih => simp [append, ih]

/-- Total cohomological degree of a path (always `≤ 0`). -/
def deg : ∀ {u v : Q.V}, GPath Q u v → ℤ
  | _, _, .nil _ => 0
  | _, _, .cons g p => Q.deg g + deg p

@[simp] lemma deg_nil (v : Q.V) : (GPath.nil (Q := Q) v).deg = 0 := rfl

@[simp] lemma deg_cons {w : Q.V} (g : Q.G) (p : GPath Q (Q.tgt g) w) :
    (GPath.cons g p).deg = Q.deg g + p.deg := rfl

@[simp] lemma deg_single (g : Q.G) : (GPath.single g).deg = Q.deg g := by
  simp [single]

@[simp] lemma deg_append {u v w : Q.V} (p : GPath Q u v) (q : GPath Q v w) :
    (p.append q).deg = p.deg + q.deg := by
  induction p with
  | nil _ => simp
  | cons g p ih => simp [append, ih, add_assoc]

lemma deg_nonpos {u v : Q.V} (p : GPath Q u v) : p.deg ≤ 0 := by
  induction p with
  | nil _ => exact le_rfl
  | cons g p ih => exact add_nonpos (Q.deg_nonpos g) ih

/-- Nonnegative weight `-deg p` of a path. -/
def weight {u v : Q.V} (p : GPath Q u v) : ℕ := (-p.deg).toNat

lemma neg_deg_eq_weight {u v : Q.V} (p : GPath Q u v) : -p.deg = (p.weight : ℤ) := by
  have h : 0 ≤ -p.deg := neg_nonneg.mpr p.deg_nonpos
  exact (Int.toNat_of_nonneg h).symm

lemma weight_cons {w : Q.V} (g : Q.G) (p : GPath Q (Q.tgt g) w) :
    (GPath.cons g p).weight = (-Q.deg g).toNat + p.weight := by
  have h1 : 0 ≤ -Q.deg g := neg_nonneg.mpr (Q.deg_nonpos g)
  have h2 : 0 ≤ -p.deg := neg_nonneg.mpr p.deg_nonpos
  have h : -(Q.deg g + p.deg) = (-Q.deg g) + (-p.deg) := by ring
  simp only [weight, deg_cons, h]
  exact Int.toNat_add h1 h2

/-- Number of arrows in a path. -/
def length : ∀ {u v : Q.V}, GPath Q u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

/-- Underlying list of generators of a path. -/
def toList : ∀ {u v : Q.V}, GPath Q u v → List Q.G
  | _, _, .nil _ => []
  | _, _, .cons g p => g :: p.toList

@[simp] lemma length_toList {u v : Q.V} (p : GPath Q u v) : p.toList.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [toList, length, ih]

/-- Length bound from directedness of degree-`0` arrows: a path of weight `w` has length at most
`w * (M + 1) + M` where `M = max_v ord v`. -/
lemma length_add_ord_le {u v : Q.V} (p : GPath Q u v) :
    let M := (Finset.univ : Finset Q.V).sup Q.ord
    p.length + Q.ord u ≤ p.weight * (M + 1) + M := by
  intro M
  have hord : ∀ x : Q.V, Q.ord x ≤ M := fun x ↦ Finset.le_sup (f := Q.ord) (Finset.mem_univ x)
  induction p with
  | nil v =>
    simpa [length, weight] using hord v
  | cons g p ih =>
    rw [weight_cons]
    by_cases h0 : Q.deg g = 0
    · have hlt : Q.ord (Q.src g) < Q.ord (Q.tgt g) := Q.directed_zero g h0
      have hwg : (-Q.deg g).toNat = 0 := by simp [h0]
      rw [hwg, zero_add]
      change (p.length + 1) + Q.ord (Q.src g) ≤ p.weight * (M + 1) + M
      omega
    · have hlt : Q.deg g < 0 := lt_of_le_of_ne (Q.deg_nonpos g) h0
      have hwg : 1 ≤ (-Q.deg g).toNat := by omega
      have hsrc : Q.ord (Q.src g) ≤ M := hord (Q.src g)
      have hmul : (p.weight + 1) * (M + 1) ≤ ((-Q.deg g).toNat + p.weight) * (M + 1) :=
        Nat.mul_le_mul_right (M + 1) (by omega)
      change (p.length + 1) + Q.ord (Q.src g) ≤ ((-Q.deg g).toNat + p.weight) * (M + 1) + M
      nlinarith

end GPath

/-- A bundled path word `(src, tgt, path)` in `Q`. -/
structure PathWord (Q : FreeGradedQuiver) where
  src : Q.V
  tgt : Q.V
  path : GPath Q src tgt

namespace PathWord

variable {Q : FreeGradedQuiver}

/-- The trivial word at vertex `v`. -/
def nilWord (v : Q.V) : PathWord Q := ⟨v, v, .nil v⟩

/-- The single-generator word of `g`. -/
def genWord (g : Q.G) : PathWord Q := ⟨Q.src g, Q.tgt g, GPath.single g⟩

/-- Encode a path word by its source vertex and list of generators. -/
def toSrcList (w : PathWord Q) : Q.V × List Q.G := (w.src, w.path.toList)

lemma toSrcList_injective : Function.Injective (toSrcList (Q := Q)) := by
  have haux : ∀ {u₁ v₁ u₂ v₂ : Q.V} (p₁ : GPath Q u₁ v₁) (p₂ : GPath Q u₂ v₂),
      u₁ = u₂ → p₁.toList = p₂.toList → (⟨u₁, v₁, p₁⟩ : PathWord Q) = ⟨u₂, v₂, p₂⟩ := by
    intro u₁ v₁ u₂ v₂ p₁
    induction p₁ generalizing u₂ v₂ with
    | nil u =>
      intro p₂ hu hl
      cases p₂ with
      | nil _ => subst hu; rfl
      | cons _ _ => simp [GPath.toList] at hl
    | @cons w₁ g₁ p₁ ih =>
      intro p₂ _ hl
      cases p₂ with
      | nil _ => simp [GPath.toList] at hl
      | @cons w₂ g₂ p₂ =>
        simp only [GPath.toList, List.cons.injEq] at hl
        rcases hl with ⟨rfl, htail⟩
        have hrec := ih p₂ rfl htail
        cases hrec
        rfl
  rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
  simp only [toSrcList, Prod.mk.injEq] at h
  exact haux p₁ p₂ h.1 h.2

instance : DecidableEq (PathWord Q) :=
  toSrcList_injective.decidableEq

/-- Concatenation of two path words when endpoints match, `none` otherwise. -/
def compOption (w₁ w₂ : PathWord Q) : Option (PathWord Q) :=
  if h : w₁.tgt = w₂.src then
    some ⟨w₁.src, w₂.tgt, w₁.path.append (h ▸ w₂.path)⟩
  else
    none

lemma compOption_eq_some {w₁ w₂ : PathWord Q} (h : w₁.tgt = w₂.src) :
    compOption w₁ w₂ = some ⟨w₁.src, w₂.tgt, w₁.path.append (h ▸ w₂.path)⟩ := by
  simp [compOption, h]

lemma compOption_eq_none {w₁ w₂ : PathWord Q} (h : w₁.tgt ≠ w₂.src) :
    compOption w₁ w₂ = none := by
  simp [compOption, h]

lemma compOption_assoc (w₁ w₂ w₃ : PathWord Q) :
    (compOption w₁ w₂).bind (fun w₁₂ ↦ compOption w₁₂ w₃) =
      (compOption w₂ w₃).bind (fun w₂₃ ↦ compOption w₁ w₂₃) := by
  rcases w₁ with ⟨u₁, v₁, p₁⟩
  rcases w₂ with ⟨u₂, v₂, p₂⟩
  rcases w₃ with ⟨u₃, v₃, p₃⟩
  by_cases h1 : v₁ = u₂ <;> by_cases h2 : v₂ = u₃
  · subst h1; subst h2
    simp [compOption, GPath.append_assoc]
  · subst h1
    simp [compOption, h2]
  · subst h2
    simp [compOption, h1]
  · simp [compOption, h1, h2]

lemma compOption_deg {w₁ w₂ w : PathWord Q} (h : compOption w₁ w₂ = some w) :
    w.path.deg = w₁.path.deg + w₂.path.deg := by
  rcases w₁ with ⟨u₁, v₁, p₁⟩
  rcases w₂ with ⟨u₂, v₂, p₂⟩
  by_cases he : v₁ = u₂
  · subst he
    simp only [compOption, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact GPath.deg_append p₁ p₂
  · simp [compOption, he] at h

/-- **Degreewise finiteness:** for every integer `n`, there are only finitely many path words of
degree `n`. -/
theorem finite_words_of_deg (Q : FreeGradedQuiver) (n : ℤ) :
    Finite { w : PathWord Q // w.path.deg = n } := by
  let M := (Finset.univ : Finset Q.V).sup Q.ord
  let B := (-n).toNat * (M + 1) + M
  let encode : { w : PathWord Q // w.path.deg = n } →
      Q.V × (Σ m : Fin (B + 1), Fin m.val → Q.G) := fun ⟨w, hw⟩ ↦
    have hlen : w.path.toList.length < B + 1 := by
      have h1 : w.path.length + Q.ord w.src ≤ w.path.weight * (M + 1) + M :=
        w.path.length_add_ord_le
      have h2 : w.path.weight = (-n).toNat := by simp [GPath.weight, hw]
      rw [h2] at h1
      rw [GPath.length_toList]
      omega
    (w.src, ⟨⟨w.path.toList.length, hlen⟩, fun i ↦ w.path.toList[i.val]'i.isLt⟩)
  refine Finite.of_injective encode ?_
  rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
  simp only [encode, Prod.mk.injEq, Sigma.mk.inj_iff, Fin.mk.injEq] at h
  rcases h with ⟨hsrc, hlen, hfun⟩
  apply Subtype.ext
  apply toSrcList_injective
  refine Prod.ext hsrc ?_
  refine List.ext_getElem hlen fun i h₁ h₂ ↦ ?_
  have hfun' : (fun j : Fin w₁.path.toList.length ↦ w₁.path.toList[j.val]'j.isLt) ≍
      (fun j : Fin w₂.path.toList.length ↦ w₂.path.toList[j.val]'j.isLt) := hfun
  have hget : ∀ {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Q.G) (f₂ : Fin n₂ → Q.G) (hl : n₁ = n₂),
      f₁ ≍ f₂ → ∀ (i : ℕ) (h₁ : i < n₁) (h₂ : i < n₂), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩ := by
    intro n₁ n₂ f₁ f₂ hl hf i h₁ h₂
    subst hl
    exact congrFun (eq_of_heq hf) ⟨i, h₁⟩
  exact hget _ _ hlen hfun' i h₁ h₂

end PathWord

/-- The path `k`-algebra of a `FreeGradedQuiver`, with diagrammatic multiplication. -/
def PathAlg (k : Type u) [Field k] (Q : FreeGradedQuiver) : Type u :=
  PathWord Q →₀ k

namespace PathAlg

variable {k : Type u} [Field k] {Q : FreeGradedQuiver}

instance : AddCommGroup (PathAlg k Q) := inferInstanceAs (AddCommGroup (PathWord Q →₀ k))
instance : Module k (PathAlg k Q) := inferInstanceAs (Module k (PathWord Q →₀ k))

/-- View an element of `PathAlg k Q` as a `Finsupp (PathWord Q) k`. -/
def toFinsupp (x : PathAlg k Q) : PathWord Q →₀ k := x

/-- View a `Finsupp (PathWord Q) k` as an element of `PathAlg k Q`. -/
def ofFinsupp (x : PathWord Q →₀ k) : PathAlg k Q := x

/-- Coefficient of a path word in an element of `PathAlg k Q`. -/
def coeff (x : PathAlg k Q) (w : PathWord Q) : k := x.toFinsupp w

/-- Single-word element `c • w` in `PathAlg k Q`. -/
def single (w : PathWord Q) (c : k) : PathAlg k Q := ofFinsupp (Finsupp.single w c)

@[ext] lemma ext {x y : PathAlg k Q} (h : ∀ w, x.coeff w = y.coeff w) : x = y :=
  Finsupp.ext h

@[simp] lemma coeff_zero (w : PathWord Q) : (0 : PathAlg k Q).coeff w = 0 := rfl
@[simp] lemma coeff_add (x y : PathAlg k Q) (w : PathWord Q) :
    (x + y).coeff w = x.coeff w + y.coeff w := rfl
@[simp] lemma coeff_smul (c : k) (x : PathAlg k Q) (w : PathWord Q) :
    (c • x).coeff w = c * x.coeff w := rfl
@[simp] lemma coeff_single_self (w : PathWord Q) (c : k) :
    (single w c).coeff w = c := Finsupp.single_eq_same
lemma coeff_single_of_ne {w w' : PathWord Q} (h : w ≠ w') (c : k) :
    (single w c).coeff w' = 0 := Finsupp.single_eq_of_ne h.symm
@[simp] lemma single_zero (w : PathWord Q) : single (k := k) w 0 = 0 := Finsupp.single_zero w
lemma single_add (w : PathWord Q) (c₁ c₂ : k) :
    single w (c₁ + c₂) = single w c₁ + single w c₂ := Finsupp.single_add w c₁ c₂
lemma smul_single (r c : k) (w : PathWord Q) :
    r • single w c = single w (r * c) := Finsupp.smul_single r w c

/-- Basis element corresponding to a path word `w`. -/
def ofWord (w : PathWord Q) : PathAlg k Q := single w (1 : k)

lemma single_eq_smul_ofWord (w : PathWord Q) (c : k) :
    single w c = c • ofWord w := by
  rw [ofWord, smul_single, mul_one]

/-- Basis element corresponding to a path `p : GPath Q u v`. -/
def ofPath {u v : Q.V} (p : GPath Q u v) : PathAlg k Q := ofWord ⟨u, v, p⟩

/-- Vertex idempotent `e_v`. -/
def e (v : Q.V) : PathAlg k Q := ofWord (PathWord.nilWord v)

/-- Generator element `gen g`. -/
def gen (g : Q.G) : PathAlg k Q := ofWord (PathWord.genWord g)

lemma sum_single (x : PathAlg k Q) :
    ∑ w ∈ x.toFinsupp.support, single w (x.coeff w) = x :=
  Finsupp.sum_single x.toFinsupp

lemma sum_coeff_smul_ofWord (x : PathAlg k Q) :
    ∑ w ∈ x.toFinsupp.support, x.coeff w • ofWord (k := k) w = x := by
  calc ∑ w ∈ x.toFinsupp.support, x.coeff w • ofWord (k := k) w
      = ∑ w ∈ x.toFinsupp.support, single w (x.coeff w) :=
        Finset.sum_congr rfl fun w _ ↦ (single_eq_smul_ofWord w (x.coeff w)).symm
    _ = x := sum_single x

/-- Induction principle for `PathAlg k Q` on single words. -/
lemma induction_linear {P : PathAlg k Q → Prop} (x : PathAlg k Q)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ w c, P (single w c)) : P x :=
  Finsupp.induction_linear (motive := P) x.toFinsupp h0 hadd hsingle

/-- Construct a `k`-linear map out of `PathAlg k Q` from its values on path words. -/
def liftWord {M : Type*} [AddCommGroup M] [Module k M] (f : PathWord Q → M) :
    PathAlg k Q →ₗ[k] M :=
  Finsupp.lsum k fun w ↦ LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (f w)

@[simp] lemma liftWord_single {M : Type*} [AddCommGroup M] [Module k M] (f : PathWord Q → M)
    (w : PathWord Q) (c : k) :
    liftWord f (single w c) = c • f w := by
  change (Finsupp.lsum k fun w ↦ LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (f w))
    (Finsupp.single w c) = c • f w
  simp [Finsupp.lsum_single]

@[simp] lemma liftWord_ofWord {M : Type*} [AddCommGroup M] [Module k M] (f : PathWord Q → M)
    (w : PathWord Q) :
    liftWord f (ofWord (k := k) w) = f w := by
  simp [ofWord]

lemma linearMap_ext_word {M : Type*} [AddCommGroup M] [Module k M]
    {f g : PathAlg k Q →ₗ[k] M} (h : ∀ w : PathWord Q, f (ofWord w) = g (ofWord w)) :
    f = g := by
  apply LinearMap.ext
  intro x
  rw [← sum_coeff_smul_ofWord x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul, h w]

/-- Bilinear multiplication on basis words. -/
def mulWord (w₁ w₂ : PathWord Q) : PathAlg k Q :=
  match w₁.compOption w₂ with
  | some w => ofWord w
  | none => 0

/-- Multiplication on `PathAlg k Q` as a `k`-bilinear map. -/
def mulBilin : PathAlg k Q →ₗ[k] PathAlg k Q →ₗ[k] PathAlg k Q :=
  liftWord fun w₁ ↦ liftWord fun w₂ ↦ mulWord (k := k) w₁ w₂

instance : Mul (PathAlg k Q) := ⟨fun x y ↦ mulBilin x y⟩

instance : One (PathAlg k Q) := ⟨∑ v : Q.V, e v⟩

lemma mul_def (x y : PathAlg k Q) : x * y = mulBilin x y := rfl

lemma single_mul_single (w₁ w₂ : PathWord Q) (a b : k) :
    single w₁ a * single w₂ b = (a * b) • mulWord (k := k) w₁ w₂ := by
  change mulBilin (single w₁ a) (single w₂ b) = _
  simp [mulBilin, smul_smul]

lemma ofWord_mul_ofWord (w₁ w₂ : PathWord Q) :
    ofWord (k := k) w₁ * ofWord w₂ = mulWord (k := k) w₁ w₂ := by
  simp [ofWord, single_mul_single]

lemma ofPath_mul_ofPath {u v w : Q.V} (p : GPath Q u v) (q : GPath Q v w) :
    ofPath (k := k) p * ofPath q = ofPath (p.append q) := by
  simp [ofPath, ofWord_mul_ofWord, mulWord, PathWord.compOption]

lemma ofWord_mul_ofWord_of_ne {w₁ w₂ : PathWord Q} (h : w₁.tgt ≠ w₂.src) :
    ofWord (k := k) w₁ * ofWord w₂ = 0 := by
  simp [ofWord_mul_ofWord, mulWord, PathWord.compOption_eq_none h]

lemma mul_assoc' (x y z : PathAlg k Q) : (x * y) * z = x * (y * z) := by
  change mulBilin (mulBilin x y) z = mulBilin x (mulBilin y z)
  refine induction_linear (P := fun x ↦ mulBilin (mulBilin x y) z = mulBilin x (mulBilin y z))
    x (by simp) (fun x₁ x₂ h₁ h₂ ↦ by simp [h₁, h₂]) fun w₁ a₁ ↦ ?_
  refine induction_linear (P := fun y ↦ mulBilin (mulBilin (single w₁ a₁) y) z =
      mulBilin (single w₁ a₁) (mulBilin y z))
    y (by simp) (fun y₁ y₂ h₁ h₂ ↦ by simp [h₁, h₂]) fun w₂ a₂ ↦ ?_
  refine induction_linear (P := fun z ↦ mulBilin (mulBilin (single w₁ a₁) (single w₂ a₂)) z =
      mulBilin (single w₁ a₁) (mulBilin (single w₂ a₂) z))
    z (by simp) (fun z₁ z₂ h₁ h₂ ↦ by simp [h₁, h₂]) fun w₃ a₃ ↦ ?_
  change (single w₁ a₁ * single w₂ a₂) * single w₃ a₃ =
    single w₁ a₁ * (single w₂ a₂ * single w₃ a₃)
  rw [single_mul_single, single_mul_single]
  have h1 : ((a₁ * a₂) • mulWord (k := k) w₁ w₂) * single w₃ a₃ =
      (a₁ * a₂ * a₃) • (match w₁.compOption w₂ with
        | some w₁₂ => mulWord (k := k) w₁₂ w₃
        | none => 0) := by
    simp only [mul_def, map_smul, LinearMap.smul_apply]
    cases h12 : w₁.compOption w₂ with
    | none => simp [mulWord, h12]
    | some w₁₂ =>
      simp only [mulWord, h12, ofWord]
      change (a₁ * a₂) • (single w₁₂ (1 : k) * single w₃ a₃) = _
      rw [single_mul_single, one_mul, smul_smul, mul_assoc]
      rfl
  have h2 : single w₁ a₁ * ((a₂ * a₃) • mulWord (k := k) w₂ w₃) =
      (a₁ * a₂ * a₃) • (match w₂.compOption w₃ with
        | some w₂₃ => mulWord (k := k) w₁ w₂₃
        | none => 0) := by
    simp only [mul_def, map_smul]
    cases h23 : w₂.compOption w₃ with
    | none => simp [mulWord, h23]
    | some w₂₃ =>
      simp only [mulWord, h23, ofWord]
      change (a₂ * a₃) • (single w₁ a₁ * single w₂₃ (1 : k)) = _
      rw [single_mul_single, mul_one, smul_smul, mul_comm (a₂ * a₃) a₁, mul_assoc]
      rfl
  rw [h1, h2]
  congr 1
  have hassoc := PathWord.compOption_assoc w₁ w₂ w₃
  cases h12 : w₁.compOption w₂ <;> cases h23 : w₂.compOption w₃ <;>
    simp [h12, h23, mulWord] at hassoc ⊢
  · rw [← hassoc]
  · rw [hassoc]
  · rw [hassoc]

lemma one_mul' (x : PathAlg k Q) : (1 : PathAlg k Q) * x = x := by
  refine induction_linear (P := fun x ↦ (1 : PathAlg k Q) * x = x) x (by simp [mul_def])
    (fun x₁ x₂ h₁ h₂ ↦ by simp only [mul_def, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]) fun w a ↦ ?_
  change (∑ v : Q.V, e (k := k) v) * single w a = single w a
  rw [mul_def, map_sum, LinearMap.sum_apply]
  have hterm : ∀ v : Q.V, mulBilin (e (k := k) v) (single w a) =
      if v = w.src then single w a else 0 := fun v ↦ by
    change single (PathWord.nilWord v) (1 : k) * single w a = _
    rw [single_mul_single, one_mul]
    by_cases hv : v = w.src
    · subst hv
      simp [mulWord, PathWord.nilWord, PathWord.compOption, single_eq_smul_ofWord]
    · simp [mulWord, PathWord.nilWord, PathWord.compOption, hv]
  simp_rw [hterm]
  simp

lemma mul_one' (x : PathAlg k Q) : x * (1 : PathAlg k Q) = x := by
  refine induction_linear (P := fun x ↦ x * (1 : PathAlg k Q) = x) x (by simp [mul_def])
    (fun x₁ x₂ h₁ h₂ ↦ by simp only [mul_def, map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂])
    fun w a ↦ ?_
  change single w a * (∑ v : Q.V, e (k := k) v) = single w a
  rw [mul_def, map_sum]
  have hterm : ∀ v : Q.V, mulBilin (single w a) (e (k := k) v) =
      if w.tgt = v then single w a else 0 := fun v ↦ by
    change single w a * single (PathWord.nilWord v) (1 : k) = _
    rw [single_mul_single, mul_one]
    by_cases hv : w.tgt = v
    · subst hv
      simp [mulWord, PathWord.nilWord, PathWord.compOption, single_eq_smul_ofWord]
    · simp [mulWord, PathWord.nilWord, PathWord.compOption, hv]
  simp_rw [hterm]
  simp

instance : Ring (PathAlg k Q) where
  left_distrib x y z := by simp [mul_def]
  right_distrib x y z := by simp [mul_def]
  zero_mul x := by simp [mul_def]
  mul_zero x := by simp [mul_def]
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'

instance : Algebra k (PathAlg k Q) :=
  Algebra.ofModule (fun r x y ↦ by simp [mul_def]) (fun r x y ↦ by simp [mul_def])

lemma e_mul_e (u v : Q.V) :
    e (k := k) u * e v = if u = v then e u else 0 := by
  by_cases h : u = v
  · subst h
    simpa [e, PathWord.nilWord, ofPath] using ofPath_mul_ofPath (k := k) (.nil u) (.nil u)
  · simp [h, e, PathWord.nilWord, ofWord_mul_ofWord_of_ne]

lemma sum_e : (∑ v : Q.V, e (k := k) v) = 1 := rfl

lemma e_mul_ofWord (v : Q.V) (w : PathWord Q) :
    e (k := k) v * ofWord w = if v = w.src then ofWord w else 0 := by
  by_cases h : v = w.src
  · subst h
    simp [e, ofWord_mul_ofWord, mulWord, PathWord.nilWord, PathWord.compOption]
  · simp [h, e, PathWord.nilWord, ofWord_mul_ofWord_of_ne]

lemma ofWord_mul_e (w : PathWord Q) (v : Q.V) :
    ofWord (k := k) w * e v = if w.tgt = v then ofWord w else 0 := by
  by_cases h : w.tgt = v
  · subst h
    simp [e, ofWord_mul_ofWord, mulWord, PathWord.nilWord, PathWord.compOption]
  · simp [h, e, PathWord.nilWord, ofWord_mul_ofWord_of_ne]

lemma gen_mul_ofPath {w : Q.V} (g : Q.G) (p : GPath Q (Q.tgt g) w) :
    gen (k := k) g * ofPath p = ofPath (.cons g p) := by
  simpa [gen, PathWord.genWord, ofPath, GPath.single, GPath.append] using
    ofPath_mul_ofPath (k := k) (GPath.single g) p

/-- The `(u, v)`-corner `e_u · PathAlg k Q · e_v` as a `k`-submodule. -/
def corner (u v : Q.V) : Submodule k (PathAlg k Q) where
  carrier := { x | ∀ w, x.coeff w ≠ 0 → w.src = u ∧ w.tgt = v }
  add_mem' {x y} hx hy w hw := by
    by_cases hxw : x.coeff w = 0
    · exact hy w (by simpa [hxw] using hw)
    · exact hx w hxw
  zero_mem' w hw := (hw rfl).elim
  smul_mem' c x hx w hw := hx w (fun h0 ↦ hw (by simp [h0]))

lemma mem_corner_iff (u v : Q.V) (x : PathAlg k Q) :
    x ∈ corner u v ↔ ∀ w, x.coeff w ≠ 0 → w.src = u ∧ w.tgt = v := Iff.rfl

lemma single_mem_corner {u v : Q.V} {w : PathWord Q} (hs : w.src = u) (ht : w.tgt = v) (c : k) :
    single w c ∈ corner u v := by
  intro w' hw'
  by_cases h : w = w'
  · subst h; exact ⟨hs, ht⟩
  · exact (hw' (coeff_single_of_ne h c)).elim

lemma ofPath_mem_corner {u v : Q.V} (p : GPath Q u v) :
    ofPath (k := k) p ∈ corner u v :=
  single_mem_corner rfl rfl 1

lemma corner_mul_mem {u v w : Q.V} {x y : PathAlg k Q}
    (hx : x ∈ corner u v) (hy : y ∈ corner v w) :
    x * y ∈ corner u w := by
  rw [← sum_single x, ← sum_single y, Finset.sum_mul]
  refine Submodule.sum_mem _ fun w₁ hw₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun w₂ hw₂ ↦ ?_
  have h1 := hx w₁ (Finsupp.mem_support_iff.mp hw₁)
  have h2 := hy w₂ (Finsupp.mem_support_iff.mp hw₂)
  rw [single_mul_single]
  refine Submodule.smul_mem _ _ ?_
  rw [mulWord, PathWord.compOption_eq_some (h1.2.trans h2.1.symm)]
  exact single_mem_corner (k := k) (w := ⟨w₁.src, w₂.tgt, _⟩) h1.1 h2.2 1

lemma e_mul_of_mem_corner {u v : Q.V} {x : PathAlg k Q} (hx : x ∈ corner u v) :
    e u * x = x := by
  conv_lhs => rw [← sum_coeff_smul_ofWord x]
  rw [Finset.mul_sum]
  conv_rhs => rw [← sum_coeff_smul_ofWord x]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have h1 := hx w (Finsupp.mem_support_iff.mp hw)
  rw [mul_smul_comm, e_mul_ofWord]
  simp [h1.1]

lemma mul_e_of_mem_corner {u v : Q.V} {x : PathAlg k Q} (hx : x ∈ corner u v) :
    x * e v = x := by
  conv_lhs => rw [← sum_coeff_smul_ofWord x]
  rw [Finset.sum_mul]
  conv_rhs => rw [← sum_coeff_smul_ofWord x]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have h1 := hx w (Finsupp.mem_support_iff.mp hw)
  rw [smul_mul_assoc, ofWord_mul_e]
  simp [h1.2]

lemma corner_mul_corner_eq_zero {u v v' w : Q.V} (h : v ≠ v') {x y : PathAlg k Q}
    (hx : x ∈ corner u v) (hy : y ∈ corner v' w) :
    x * y = 0 := by
  calc x * y = (x * e v) * (e v' * y) := by rw [mul_e_of_mem_corner hx, e_mul_of_mem_corner hy]
    _ = x * ((e v * e v') * y) := by simp [mul_assoc]
    _ = 0 := by simp [e_mul_e, h]

/-- The degree-`n` homogeneous component of `PathAlg k Q`. -/
def grading (n : ℤ) : Submodule k (PathAlg k Q) where
  carrier := { x | ∀ w, x.coeff w ≠ 0 → w.path.deg = n }
  add_mem' {x y} hx hy w hw := by
    by_cases hxw : x.coeff w = 0
    · exact hy w (by simpa [hxw] using hw)
    · exact hx w hxw
  zero_mem' w hw := (hw rfl).elim
  smul_mem' c x hx w hw := hx w (fun h0 ↦ hw (by simp [h0]))

lemma mem_grading_iff (n : ℤ) (x : PathAlg k Q) :
    x ∈ grading n ↔ ∀ w, x.coeff w ≠ 0 → w.path.deg = n := Iff.rfl

lemma single_mem_grading {w : PathWord Q} {n : ℤ} (h : w.path.deg = n) (c : k) :
    single w c ∈ grading n := by
  intro w' hw'
  by_cases heq : w = w'
  · subst heq; exact h
  · exact (hw' (coeff_single_of_ne heq c)).elim

lemma ofWord_mem_grading (w : PathWord Q) : ofWord (k := k) w ∈ grading w.path.deg :=
  single_mem_grading rfl 1

lemma ofPath_mem_grading {u v : Q.V} (p : GPath Q u v) : ofPath (k := k) p ∈ grading p.deg :=
  ofWord_mem_grading ⟨u, v, p⟩

lemma e_mem_grading_zero (v : Q.V) : e (k := k) v ∈ grading 0 :=
  single_mem_grading rfl 1

lemma gen_mem_grading (g : Q.G) : gen (k := k) g ∈ grading (Q.deg g) :=
  single_mem_grading (GPath.deg_single g) 1

lemma grading_eq_bot_of_pos {n : ℤ} (hn : 0 < n) : grading (k := k) (Q := Q) n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext w
  by_contra hne
  have h1 : w.path.deg = n := hx w hne
  have h2 : w.path.deg ≤ 0 := w.path.deg_nonpos
  omega

/-- Homogeneous decomposition of `PathAlg k Q` by path degree. -/
def decompose (x : PathAlg k Q) : ⨁ n : ℤ, grading (k := k) (Q := Q) n :=
  x.toFinsupp.sum fun w c ↦ DirectSum.of (fun n ↦ grading (k := k) (Q := Q) n) w.path.deg
    ⟨single w c, single_mem_grading rfl c⟩

instance instGradedAlgebra : GradedAlgebra (grading (k := k) (Q := Q)) where
  one_mem := Submodule.sum_mem _ fun v _ ↦ e_mem_grading_zero v
  mul_mem := fun i j x y hx hy ↦ by
    rw [← sum_single x, ← sum_single y, Finset.sum_mul]
    refine Submodule.sum_mem _ fun w₁ hw₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun w₂ hw₂ ↦ ?_
    have h1 : w₁.path.deg = i := hx w₁ (Finsupp.mem_support_iff.mp hw₁)
    have h2 : w₂.path.deg = j := hy w₂ (Finsupp.mem_support_iff.mp hw₂)
    rw [single_mul_single]
    refine Submodule.smul_mem _ _ ?_
    cases h12 : w₁.compOption w₂ with
    | none => simp [mulWord, h12]
    | some w =>
      simp only [mulWord, h12, ofWord]
      exact single_mem_grading ((PathWord.compOption_deg h12).trans (by rw [h1, h2])) 1
  decompose' := decompose
  left_inv x := by
    change DirectSum.coeAddMonoidHom (grading (k := k) (Q := Q)) (decompose x) = x
    simp only [decompose, Finsupp.sum, map_sum, DirectSum.coeAddMonoidHom_of]
    exact sum_single x
  right_inv z := by
    induction z using DirectSum.induction_on with
    | zero =>
      change decompose (0 : PathAlg k Q) = 0
      simp only [decompose]
      exact Finsupp.sum_zero_index
    | of n a =>
      simp only [DirectSum.coeAddMonoidHom_of]
      change decompose a.1 = DirectSum.of _ n a
      simp only [decompose, Finsupp.sum]
      have hterm : ∀ w ∈ a.1.toFinsupp.support,
          DirectSum.of (fun m ↦ grading (k := k) (Q := Q) m) w.path.deg
            ⟨single w (a.1.toFinsupp w), single_mem_grading rfl _⟩ =
          DirectSum.of (fun m ↦ grading (k := k) (Q := Q) m) n
            ⟨single w (a.1.toFinsupp w), by
              by_cases hdeg : w.path.deg = n
              · exact single_mem_grading hdeg _
              · have h0 : a.1.coeff w = 0 := by
                  by_contra hne; exact hdeg (a.2 w hne)
                change single w (a.1.coeff w) ∈ grading n
                rw [h0, single_zero]; exact Submodule.zero_mem _⟩ := by
        intro w hw
        have hdeg : w.path.deg = n := a.2 w (Finsupp.mem_support_iff.mp hw)
        cases hdeg
        rfl
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      exact sum_single a.1
    | add z₁ z₂ hz₁ hz₂ =>
      have hdec_add : ∀ x y : PathAlg k Q, decompose (x + y) = decompose x + decompose y := fun x y ↦ by
        simp only [decompose]
        change (x.toFinsupp + y.toFinsupp).sum _ = _
        rw [Finsupp.sum_add_index']
        · intro w
          simp only [single_zero]
          exact map_zero _
        · intro w c₁ c₂
          simp only [single_add]
          rw [← map_add]
          rfl
      rw [map_add, hdec_add, hz₁, hz₂]

/-- Every homogeneous component `grading n` of `PathAlg k Q` is finite-dimensional over `k`. -/
instance finiteDimensional_grading (n : ℤ) : FiniteDimensional k (grading (k := k) (Q := Q) n) := by
  have : Finite { w : PathWord Q // w.path.deg = n } := PathWord.finite_words_of_deg Q n
  let _ : Fintype { w : PathWord Q // w.path.deg = n } := Fintype.ofFinite _
  let ι : grading (k := k) (Q := Q) n →ₗ[k] ({ w : PathWord Q // w.path.deg = n } → k) :=
    { toFun := fun x w ↦ x.1.coeff w.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective ι fun x y h ↦ Subtype.ext ?_
  ext w
  by_cases hw : w.path.deg = n
  · exact congrFun h ⟨w, hw⟩
  · have hx0 : x.1.coeff w = 0 := by
      by_contra hne
      exact hw (x.2 w hne)
    have hy0 : y.1.coeff w = 0 := by
      by_contra hne
      exact hw (y.2 w hne)
    rw [hx0, hy0]

/-! ### Graded Leibniz extension of a generator differential -/

section Leibniz

variable (dGen : Q.G → PathAlg k Q)

/-- Recursively extend a generator differential `dGen` to paths via the graded Leibniz rule. -/
def dPath : ∀ {u v : Q.V}, GPath Q u v → PathAlg k Q
  | _, _, .nil _ => 0
  | _, _, .cons g p =>
      dGen g * ofPath p + ((Q.deg g).negOnePow : ℤ) • (gen g * dPath p)

/-- The unique graded `k`-derivation on `PathAlg k Q` extending `dGen`. -/
def gradedLeibnizExtend : PathAlg k Q →ₗ[k] PathAlg k Q :=
  liftWord fun w ↦ dPath dGen w.path

@[simp] lemma gradedLeibnizExtend_ofWord (w : PathWord Q) :
    gradedLeibnizExtend dGen (ofWord w) = dPath dGen w.path :=
  liftWord_ofWord _ w

@[simp] lemma gradedLeibnizExtend_ofPath {u v : Q.V} (p : GPath Q u v) :
    gradedLeibnizExtend dGen (ofPath p) = dPath dGen p :=
  gradedLeibnizExtend_ofWord dGen ⟨u, v, p⟩

@[simp] lemma gradedLeibnizExtend_e (v : Q.V) :
    gradedLeibnizExtend dGen (e v) = 0 := by
  simp [e, PathWord.nilWord, dPath]

lemma gradedLeibnizExtend_gen (g : Q.G)
    (hcorner : ∀ g' : Q.G, dGen g' ∈ corner (Q.src g') (Q.tgt g')) :
    gradedLeibnizExtend dGen (gen g) = dGen g := by
  simp only [gen, PathWord.genWord, gradedLeibnizExtend_ofWord, GPath.single, dPath,
    mul_zero, smul_zero, add_zero]
  exact mul_e_of_mem_corner (hcorner g)

lemma dPath_mem_corner (hcorner : ∀ g : Q.G, dGen g ∈ corner (Q.src g) (Q.tgt g))
    {u v : Q.V} (p : GPath Q u v) :
    dPath dGen p ∈ corner u v := by
  induction p with
  | nil _ => exact Submodule.zero_mem _
  | cons g p ih =>
    refine Submodule.add_mem _ (corner_mul_mem (hcorner g) (ofPath_mem_corner p)) ?_
    rw [← Int.cast_smul_eq_zsmul k]
    refine Submodule.smul_mem _ _ ?_
    exact corner_mul_mem (single_mem_corner rfl rfl 1) ih

lemma dPath_mem_grading (hdeg : ∀ g : Q.G, dGen g ∈ grading (Q.deg g + 1))
    {u v : Q.V} (p : GPath Q u v) :
    dPath dGen p ∈ grading (p.deg + 1) := by
  induction p with
  | nil _ => exact Submodule.zero_mem _
  | cons g p ih =>
    refine Submodule.add_mem _ ?_ ?_
    · have h := SetLike.mul_mem_graded (hdeg g) (ofPath_mem_grading (k := k) p)
      rwa [show Q.deg g + 1 + p.deg = Q.deg g + p.deg + 1 by omega] at h
    · rw [← Int.cast_smul_eq_zsmul k]
      refine Submodule.smul_mem _ _ ?_
      have h := SetLike.mul_mem_graded (gen_mem_grading (k := k) g) ih
      rwa [show Q.deg g + (p.deg + 1) = Q.deg g + p.deg + 1 by omega] at h

lemma dPath_append (hcorner : ∀ g : Q.G, dGen g ∈ corner (Q.src g) (Q.tgt g))
    {u v w : Q.V} (p : GPath Q u v) (q : GPath Q v w) :
    dPath dGen (p.append q) =
      dPath dGen p * ofPath q + ((p.deg).negOnePow : ℤ) • (ofPath p * dPath dGen q) := by
  induction p with
  | nil v =>
    simp only [GPath.nil_append, dPath, zero_mul, zero_add, GPath.deg_nil, Int.negOnePow_zero,
      Units.val_one, one_zsmul]
    exact (e_mul_of_mem_corner (dPath_mem_corner dGen hcorner q)).symm
  | cons g p ih =>
    simp only [GPath.append, dPath, ih, ← ofPath_mul_ofPath p q, mul_add, add_mul,
      ← mul_assoc, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, GPath.deg_cons,
      Int.negOnePow_add, Units.val_mul, gen_mul_ofPath]
    abel

lemma gradedLeibnizExtend_mem_grading (hdeg : ∀ g : Q.G, dGen g ∈ grading (Q.deg g + 1))
    (n : ℤ) (x : PathAlg k Q) (hx : x ∈ grading n) :
    gradedLeibnizExtend dGen x ∈ grading (n + 1) := by
  rw [← sum_coeff_smul_ofWord x, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul, gradedLeibnizExtend_ofWord]
  refine Submodule.smul_mem _ _ ?_
  have hdegw : w.path.deg = n := hx w (Finsupp.mem_support_iff.mp hw)
  rw [← hdegw]
  exact dPath_mem_grading dGen hdeg w.path

lemma gradedLeibnizExtend_leibniz (hcorner : ∀ g : Q.G, dGen g ∈ corner (Q.src g) (Q.tgt g))
    (n m : ℤ) (a b : PathAlg k Q) (ha : a ∈ grading n) (_ : b ∈ grading m) :
    gradedLeibnizExtend dGen (a * b) =
      gradedLeibnizExtend dGen a * b + (n.negOnePow : ℤ) • (a * gradedLeibnizExtend dGen b) := by
  conv_lhs => rw [← sum_coeff_smul_ofWord a, ← sum_coeff_smul_ofWord b]
  conv_rhs => rw [← sum_coeff_smul_ofWord a, ← sum_coeff_smul_ofWord b]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
    mul_smul_comm, map_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
  have hd1 : w₁.path.deg = n := ha w₁ (Finsupp.mem_support_iff.mp hw₁)
  rw [smul_comm (n.negOnePow : ℤ) (b.coeff w₂), smul_comm (n.negOnePow : ℤ) (a.coeff w₁),
    ← smul_add, ← smul_add]
  congr 2
  rw [gradedLeibnizExtend_ofWord, gradedLeibnizExtend_ofWord]
  rcases w₁ with ⟨u₁, v₁, p₁⟩
  rcases w₂ with ⟨u₂, v₂, p₂⟩
  by_cases h : v₁ = u₂
  · subst h
    have hmul : ofWord (k := k) ⟨u₁, v₁, p₁⟩ * ofWord ⟨v₁, v₂, p₂⟩ = ofPath (p₁.append p₂) :=
      ofPath_mul_ofPath p₁ p₂
    rw [hmul, gradedLeibnizExtend_ofPath, dPath_append dGen hcorner p₁ p₂, hd1]
    rfl
  · rw [ofWord_mul_ofWord_of_ne h, map_zero]
    change 0 = dPath dGen p₁ * ofPath p₂ + (n.negOnePow : ℤ) • (ofPath p₁ * dPath dGen p₂)
    rw [corner_mul_corner_eq_zero h (dPath_mem_corner dGen hcorner p₁) (ofPath_mem_corner p₂),
      corner_mul_corner_eq_zero h (ofPath_mem_corner p₁) (dPath_mem_corner dGen hcorner p₂),
      smul_zero, add_zero]

lemma gradedLeibnizExtend_comp_self (hcorner : ∀ g : Q.G, dGen g ∈ corner (Q.src g) (Q.tgt g))
    (hdeg : ∀ g : Q.G, dGen g ∈ grading (Q.deg g + 1))
    (hdd : ∀ g : Q.G, gradedLeibnizExtend dGen (dGen g) = 0) :
    (gradedLeibnizExtend dGen).comp (gradedLeibnizExtend dGen) = 0 := by
  refine linearMap_ext_word fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, gradedLeibnizExtend_ofWord]
  rcases w with ⟨u, v, p⟩
  induction p with
  | nil v => simp [dPath]
  | cons g p ih =>
    simp only [dPath, map_add, map_zsmul]
    rw [gradedLeibnizExtend_leibniz dGen hcorner (Q.deg g + 1) p.deg (dGen g) (ofPath p)
        (hdeg g) (ofPath_mem_grading p),
      gradedLeibnizExtend_leibniz dGen hcorner (Q.deg g) (p.deg + 1) (gen g) (dPath dGen p)
        (gen_mem_grading g) (dPath_mem_grading dGen hdeg p),
      hdd g, zero_mul, zero_add, gradedLeibnizExtend_ofPath,
      gradedLeibnizExtend_gen dGen g hcorner]
    have hih : gradedLeibnizExtend dGen (dPath dGen p) = 0 := ih
    rw [hih, mul_zero, smul_zero, add_zero, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
      Units.val_neg, Units.val_one, mul_neg_one, neg_zsmul, neg_add_cancel]

end Leibniz

end PathAlg

/-- A free graded quiver differential graded algebra over a field `k`: a `FreeGradedQuiver`
equipped with a homogeneous, corner-preserving, square-zero differential on generators. -/
structure FreeGradedQuiverDGA (k : Type u) [Field k] extends FreeGradedQuiver where
  dGen : G → PathAlg k toFreeGradedQuiver
  dGen_corner : ∀ g, dGen g ∈ PathAlg.corner (src g) (tgt g)
  dGen_deg : ∀ g, dGen g ∈ PathAlg.grading (deg g + 1)
  d_dGen : ∀ g, PathAlg.gradedLeibnizExtend dGen (dGen g) = 0

namespace FreeGradedQuiverDGA

variable {k : Type u} [Field k] (T : FreeGradedQuiverDGA k)

/-- The differential on `PathAlg k T.toFreeGradedQuiver`. -/
def d : PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver :=
  PathAlg.gradedLeibnizExtend T.dGen

/-- View `T : FreeGradedQuiverDGA k` as a `DifferentialGradedAlgebra.{u, u} k`. -/
def toDGA : DifferentialGradedAlgebra.{u, u} k where
  A := PathAlg k T.toFreeGradedQuiver
  grading := PathAlg.grading
  d := T.d
  d_mem := PathAlg.gradedLeibnizExtend_mem_grading T.dGen T.dGen_deg
  d_comp_d := PathAlg.gradedLeibnizExtend_comp_self T.dGen T.dGen_corner T.dGen_deg T.d_dGen
  leibniz := PathAlg.gradedLeibnizExtend_leibniz T.dGen T.dGen_corner

lemma d_e (v : T.V) : T.toDGA.d (PathAlg.e v) = 0 :=
  PathAlg.gradedLeibnizExtend_e T.dGen v

lemma d_gen (g : T.G) : T.toDGA.d (PathAlg.gen g) = T.dGen g :=
  PathAlg.gradedLeibnizExtend_gen T.dGen g T.dGen_corner

lemma dGen_eq_zero_of_deg_zero {g : T.G} (hg : T.deg g = 0) : T.dGen g = 0 := by
  have hmem : T.dGen g ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) 1 := by
    simpa [hg] using T.dGen_deg g
  rw [PathAlg.grading_eq_bot_of_pos (by omega)] at hmem
  exact hmem

lemma toDGA_connective (n : ℤ) (hn : 0 < n) : T.toDGA.grading n = ⊥ :=
  PathAlg.grading_eq_bot_of_pos hn

instance toDGA_finiteDimensional (n : ℤ) : FiniteDimensional k (T.toDGA.grading n) :=
  PathAlg.finiteDimensional_grading n

end FreeGradedQuiverDGA


end GorensteinSymmetry.Part23
