module

public import GorensteinSymmetry.Part1.QuiverAndK
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Part 4: Three-term `K`-diagram completion for matrix-diagram recognition

This file formalizes the "Completion to three terms" construction from Part 4 of the
Gorenstein symmetry proof:

1. **`KLinMap`**: the space of `k`-linear combinations of strictly-level-increasing `K`-units
   `u → w` (`if level u < level w then (KUnit m u w →₀ k) else PUnit`), together with its
   composition `KLinMap.comp`, evaluation `KLinMap.eval` on any `KRep k m`, and functoriality
   `KLinMap.eval_comp`.
2. **`ThreeTermKTest`**: a finite three-term `K`-diagram `D₀ → D₁ → D₂` with exact vanishing
   `f₂ ∘ f₁ = 0` in `K`, its evaluation `eval₁`, `eval₂` on any `KRep k m`, middle exactness
   `IsExactAtMid`, and short exactness `IsShortExact`.
3. **Pure-matching construction**: any label-by-label bijection
   `S₀ i ⊕ S₂ i ≃ S₁ i` respecting strict level increase produces a `ThreeTermKTest` whose
   composition vanishes identically in `K` and which is short exact on every `matrixDiag k m L`.
4. **Explicit finite test family `allKTests`** (indexed by `KTestIdx`, of cardinality 32):
   covering `tRow` surjectivity, `tTest` injectivity, and `midRow`/`midCol` at all 15 middle
   vertices, proving:
   - `allKTests_shortExact_matrixDiag`: every test is short exact on every `matrixDiag k m L`,
   - `recognitionCond_of_allKTests_exact`: middle exactness of all tests on an arbitrary
     `KRep k m` implies `RecognitionCond X`,
   - `isMatrixDiag_iff_allKTests_exact`: an arbitrary-dimensional `KRep k m` is isomorphic to
     `matrixDiag k m L` iff all 32 three-term tests are exact in the middle on `X`.
-/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

open GorensteinSymmetry.Part1

universe u

/-! ## Section 1: `KUnit` finiteness and strictly-increasing-level linear maps `KLinMap` -/

/-- Equivalence identifying `KUnit m v w` with `Σ i : Vertex, CoordIdx m v i × CoordIdx m w i`. -/
def kUnitEquivSigma (m : ℕ) (v w : Vertex) :
    KUnit m v w ≃ Σ i : Vertex, CoordIdx m v i × CoordIdx m w i where
  toFun e := ⟨e.label, e.srcCoord, e.dstCoord⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv | ⟨_, _, _⟩ => rfl
  right_inv | ⟨_, _, _⟩ => rfl

instance instFintypeKUnit (m : ℕ) (v w : Vertex) : Fintype (KUnit m v w) :=
  Fintype.ofEquiv _ (kUnitEquivSigma m v w).symm

lemma sum_kUnit {m : ℕ} {u w : Vertex} {M : Type*} [AddCommMonoid M]
    (f : KUnit m u w → M) :
    ∑ e : KUnit m u w, f e =
      ∑ i : Vertex, ∑ α : CoordIdx m u i, ∑ β : CoordIdx m w i, f ⟨i, α, β⟩ := by
  rw [← Equiv.sum_comp (kUnitEquivSigma m u w).symm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

/-- Space of `k`-linear combinations of strictly-level-increasing `K`-units from `u` to `w`
(zero / `PUnit` when `¬ level u < level w`). -/
def KLinMap (k : Type u) [Field k] (m : ℕ) (u w : Vertex) : Type u :=
  if level u < level w then (KUnit m u w →₀ k) else PUnit.{u + 1}

namespace KLinMap

variable {k : Type u} [Field k] {m : ℕ}

/-- Extract the underlying finitely supported function on `KUnit m u w` (or `0` if
`¬ level u < level w`). -/
def toFinsupp {u w : Vertex} (f : KLinMap k m u w) : KUnit m u w →₀ k :=
  if h : level u < level w then
    cast (by unfold KLinMap; simp [h]) f
  else 0

/-- Construct a `KLinMap` from a finitely supported function on `KUnit m u w` when
`level u < level w`. -/
def ofFinsupp {u w : Vertex} (h : level u < level w) (f : KUnit m u w →₀ k) : KLinMap k m u w :=
  cast (by unfold KLinMap; simp [h]) f

/-- The unique element of `KLinMap k m u w` when `¬ level u < level w`. -/
def ofNotLt {u w : Vertex} (h : ¬ level u < level w) : KLinMap k m u w :=
  cast (by unfold KLinMap; simp [h]) PUnit.unit

@[simp]
lemma toFinsupp_ofFinsupp {u w : Vertex} (h : level u < level w) (f : KUnit m u w →₀ k) :
    toFinsupp (ofFinsupp h f) = f := by
  simp [toFinsupp, ofFinsupp, h]

@[simp]
lemma ofFinsupp_toFinsupp {u w : Vertex} (h : level u < level w) (f : KLinMap k m u w) :
    ofFinsupp h (toFinsupp f) = f := by
  simp [toFinsupp, ofFinsupp, h]

lemma toFinsupp_eq_zero_of_not_lt {u w : Vertex} (h : ¬ level u < level w)
    (f : KLinMap k m u w) : toFinsupp f = 0 := by
  simp [toFinsupp, h]

lemma subsingleton_of_not_lt {u w : Vertex} (h : ¬ level u < level w) :
    Subsingleton (KLinMap k m u w) := by
  have heq : KLinMap k m u w = PUnit.{u + 1} := by unfold KLinMap; simp [h]
  rw [heq]; infer_instance

lemma toFinsupp_injective {u w : Vertex} :
    Function.Injective (toFinsupp (k := k) (m := m) (u := u) (w := w)) := by
  intro f g hfg
  by_cases h : level u < level w
  · rw [← ofFinsupp_toFinsupp h f, ← ofFinsupp_toFinsupp h g, hfg]
  · have := subsingleton_of_not_lt (k := k) (m := m) h
    exact Subsingleton.elim f g

instance instZero (u w : Vertex) : Zero (KLinMap k m u w) where
  zero := if h : level u < level w then ofFinsupp h 0 else ofNotLt h

instance instAdd (u w : Vertex) : Add (KLinMap k m u w) where
  add f g := if h : level u < level w then ofFinsupp h (toFinsupp f + toFinsupp g) else ofNotLt h

instance instNeg (u w : Vertex) : Neg (KLinMap k m u w) where
  neg f := if h : level u < level w then ofFinsupp h (-toFinsupp f) else ofNotLt h

instance instSub (u w : Vertex) : Sub (KLinMap k m u w) where
  sub f g := if h : level u < level w then ofFinsupp h (toFinsupp f - toFinsupp g) else ofNotLt h

instance instSMulNat (u w : Vertex) : SMul ℕ (KLinMap k m u w) where
  smul n f := if h : level u < level w then ofFinsupp h (n • toFinsupp f) else ofNotLt h

instance instSMulInt (u w : Vertex) : SMul ℤ (KLinMap k m u w) where
  smul z f := if h : level u < level w then ofFinsupp h (z • toFinsupp f) else ofNotLt h

instance instSMul (u w : Vertex) : SMul k (KLinMap k m u w) where
  smul c f := if h : level u < level w then ofFinsupp h (c • toFinsupp f) else ofNotLt h

@[simp]
lemma toFinsupp_zero {u w : Vertex} : toFinsupp (0 : KLinMap k m u w) = 0 := by
  change toFinsupp (if h : level u < level w then ofFinsupp h 0 else ofNotLt h) = 0
  by_cases h : level u < level w <;> simp [h, toFinsupp_eq_zero_of_not_lt]

@[simp]
lemma toFinsupp_add {u w : Vertex} (f g : KLinMap k m u w) :
    toFinsupp (f + g) = toFinsupp f + toFinsupp g := by
  change toFinsupp (if h : level u < level w then ofFinsupp h (toFinsupp f + toFinsupp g)
    else ofNotLt h) = _
  by_cases h : level u < level w <;> simp [h, toFinsupp_eq_zero_of_not_lt]

@[simp]
lemma toFinsupp_neg {u w : Vertex} (f : KLinMap k m u w) :
    toFinsupp (-f) = -toFinsupp f := by
  change toFinsupp (if h : level u < level w then ofFinsupp h (-toFinsupp f) else ofNotLt h) = _
  by_cases h : level u < level w <;> simp [h, toFinsupp_eq_zero_of_not_lt]

@[simp]
lemma toFinsupp_sub {u w : Vertex} (f g : KLinMap k m u w) :
    toFinsupp (f - g) = toFinsupp f - toFinsupp g := by
  change toFinsupp (if h : level u < level w then ofFinsupp h (toFinsupp f - toFinsupp g)
    else ofNotLt h) = _
  by_cases h : level u < level w <;> simp [h, toFinsupp_eq_zero_of_not_lt]

@[simp]
lemma toFinsupp_nsmul {u w : Vertex} (n : ℕ) (f : KLinMap k m u w) :
    toFinsupp (n • f) = n • toFinsupp f := by
  change toFinsupp (if h : level u < level w then ofFinsupp h (n • toFinsupp f) else ofNotLt h) = _
  by_cases h : level u < level w <;> simp [h, toFinsupp_eq_zero_of_not_lt]

@[simp]
lemma toFinsupp_zsmul {u w : Vertex} (z : ℤ) (f : KLinMap k m u w) :
    toFinsupp (z • f) = z • toFinsupp f := by
  change toFinsupp (if h : level u < level w then ofFinsupp h (z • toFinsupp f) else ofNotLt h) = _
  by_cases h : level u < level w <;> simp [h, toFinsupp_eq_zero_of_not_lt]

@[simp]
lemma toFinsupp_smul {u w : Vertex} (c : k) (f : KLinMap k m u w) :
    toFinsupp (c • f) = c • toFinsupp f := by
  change toFinsupp (if h : level u < level w then ofFinsupp h (c • toFinsupp f) else ofNotLt h) = _
  by_cases h : level u < level w <;> simp [h, toFinsupp_eq_zero_of_not_lt]

instance instAddCommGroup (u w : Vertex) : AddCommGroup (KLinMap k m u w) :=
  Function.Injective.addCommGroup toFinsupp toFinsupp_injective
    toFinsupp_zero toFinsupp_add toFinsupp_neg toFinsupp_sub
    (fun f n ↦ toFinsupp_nsmul n f) (fun f z ↦ toFinsupp_zsmul z f)

instance instModule (u w : Vertex) : Module k (KLinMap k m u w) :=
  Function.Injective.module k
    { toFun := toFinsupp
      map_zero' := toFinsupp_zero
      map_add' := toFinsupp_add }
    toFinsupp_injective
    toFinsupp_smul

/-- Coefficient of a `K`-unit `e` in `f : KLinMap k m u w`. -/
def coeff {u w : Vertex} (f : KLinMap k m u w) (e : KUnit m u w) : k :=
  (toFinsupp f) e

/-- Single `K`-unit with scalar coefficient `c`. -/
def single {u w : Vertex} (h : level u < level w) (e : KUnit m u w) (c : k) : KLinMap k m u w :=
  ofFinsupp h (Finsupp.single e c)

lemma eq_zero_of_not_lt {u w : Vertex} (h : ¬ level u < level w) (f : KLinMap k m u w) :
    f = 0 := by
  have := subsingleton_of_not_lt (k := k) (m := m) h
  exact Subsingleton.elim f 0

lemma coeff_eq_zero_of_not_lt {u w : Vertex} (h : ¬ level u < level w)
    (f : KLinMap k m u w) (e : KUnit m u w) : coeff f e = 0 := by
  simp [coeff, toFinsupp_eq_zero_of_not_lt h]

@[simp]
lemma coeff_ofFinsupp {u w : Vertex} (h : level u < level w) (f : KUnit m u w →₀ k)
    (e : KUnit m u w) : coeff (ofFinsupp h f) e = f e := by
  simp [coeff]

@[simp]
lemma coeff_single {u w : Vertex} (h : level u < level w) (e e' : KUnit m u w) (c : k) :
    coeff (single h e c) e' = if e = e' then c else 0 := by
  simp [single, coeff, Finsupp.single_apply]

lemma toFinsupp_sum {u w : Vertex} {ι : Type*} (s : Finset ι) (f : ι → KLinMap k m u w) :
    toFinsupp (∑ i ∈ s, f i) = ∑ i ∈ s, toFinsupp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
lemma coeff_zero {u w : Vertex} (e : KUnit m u w) : coeff (0 : KLinMap k m u w) e = 0 := by
  simp [coeff]

@[simp]
lemma coeff_add {u w : Vertex} (f g : KLinMap k m u w) (e : KUnit m u w) :
    coeff (f + g) e = coeff f e + coeff g e := by
  simp [coeff]

@[simp]
lemma coeff_sub {u w : Vertex} (f g : KLinMap k m u w) (e : KUnit m u w) :
    coeff (f - g) e = coeff f e - coeff g e := by
  simp [coeff]

@[simp]
lemma coeff_smul {u w : Vertex} (c : k) (f : KLinMap k m u w) (e : KUnit m u w) :
    coeff (c • f) e = c * coeff f e := by
  simp [coeff]

lemma coeff_sum {u w : Vertex} {ι : Type*} (s : Finset ι) (f : ι → KLinMap k m u w)
    (e : KUnit m u w) : coeff (∑ i ∈ s, f i) e = ∑ i ∈ s, coeff (f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma ext_coeff {u w : Vertex} {f g : KLinMap k m u w}
    (h : ∀ e : KUnit m u w, coeff f e = coeff g e) : f = g := by
  apply toFinsupp_injective
  ext e
  exact h e

/-- Diagram-order composition `KLinMap u v → KLinMap v w → KLinMap u w` via `KUnit.comp?`. -/
def comp {u v w : Vertex} (f : KLinMap k m u v) (g : KLinMap k m v w) : KLinMap k m u w :=
  if h : level u < level v ∧ level v < level w then
    ofFinsupp (lt_trans h.1 h.2)
      (Finsupp.equivFunOnFinite.symm fun e : KUnit m u w ↦
        ∑ β : CoordIdx m v e.label,
          coeff f ⟨e.label, e.srcCoord, β⟩ * coeff g ⟨e.label, β, e.dstCoord⟩)
  else 0

lemma coeff_comp {u v w : Vertex} (f : KLinMap k m u v) (g : KLinMap k m v w)
    (e : KUnit m u w) :
    coeff (comp f g) e =
      ∑ β : CoordIdx m v e.label,
        coeff f ⟨e.label, e.srcCoord, β⟩ * coeff g ⟨e.label, β, e.dstCoord⟩ := by
  by_cases h : level u < level v ∧ level v < level w
  · simp [comp, h]
  · simp only [comp, h, ↓reduceDIte, coeff_zero]
    symm
    apply Finset.sum_eq_zero
    intro β _
    rcases not_and_or.mp h with h1 | h2
    · rw [coeff_eq_zero_of_not_lt h1, zero_mul]
    · rw [coeff_eq_zero_of_not_lt h2, mul_zero]

lemma comp_zero_left {u v w : Vertex} (g : KLinMap k m v w) :
    comp (0 : KLinMap k m u v) g = 0 := by
  apply ext_coeff; intro e; simp [coeff_comp]

lemma comp_zero_right {u v w : Vertex} (f : KLinMap k m u v) :
    comp f (0 : KLinMap k m v w) = 0 := by
  apply ext_coeff; intro e; simp [coeff_comp]

lemma comp_add_left {u v w : Vertex} (f₁ f₂ : KLinMap k m u v) (g : KLinMap k m v w) :
    comp (f₁ + f₂) g = comp f₁ g + comp f₂ g := by
  apply ext_coeff; intro e
  simp [coeff_comp, add_mul, Finset.sum_add_distrib]

lemma comp_add_right {u v w : Vertex} (f : KLinMap k m u v) (g₁ g₂ : KLinMap k m v w) :
    comp f (g₁ + g₂) = comp f g₁ + comp f g₂ := by
  apply ext_coeff; intro e
  simp [coeff_comp, mul_add, Finset.sum_add_distrib]

lemma comp_smul_left {u v w : Vertex} (c : k) (f : KLinMap k m u v) (g : KLinMap k m v w) :
    comp (c • f) g = c • comp f g := by
  apply ext_coeff; intro e
  simp [coeff_comp, mul_assoc, Finset.mul_sum]

lemma comp_smul_right {u v w : Vertex} (c : k) (f : KLinMap k m u v) (g : KLinMap k m v w) :
    comp f (c • g) = c • comp f g := by
  apply ext_coeff; intro e
  simp only [coeff_comp, coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ ↦ ?_)
  ring

/-- Evaluate `f : KLinMap k m u w` on a `K`-representation `X` as a linear map
`X.X u →ₗ[k] X.X w`. -/
def eval (X : KRep k m) {u w : Vertex} (f : KLinMap k m u w) : X.X u →ₗ[k] X.X w :=
  if h : level u < level w then
    ∑ e : KUnit m u w, coeff f e • X.map h e
  else 0

lemma eval_eq_zero_of_not_lt (X : KRep k m) {u w : Vertex} (h : ¬ level u < level w)
    (f : KLinMap k m u w) : eval X f = 0 := by
  simp [eval, h]

@[simp]
lemma eval_zero (X : KRep k m) {u w : Vertex} : eval X (0 : KLinMap k m u w) = 0 := by
  unfold eval
  split_ifs <;> simp

@[simp]
lemma eval_add (X : KRep k m) {u w : Vertex} (f g : KLinMap k m u w) :
    eval X (f + g) = eval X f + eval X g := by
  unfold eval
  split_ifs with h
  · simp [add_smul, Finset.sum_add_distrib]
  · simp

@[simp]
lemma eval_sub (X : KRep k m) {u w : Vertex} (f g : KLinMap k m u w) :
    eval X (f - g) = eval X f - eval X g := by
  unfold eval
  split_ifs with h
  · simp [sub_smul, Finset.sum_sub_distrib]
  · simp

@[simp]
lemma eval_smul (X : KRep k m) {u w : Vertex} (c : k) (f : KLinMap k m u w) :
    eval X (c • f) = c • eval X f := by
  unfold eval
  split_ifs with h
  · simp [mul_smul, Finset.smul_sum]
  · simp

lemma eval_sum (X : KRep k m) {u w : Vertex} {ι : Type*} (s : Finset ι)
    (f : ι → KLinMap k m u w) :
    eval X (∑ i ∈ s, f i) = ∑ i ∈ s, eval X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma eval_single (X : KRep k m) {u w : Vertex} (h : level u < level w) (e : KUnit m u w)
    (c : k) : eval X (single h e c) = c • X.map h e := by
  simp only [eval, h, ↓reduceDIte]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    simp [Ne.symm he']
  · intro hm'; exact absurd (Finset.mem_univ e) hm'

/-- Functoriality of `KLinMap.eval` with respect to `KLinMap.comp`. -/
lemma eval_comp (X : KRep k m) {u v w : Vertex}
    (f : KLinMap k m u v) (g : KLinMap k m v w) :
    eval X (comp f g) = (eval X g).comp (eval X f) := by
  by_cases h1 : level u < level v
  · by_cases h2 : level v < level w
    · have h3 : level u < level w := lt_trans h1 h2
      apply LinearMap.ext; intro x
      simp only [eval, h1, h2, h3, ↓reduceDIte, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
      have hLHS :
          (∑ e : KUnit m u w, coeff (comp f g) e • X.map h3 e x) =
            ∑ i : Vertex, ∑ α : CoordIdx m u i, ∑ γ : CoordIdx m w i,
              (∑ β : CoordIdx m v i,
                coeff f ⟨i, α, β⟩ * coeff g ⟨i, β, γ⟩) • X.map h3 ⟨i, α, γ⟩ x := by
        rw [← Equiv.sum_comp (kUnitEquivSigma m u w).symm]
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, kUnitEquivSigma, Equiv.coe_fn_symm_mk]
        refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun α _ ↦
          Finset.sum_congr rfl (fun γ _ ↦ ?_)))
        rw [coeff_comp]
      have hRHS :
          (∑ e₁ : KUnit m u v, ∑ e₂ : KUnit m v w,
            coeff f e₁ • coeff g e₂ • X.map h2 e₂ (X.map h1 e₁ x)) =
          ∑ i : Vertex, ∑ α : CoordIdx m u i, ∑ β : CoordIdx m v i,
            ∑ γ : CoordIdx m w i,
              (coeff f ⟨i, α, β⟩ * coeff g ⟨i, β, γ⟩) • X.map h3 ⟨i, α, γ⟩ x := by
        rw [← Equiv.sum_comp (kUnitEquivSigma m u v).symm]
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, kUnitEquivSigma, Equiv.coe_fn_symm_mk]
        refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun α _ ↦
          Finset.sum_congr rfl (fun β _ ↦ ?_)))
        rw [← Equiv.sum_comp (kUnitEquivSigma m v w).symm]
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, kUnitEquivSigma, Equiv.coe_fn_symm_mk]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single β]
          · refine Finset.sum_congr rfl (fun γ _ ↦ ?_)
            have hcmp := LinearMap.congr_fun (X.map_comp_same h1 h2 i α β γ) x
            simp only [LinearMap.comp_apply] at hcmp
            rw [hcmp, smul_smul]
          · intro β' _ hβ'
            apply Finset.sum_eq_zero; intro γ _
            have hcmp := LinearMap.congr_fun (X.map_comp_ne_coord h1 h2 i α (Ne.symm hβ') γ) x
            simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcmp
            rw [hcmp, smul_zero, smul_zero]
          · intro hm'; exact absurd (Finset.mem_univ β) hm'
        · intro j _ hj
          apply Finset.sum_eq_zero; intro β' _
          apply Finset.sum_eq_zero; intro γ _
          have hcmp := LinearMap.congr_fun (X.map_comp_ne_label h1 h2 (Ne.symm hj) α β β' γ) x
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcmp
          rw [hcmp, smul_zero, smul_zero]
        · intro hm'; exact absurd (Finset.mem_univ i) hm'
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun α _ ↦ ?_))
      simp only [Finset.sum_smul]
      exact Finset.sum_comm
    · have h12 : ¬ (level u < level v ∧ level v < level w) := fun h ↦ h2 h.2
      simp only [eval_eq_zero_of_not_lt X h2, LinearMap.zero_comp, comp, h12, ↓reduceDIte,
        eval_zero]
  · have h12 : ¬ (level u < level v ∧ level v < level w) := fun h ↦ h1 h.1
    simp only [eval_eq_zero_of_not_lt X h1, LinearMap.comp_zero, comp, h12, ↓reduceDIte,
      eval_zero]

/-- Explicit coordinate formula for `KLinMap.eval` on `matrixDiag k m L`. -/
lemma eval_matrixDiag_apply {L : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    {u w : Vertex} (f : KLinMap k m u w) (x : MatrixSpace m L u)
    (j : Vertex) (γ : CoordIdx m w j) :
    eval (matrixDiag k m L) f x j γ =
      ∑ α : CoordIdx m u j, coeff f ⟨j, α, γ⟩ • x j α := by
  by_cases h : level u < level w
  · simp only [eval, h, ↓reduceDIte, LinearMap.sum_apply, LinearMap.smul_apply]
    change (∑ e : KUnit m u w, coeff f e • matrixUnitMap (k := k) e x) j γ = _
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [← Equiv.sum_comp (kUnitEquivSigma m u w).symm]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, kUnitEquivSigma, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl (fun α _ ↦ ?_)
      rw [Finset.sum_eq_single γ]
      · simp [matrixUnitMap]
      · intro γ' _ hγ'
        simp [matrixUnitMap, hγ']
      · intro hm'; exact absurd (Finset.mem_univ γ) hm'
    · intro i _ hi
      apply Finset.sum_eq_zero; intro α _
      apply Finset.sum_eq_zero; intro γ' _
      simp [matrixUnitMap, hi]
    · intro hm'; exact absurd (Finset.mem_univ j) hm'
  · rw [eval_eq_zero_of_not_lt _ h]
    symm
    apply Finset.sum_eq_zero; intro α _
    rw [coeff_eq_zero_of_not_lt h, zero_smul]

/-- `KLinMap.eval` commutes with `KRepIso`. -/
lemma eval_comm_of_iso {Y X : KRep k m} (e : KRepIso Y X) {u w : Vertex}
    (f : KLinMap k m u w) :
    (e.equiv w).toLinearMap.comp (eval Y f) = (eval X f).comp (e.equiv u).toLinearMap := by
  by_cases h : level u < level w
  · apply LinearMap.ext; intro y
    simp only [eval, h, ↓reduceDIte, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl (fun u' _ ↦ ?_)
    have hc := LinearMap.congr_fun (e.comm h u') y
    simp only [LinearMap.comp_apply] at hc
    exact congrArg (coeff f u' • ·) hc
  · simp [eval_eq_zero_of_not_lt _ h]

end KLinMap

/-! ## Section 2: Three-term `K`-diagrams `ThreeTermKTest` and exactness -/

/-- A finite three-term diagram `D₀ → D₁ → D₂` of vertex sums in `K` with strictly increasing
level arrows and exact vanishing `f₂ ∘ f₁ = 0` in `K`. -/
structure ThreeTermKTest (k : Type u) [Field k] (m : ℕ) where
  I₀ : Type
  [fintype₀ : Fintype I₀]
  [decEq₀ : DecidableEq I₀]
  I₁ : Type
  [fintype₁ : Fintype I₁]
  [decEq₁ : DecidableEq I₁]
  I₂ : Type
  [fintype₂ : Fintype I₂]
  [decEq₂ : DecidableEq I₂]
  v₀ : I₀ → Vertex
  v₁ : I₁ → Vertex
  v₂ : I₂ → Vertex
  f₁ : ∀ (a : I₀) (b : I₁), KLinMap k m (v₀ a) (v₁ b)
  f₂ : ∀ (b : I₁) (c : I₂), KLinMap k m (v₁ b) (v₂ c)
  comp_eq_zero : ∀ (a : I₀) (c : I₂), ∑ b : I₁, KLinMap.comp (f₁ a b) (f₂ b c) = 0

attribute [instance]
  ThreeTermKTest.fintype₀ ThreeTermKTest.decEq₀
  ThreeTermKTest.fintype₁ ThreeTermKTest.decEq₁
  ThreeTermKTest.fintype₂ ThreeTermKTest.decEq₂

namespace ThreeTermKTest

variable {k : Type u} [Field k] {m : ℕ}

/-- First differential `D₀(X) →ₗ[k] D₁(X)` evaluated on a `K`-representation `X`. -/
def eval₁ (T : ThreeTermKTest k m) (X : KRep k m) :
    (∀ a : T.I₀, X.X (T.v₀ a)) →ₗ[k] (∀ b : T.I₁, X.X (T.v₁ b)) where
  toFun x b := ∑ a : T.I₀, KLinMap.eval X (T.f₁ a b) (x a)
  map_add' x y := by
    funext b
    simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext b
    simp [map_smul, Finset.smul_sum]

/-- Second differential `D₁(X) →ₗ[k] D₂(X)` evaluated on a `K`-representation `X`. -/
def eval₂ (T : ThreeTermKTest k m) (X : KRep k m) :
    (∀ b : T.I₁, X.X (T.v₁ b)) →ₗ[k] (∀ c : T.I₂, X.X (T.v₂ c)) where
  toFun y c := ∑ b : T.I₁, KLinMap.eval X (T.f₂ b c) (y b)
  map_add' x y := by
    funext c
    simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext d
    simp [map_smul, Finset.smul_sum]

/-- The evaluated sequence is always a complex: `eval₂ X ∘ eval₁ X = 0`. -/
lemma eval₂_comp_eval₁ (T : ThreeTermKTest k m) (X : KRep k m) :
    (T.eval₂ X).comp (T.eval₁ X) = 0 := by
  apply LinearMap.ext; intro x
  funext c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, eval₁, eval₂,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  have h0 : ∑ b : T.I₁, KLinMap.eval X (T.f₂ b c) (KLinMap.eval X (T.f₁ a b) (x a)) =
      KLinMap.eval X (∑ b : T.I₁, KLinMap.comp (T.f₁ a b) (T.f₂ b c)) (x a) := by
    rw [KLinMap.eval_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun b _ ↦ ?_)
    rw [KLinMap.eval_comp, LinearMap.comp_apply]
  rw [h0, T.comp_eq_zero a c, KLinMap.eval_zero, LinearMap.zero_apply]

/-- Exactness at the middle term `D₁(X)`. -/
def IsExactAtMid (T : ThreeTermKTest k m) (X : KRep k m) : Prop :=
  LinearMap.range (T.eval₁ X) = LinearMap.ker (T.eval₂ X)

/-- Short exactness of `0 → D₀(X) → D₁(X) → D₂(X) → 0`. -/
def IsShortExact (T : ThreeTermKTest k m) (X : KRep k m) : Prop :=
  Function.Injective (T.eval₁ X) ∧ Function.Surjective (T.eval₂ X) ∧ T.IsExactAtMid X

/-- Middle exactness is preserved along any `K`-representation isomorphism. -/
lemma isExactAtMid_of_iso (T : ThreeTermKTest k m) {Y X : KRep k m} (e : KRepIso Y X)
    (hY : T.IsExactAtMid Y) : T.IsExactAtMid X := by
  let e₀ : (∀ a : T.I₀, Y.X (T.v₀ a)) ≃ₗ[k] (∀ a : T.I₀, X.X (T.v₀ a)) :=
    LinearEquiv.piCongrRight (fun a ↦ e.equiv (T.v₀ a))
  let e₁ : (∀ b : T.I₁, Y.X (T.v₁ b)) ≃ₗ[k] (∀ b : T.I₁, X.X (T.v₁ b)) :=
    LinearEquiv.piCongrRight (fun b ↦ e.equiv (T.v₁ b))
  let e₂ : (∀ c : T.I₂, Y.X (T.v₂ c)) ≃ₗ[k] (∀ c : T.I₂, X.X (T.v₂ c)) :=
    LinearEquiv.piCongrRight (fun c ↦ e.equiv (T.v₂ c))
  have hcomm₁ : ∀ x, e₁ (T.eval₁ Y x) = T.eval₁ X (e₀ x) := by
    intro x; funext b
    change e.equiv (T.v₁ b) (∑ a : T.I₀, KLinMap.eval Y (T.f₁ a b) (x a)) =
      ∑ a : T.I₀, KLinMap.eval X (T.f₁ a b) (e.equiv (T.v₀ a) (x a))
    rw [map_sum]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    have hc := LinearMap.congr_fun (KLinMap.eval_comm_of_iso e (T.f₁ a b)) (x a)
    simpa [LinearMap.comp_apply] using hc
  have hcomm₂ : ∀ y, e₂ (T.eval₂ Y y) = T.eval₂ X (e₁ y) := by
    intro y; funext c
    change e.equiv (T.v₂ c) (∑ b : T.I₁, KLinMap.eval Y (T.f₂ b c) (y b)) =
      ∑ b : T.I₁, KLinMap.eval X (T.f₂ b c) (e.equiv (T.v₁ b) (y b))
    rw [map_sum]
    refine Finset.sum_congr rfl (fun b _ ↦ ?_)
    have hc := LinearMap.congr_fun (KLinMap.eval_comm_of_iso e (T.f₂ b c)) (y b)
    simpa [LinearMap.comp_apply] using hc
  ext z
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    have hz := LinearMap.congr_fun (T.eval₂_comp_eval₁ X) x
    simpa [LinearMap.comp_apply] using hz
  · intro hz
    have hy : e₁.symm z ∈ LinearMap.ker (T.eval₂ Y) := by
      rw [LinearMap.mem_ker]
      apply e₂.injective
      rw [hcomm₂, LinearEquiv.apply_symm_apply, hz, map_zero]
    rw [← hY, LinearMap.mem_range] at hy
    rcases hy with ⟨x, hx⟩
    refine ⟨e₀ x, ?_⟩
    rw [← hcomm₁, hx, LinearEquiv.apply_symm_apply]

end ThreeTermKTest

/-! ## Section 3: Pure-matching constructor `PureMatching` → `ThreeTermKTest` -/

/-- A label-by-label pure coordinate matching `S₀ i ⊕ S₂ i ≃ S₁ i` with strictly increasing
levels on both sides. -/
structure PureMatching (m : ℕ) where
  I₀ : Type
  [fintype₀ : Fintype I₀]
  [decEq₀ : DecidableEq I₀]
  I₁ : Type
  [fintype₁ : Fintype I₁]
  [decEq₁ : DecidableEq I₁]
  I₂ : Type
  [fintype₂ : Fintype I₂]
  [decEq₂ : DecidableEq I₂]
  v₀ : I₀ → Vertex
  v₁ : I₁ → Vertex
  v₂ : I₂ → Vertex
  equiv : ∀ i : Vertex,
    (Σ a : I₀, CoordIdx m (v₀ a) i) ⊕ (Σ c : I₂, CoordIdx m (v₂ c) i) ≃
      (Σ b : I₁, CoordIdx m (v₁ b) i)
  level_left : ∀ (i : Vertex) (x : Σ a : I₀, CoordIdx m (v₀ a) i),
    level (v₀ x.1) < level (v₁ (equiv i (Sum.inl x)).1)
  level_right : ∀ (i : Vertex) (z : Σ c : I₂, CoordIdx m (v₂ c) i),
    level (v₁ (equiv i (Sum.inr z)).1) < level (v₂ z.1)

attribute [instance]
  PureMatching.fintype₀ PureMatching.decEq₀
  PureMatching.fintype₁ PureMatching.decEq₁
  PureMatching.fintype₂ PureMatching.decEq₂

namespace PureMatching

variable {m : ℕ}

/-- First differential entry of a pure-matching test. -/
def f₁ (M : PureMatching m) (k : Type u) [Field k] (a : M.I₀) (b : M.I₁) :
    KLinMap k m (M.v₀ a) (M.v₁ b) :=
  if h : level (M.v₀ a) < level (M.v₁ b) then
    KLinMap.ofFinsupp h
      (Finsupp.equivFunOnFinite.symm fun e : KUnit m (M.v₀ a) (M.v₁ b) ↦
        if M.equiv e.label (Sum.inl ⟨a, e.srcCoord⟩) = ⟨b, e.dstCoord⟩ then (1 : k) else 0)
  else 0

/-- Second differential entry of a pure-matching test. -/
def f₂ (M : PureMatching m) (k : Type u) [Field k] (b : M.I₁) (c : M.I₂) :
    KLinMap k m (M.v₁ b) (M.v₂ c) :=
  if h : level (M.v₁ b) < level (M.v₂ c) then
    KLinMap.ofFinsupp h
      (Finsupp.equivFunOnFinite.symm fun e : KUnit m (M.v₁ b) (M.v₂ c) ↦
        if M.equiv e.label (Sum.inr ⟨c, e.dstCoord⟩) = ⟨b, e.srcCoord⟩ then (1 : k) else 0)
  else 0

lemma coeff_f₁ (M : PureMatching m) (k : Type u) [Field k]
    (a : M.I₀) (b : M.I₁) (e : KUnit m (M.v₀ a) (M.v₁ b)) :
    KLinMap.coeff (M.f₁ k a b) e =
      if M.equiv e.label (Sum.inl ⟨a, e.srcCoord⟩) = ⟨b, e.dstCoord⟩ then (1 : k) else 0 := by
  unfold f₁
  by_cases h : level (M.v₀ a) < level (M.v₁ b)
  · simp [h]
  · simp only [h, ↓reduceDIte, KLinMap.coeff_zero]
    split_ifs with he
    · exfalso
      have hlt := M.level_left e.label ⟨a, e.srcCoord⟩
      rw [he] at hlt
      exact h hlt
    · rfl

lemma coeff_f₂ (M : PureMatching m) (k : Type u) [Field k]
    (b : M.I₁) (c : M.I₂) (e : KUnit m (M.v₁ b) (M.v₂ c)) :
    KLinMap.coeff (M.f₂ k b c) e =
      if M.equiv e.label (Sum.inr ⟨c, e.dstCoord⟩) = ⟨b, e.srcCoord⟩ then (1 : k) else 0 := by
  unfold f₂
  by_cases h : level (M.v₁ b) < level (M.v₂ c)
  · simp [h]
  · simp only [h, ↓reduceDIte, KLinMap.coeff_zero]
    split_ifs with he
    · exfalso
      have hlt := M.level_right e.label ⟨c, e.dstCoord⟩
      rw [he] at hlt
      exact h hlt
    · rfl

/-- The three-term `K`-test determined by a `PureMatching`. Every matrix entry is a `{0, 1}`
sum of `K`-units corresponding to the matched coordinate pairs. -/
abbrev toTest (M : PureMatching m) (k : Type u) [Field k] : ThreeTermKTest k m where
  I₀ := M.I₀
  I₁ := M.I₁
  I₂ := M.I₂
  v₀ := M.v₀
  v₁ := M.v₁
  v₂ := M.v₂
  f₁ := M.f₁ k
  f₂ := M.f₂ k
  comp_eq_zero a c := by
    apply Finset.sum_eq_zero
    intro b _
    apply KLinMap.ext_coeff
    intro e
    rw [KLinMap.coeff_comp, KLinMap.coeff_zero]
    apply Finset.sum_eq_zero
    intro β _
    rw [coeff_f₁, coeff_f₂]
    split_ifs with he1 he2
    · exfalso
      have hinj := (M.equiv e.label).injective (he1.trans he2.symm)
      cases hinj
    · simp
    · simp
    · simp

lemma toTest_eval₁_apply (M : PureMatching m) {k : Type u} [Field k] (X : KRep k m)
    (x : ∀ a : M.I₀, X.X (M.v₀ a)) (b : M.I₁) :
    (M.toTest k).eval₁ X x b = ∑ a : M.I₀, KLinMap.eval X (M.f₁ k a b) (x a) := rfl

lemma toTest_eval₂_apply (M : PureMatching m) {k : Type u} [Field k] (X : KRep k m)
    (y : ∀ b : M.I₁, X.X (M.v₁ b)) (c : M.I₂) :
    (M.toTest k).eval₂ X y c = ∑ b : M.I₁, KLinMap.eval X (M.f₂ k b c) (y b) := rfl

/-- Explicit coordinate formula for `eval₁` of a pure-matching test on `matrixDiag`. -/
lemma eval₁_matrixDiag_apply (M : PureMatching m) (k : Type u) [Field k]
    (L : Vertex → Type u) [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    (x : ∀ a : M.I₀, MatrixSpace m L (M.v₀ a))
    (b : M.I₁) (j : Vertex) (β : CoordIdx m (M.v₁ b) j) :
    ((M.toTest k).eval₁ (matrixDiag k m L) x) b j β =
      match (M.equiv j).symm ⟨b, β⟩ with
      | Sum.inl ⟨a, α⟩ => x a j α
      | Sum.inr _ => 0 := by
  change (∑ a : M.I₀, KLinMap.eval (matrixDiag k m L) (M.f₁ k a b) (x a)) j β = _
  rw [Finset.sum_apply, Finset.sum_apply]
  have hterm : ∀ a : M.I₀,
      KLinMap.eval (matrixDiag k m L) (M.f₁ k a b) (x a) j β =
        ∑ α : CoordIdx m (M.v₀ a) j,
          (if M.equiv j (Sum.inl ⟨a, α⟩) = ⟨b, β⟩ then (1 : k) else 0) • x a j α := by
    intro a
    rw [KLinMap.eval_matrixDiag_apply]
    refine Finset.sum_congr rfl (fun α _ ↦ ?_)
    rw [coeff_f₁]
  simp_rw [hterm]
  have hsig :
      (∑ a : M.I₀, ∑ α : CoordIdx m (M.v₀ a) j,
        (if M.equiv j (Sum.inl ⟨a, α⟩) = ⟨b, β⟩ then (1 : k) else 0) • x a j α) =
      ∑ q : (Σ a : M.I₀, CoordIdx m (M.v₀ a) j),
        (if M.equiv j (Sum.inl q) = ⟨b, β⟩ then (1 : k) else 0) • x q.1 j q.2 :=
    (Fintype.sum_sigma fun q : Σ a : M.I₀, CoordIdx m (M.v₀ a) j ↦
      (if M.equiv j (Sum.inl q) = ⟨b, β⟩ then (1 : k) else 0) • x q.1 j q.2).symm
  rw [hsig]
  cases hsym : (M.equiv j).symm ⟨b, β⟩ with
  | inl p =>
    rcases p with ⟨a₀, α₀⟩
    have heq : M.equiv j (Sum.inl ⟨a₀, α₀⟩) = ⟨b, β⟩ := by
      have h := (M.equiv j).apply_symm_apply ⟨b, β⟩
      rw [hsym] at h
      exact h
    rw [Finset.sum_eq_single (⟨a₀, α₀⟩ : Σ a : M.I₀, CoordIdx m (M.v₀ a) j)]
    · simp [heq]
    · intro q _ hq
      have hne : M.equiv j (Sum.inl q) ≠ ⟨b, β⟩ := by
        intro hq'
        apply hq
        have hinj := (M.equiv j).injective (hq'.trans heq.symm)
        exact Sum.inl.inj hinj
      simp [hne]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  | inr r =>
    have heq : M.equiv j (Sum.inr r) = ⟨b, β⟩ := by
      have h := (M.equiv j).apply_symm_apply ⟨b, β⟩
      rw [hsym] at h
      exact h
    apply Finset.sum_eq_zero
    intro q _
    have hne : M.equiv j (Sum.inl q) ≠ ⟨b, β⟩ := by
      intro hq'
      have hinj := (M.equiv j).injective (hq'.trans heq.symm)
      cases hinj
    simp [hne]

/-- Explicit coordinate formula for `eval₂` of a pure-matching test on `matrixDiag`. -/
lemma eval₂_matrixDiag_apply (M : PureMatching m) (k : Type u) [Field k]
    (L : Vertex → Type u) [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    (y : ∀ b : M.I₁, MatrixSpace m L (M.v₁ b))
    (c : M.I₂) (j : Vertex) (γ : CoordIdx m (M.v₂ c) j) :
    ((M.toTest k).eval₂ (matrixDiag k m L) y) c j γ =
      let p := M.equiv j (Sum.inr ⟨c, γ⟩)
      y p.1 j p.2 := by
  change (∑ b : M.I₁, KLinMap.eval (matrixDiag k m L) (M.f₂ k b c) (y b)) j γ = _
  rw [Finset.sum_apply, Finset.sum_apply]
  have hterm : ∀ b : M.I₁,
      KLinMap.eval (matrixDiag k m L) (M.f₂ k b c) (y b) j γ =
        ∑ β : CoordIdx m (M.v₁ b) j,
          (if M.equiv j (Sum.inr ⟨c, γ⟩) = ⟨b, β⟩ then (1 : k) else 0) • y b j β := by
    intro b
    rw [KLinMap.eval_matrixDiag_apply]
    refine Finset.sum_congr rfl (fun β _ ↦ ?_)
    rw [coeff_f₂]
  simp_rw [hterm]
  have hsig :
      (∑ b : M.I₁, ∑ β : CoordIdx m (M.v₁ b) j,
        (if M.equiv j (Sum.inr ⟨c, γ⟩) = ⟨b, β⟩ then (1 : k) else 0) • y b j β) =
      ∑ q : (Σ b : M.I₁, CoordIdx m (M.v₁ b) j),
        (if M.equiv j (Sum.inr ⟨c, γ⟩) = q then (1 : k) else 0) • y q.1 j q.2 :=
    (Fintype.sum_sigma fun q : Σ b : M.I₁, CoordIdx m (M.v₁ b) j ↦
      (if M.equiv j (Sum.inr ⟨c, γ⟩) = q then (1 : k) else 0) • y q.1 j q.2).symm
  rw [hsig]
  set p := M.equiv j (Sum.inr ⟨c, γ⟩)
  rw [Finset.sum_eq_single p]
  · simp [p]
  · intro q _ hq
    have hne : p ≠ q := Ne.symm hq
    simp [p, hne]
  · intro hm'; exact absurd (Finset.mem_univ p) hm'

/-- Every pure-matching test is short exact on every matrix diagram `matrixDiag k m L`. -/
theorem toTest_shortExact_matrixDiag (M : PureMatching m) (k : Type u) [Field k]
    (L : Vertex → Type u) [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)] :
    (M.toTest k).IsShortExact (matrixDiag k m L) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Injective eval₁
    intro x₁ x₂ hx
    funext a j α
    set p := M.equiv j (Sum.inl ⟨a, α⟩)
    have h := congrFun (congrFun (congrFun hx p.1) j) p.2
    rw [M.eval₁_matrixDiag_apply, M.eval₁_matrixDiag_apply] at h
    have hsym : (M.equiv j).symm p = Sum.inl ⟨a, α⟩ := (M.equiv j).symm_apply_apply _
    simpa [hsym] using h
  · -- Surjective eval₂
    intro w
    refine ⟨fun b j β ↦
      match (M.equiv j).symm ⟨b, β⟩ with
      | Sum.inl _ => 0
      | Sum.inr ⟨c, γ⟩ => w c j γ, ?_⟩
    funext c j γ
    rw [M.eval₂_matrixDiag_apply]
    dsimp only
    rw [(M.equiv j).symm_apply_apply]
  · -- Exact at mid
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      have h := LinearMap.congr_fun ((M.toTest k).eval₂_comp_eval₁ (matrixDiag k m L)) x
      simpa [LinearMap.comp_apply] using h
    · intro hy
      refine ⟨fun a j α ↦
        let p := M.equiv j (Sum.inl ⟨a, α⟩)
        y p.1 j p.2, ?_⟩
      funext b j β
      rw [M.eval₁_matrixDiag_apply]
      cases hsym : (M.equiv j).symm ⟨b, β⟩ with
      | inl q =>
        rcases q with ⟨a, α⟩
        dsimp only
        have heq : M.equiv j (Sum.inl ⟨a, α⟩) = ⟨b, β⟩ := by
          have h := (M.equiv j).apply_symm_apply ⟨b, β⟩
          rw [hsym] at h
          exact h
        rw [heq]
      | inr r =>
        rcases r with ⟨c, γ⟩
        have hyc := congrFun (congrFun (congrFun hy c) j) γ
        rw [M.eval₂_matrixDiag_apply] at hyc
        have heq : M.equiv j (Sum.inr ⟨c, γ⟩) = ⟨b, β⟩ := by
          have h := (M.equiv j).apply_symm_apply ⟨b, β⟩
          rw [hsym] at h
          exact h
        dsimp only at hyc
        rw [heq] at hyc
        exact hyc.symm

end PureMatching

/-! ## Section 4: The 6-way unreserved matching lemma -/

section SixWay

/-- Splitting `Fin n ≃ Fin a ⊕ Fin b` when `a + b = n`. -/
def finEquivSum {n : ℕ} (a b : ℕ) (h : a + b = n) : Fin n ≃ Fin a ⊕ Fin b :=
  (finCongr h.symm).trans finSumFinEquiv.symm

/-- Given seven finite sets `P₀, M₀, M₂, T₂, P₁, M₁, T₁` satisfying the five cardinality
bounds of the three-term completion table, construct a bijection
`(P₀ ⊕ M₀) ⊕ (M₂ ⊕ T₂) ≃ P₁ ⊕ M₁ ⊕ T₁` that only matches strictly level-increasing pairs:
`P₀ → M₁ ⊕ T₁`, `M₀ → T₁`, `M₂ ← P₁`, and `T₂ ← P₁ ⊕ M₁`. -/
def sixWayEquiv {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁) :
    (P₀ ⊕ M₀) ⊕ (M₂ ⊕ T₂) ≃ P₁ ⊕ M₁ ⊕ T₁ :=
  let u₀ := Fintype.card P₀
  let c := Fintype.card M₀
  let d := Fintype.card M₂
  let w₂ := Fintype.card T₂
  let u₁ := Fintype.card P₁
  let m₁ := Fintype.card M₁
  let w₁ := Fintype.card T₁
  let a₁ := c
  let a₂ := w₁ - c
  let a₃ := u₀ + c - w₁
  let b₁ := d
  let b₂ := u₁ - d
  let b₃ := w₂ + d - u₁
  let eP₀ : P₀ ≃ Fin a₂ ⊕ Fin a₃ := (Fintype.equivFin P₀).trans (finEquivSum a₂ a₃ (by omega))
  let eM₀ : M₀ ≃ Fin a₁ := Fintype.equivFin M₀
  let eM₂ : M₂ ≃ Fin b₁ := Fintype.equivFin M₂
  let eT₂ : T₂ ≃ Fin b₂ ⊕ Fin b₃ := (Fintype.equivFin T₂).trans (finEquivSum b₂ b₃ (by omega))
  let eP₁ : P₁ ≃ Fin b₁ ⊕ Fin b₂ := (Fintype.equivFin P₁).trans (finEquivSum b₁ b₂ (by omega))
  let eM₁ : M₁ ≃ Fin a₃ ⊕ Fin b₃ := (Fintype.equivFin M₁).trans (finEquivSum a₃ b₃ (by omega))
  let eT₁ : T₁ ≃ Fin a₁ ⊕ Fin a₂ := (Fintype.equivFin T₁).trans (finEquivSum a₁ a₂ (by omega))
  let core :
      ((Fin a₂ ⊕ Fin a₃) ⊕ Fin a₁) ⊕ (Fin b₁ ⊕ (Fin b₂ ⊕ Fin b₃)) ≃
        (Fin b₁ ⊕ Fin b₂) ⊕ (Fin a₃ ⊕ Fin b₃) ⊕ (Fin a₁ ⊕ Fin a₂) :=
    { toFun := fun x ↦
        match x with
        | Sum.inl (Sum.inl (Sum.inl y)) => Sum.inr (Sum.inr (Sum.inr y))
        | Sum.inl (Sum.inl (Sum.inr y)) => Sum.inr (Sum.inl (Sum.inl y))
        | Sum.inl (Sum.inr y) => Sum.inr (Sum.inr (Sum.inl y))
        | Sum.inr (Sum.inl y) => Sum.inl (Sum.inl y)
        | Sum.inr (Sum.inr (Sum.inl y)) => Sum.inl (Sum.inr y)
        | Sum.inr (Sum.inr (Sum.inr y)) => Sum.inr (Sum.inl (Sum.inr y))
      invFun := fun z ↦
        match z with
        | Sum.inl (Sum.inl y) => Sum.inr (Sum.inl y)
        | Sum.inl (Sum.inr y) => Sum.inr (Sum.inr (Sum.inl y))
        | Sum.inr (Sum.inl (Sum.inl y)) => Sum.inl (Sum.inl (Sum.inr y))
        | Sum.inr (Sum.inl (Sum.inr y)) => Sum.inr (Sum.inr (Sum.inr y))
        | Sum.inr (Sum.inr (Sum.inl y)) => Sum.inl (Sum.inr y)
        | Sum.inr (Sum.inr (Sum.inr y)) => Sum.inl (Sum.inl (Sum.inl y))
      left_inv := by rintro (((y | y) | y) | (y | (y | y))) <;> rfl
      right_inv := by rintro ((y | y) | ((y | y) | (y | y))) <;> rfl }
  ((eP₀.sumCongr eM₀).sumCongr (eM₂.sumCongr eT₂)).trans
    (core.trans (eP₁.symm.sumCongr (eM₁.symm.sumCongr eT₁.symm)))

lemma sixWayEquiv_P0 {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : P₀) :
    ∃ y : M₁ ⊕ T₁, sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inl (Sum.inl x)) = Sum.inr y := by
  simp only [sixWayEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk]
  cases h : finEquivSum (Fintype.card T₁ - Fintype.card M₀)
      (Fintype.card P₀ + Fintype.card M₀ - Fintype.card T₁) (by omega)
      (Fintype.equivFin P₀ x) with
  | inl y => exact ⟨Sum.inr _, rfl⟩
  | inr y => exact ⟨Sum.inl _, rfl⟩

lemma sixWayEquiv_M0 {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : M₀) :
    ∃ y : T₁, sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inr y) :=
  ⟨_, rfl⟩

lemma sixWayEquiv_M2 {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : M₂) :
    ∃ y : P₁, sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inr (Sum.inl x)) = Sum.inl y :=
  ⟨_, rfl⟩

lemma sixWayEquiv_T2 {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : T₂) :
    ∃ y : P₁ ⊕ M₁,
      sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inr (Sum.inr x)) =
        match y with
        | Sum.inl p => Sum.inl p
        | Sum.inr m1 => Sum.inr (Sum.inl m1) := by
  simp only [sixWayEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_mk]
  cases h : finEquivSum (Fintype.card P₁ - Fintype.card M₂)
      (Fintype.card T₂ + Fintype.card M₂ - Fintype.card P₁) (by omega)
      (Fintype.equivFin T₂ x) with
  | inl y => exact ⟨Sum.inl _, rfl⟩
  | inr y => exact ⟨Sum.inr _, rfl⟩

lemma sixWayEquiv_P0_ne_inl {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : P₀) (p : P₁) :
    sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inl (Sum.inl x)) ≠ Sum.inl p := by
  obtain ⟨y, hy⟩ := sixWayEquiv_P0 hc hw₁ hd hu₁ hbal x
  rw [hy]; simp

def sixWayEquiv_M0_out {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : M₀) : T₁ :=
  (sixWayEquiv_M0 hc hw₁ hd hu₁ hbal x).choose

lemma sixWayEquiv_M0_val {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : M₀) :
    sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inl (Sum.inr x)) =
      Sum.inr (Sum.inr (sixWayEquiv_M0_out hc hw₁ hd hu₁ hbal x)) :=
  (sixWayEquiv_M0 hc hw₁ hd hu₁ hbal x).choose_spec

def sixWayEquiv_M2_out {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : M₂) : P₁ :=
  (sixWayEquiv_M2 hc hw₁ hd hu₁ hbal x).choose

lemma sixWayEquiv_M2_val {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : M₂) :
    sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inr (Sum.inl x)) =
      Sum.inl (sixWayEquiv_M2_out hc hw₁ hd hu₁ hbal x) :=
  (sixWayEquiv_M2 hc hw₁ hd hu₁ hbal x).choose_spec

lemma sixWayEquiv_T2_ne_inr_inr {P₀ M₀ M₂ T₂ P₁ M₁ T₁ : Type}
    [Fintype P₀] [Fintype M₀] [Fintype M₂] [Fintype T₂]
    [Fintype P₁] [Fintype M₁] [Fintype T₁]
    (hc : Fintype.card M₀ ≤ Fintype.card T₁)
    (hw₁ : Fintype.card T₁ ≤ Fintype.card P₀ + Fintype.card M₀)
    (hd : Fintype.card M₂ ≤ Fintype.card P₁)
    (hu₁ : Fintype.card P₁ ≤ Fintype.card T₂ + Fintype.card M₂)
    (hbal : Fintype.card P₀ + Fintype.card M₀ + Fintype.card T₂ + Fintype.card M₂ =
      Fintype.card P₁ + Fintype.card M₁ + Fintype.card T₁)
    (x : T₂) (t : T₁) :
    sixWayEquiv hc hw₁ hd hu₁ hbal (Sum.inr (Sum.inr x)) ≠ Sum.inr (Sum.inr t) := by
  obtain ⟨y | y, hy⟩ := sixWayEquiv_T2 hc hw₁ hd hu₁ hbal x <;> rw [hy] <;> simp

end SixWay

/-! ## Section 5: Multiplicity bounds and the 4 explicit three-term tests -/

/-- Universal multiplicity parameter `M = 3 * (m ^ 26 + 2)`, large enough for all 32 tests. -/
def bigM (m : ℕ) : ℕ := 3 * (m ^ 26 + 2)

lemma zCount_le (m : ℕ) (v : Vertex) : zCount m v ≤ m ^ 26 + 1 := by
  cases v <;> simp [zCount]

lemma card_coordIdx_p (m : ℕ) (i : Vertex) : Fintype.card (CoordIdx m .p i) = 1 := by
  simp [card_coordIdx, zCount]

lemma card_coordIdx_t (m : ℕ) (i : Vertex) :
    Fintype.card (CoordIdx m .t i) = 1 + if Vertex.t = i then 1 else 0 := by
  simp [card_coordIdx, zCount]

lemma card_coordIdx_o (m : ℕ) (i : Vertex) :
    Fintype.card (CoordIdx m .o i) = 1 + if Vertex.o = i then 1 else 0 := by
  simp [card_coordIdx, zCount]

lemma card_coordIdx_q (m : ℕ) (i : Vertex) :
    Fintype.card (CoordIdx m .q i) = 1 + if Vertex.q = i then 1 else 0 := by
  simp [card_coordIdx, zCount]

lemma card_coordIdx_mid_le (m : ℕ) (v i : Vertex) :
    Fintype.card (CoordIdx m v i) ≤ zCount m v + 1 := by
  rw [card_coordIdx]
  split_ifs <;> omega

/-- Equivalence splitting a sigma type over a sum type. -/
def sigmaSumEquiv {α β : Type*} (P : α ⊕ β → Type*) :
    (Σ x : α ⊕ β, P x) ≃ (Σ a : α, P (Sum.inl a)) ⊕ (Σ b : β, P (Sum.inr b)) where
  toFun
    | ⟨Sum.inl a, p⟩ => Sum.inl ⟨a, p⟩
    | ⟨Sum.inr b, p⟩ => Sum.inr ⟨b, p⟩
  invFun
    | Sum.inl ⟨a, p⟩ => ⟨Sum.inl a, p⟩
    | Sum.inr ⟨b, p⟩ => ⟨Sum.inr b, p⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, _⟩ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Vertex assignment on `Fin (3 * M) ⊕ Fin (3 * M)` sending left to `o` and right to `q`. -/
abbrev oqVertex (M : ℕ) : Fin (3 * M) ⊕ Fin (3 * M) → Vertex
  | Sum.inl _ => .o
  | Sum.inr _ => .q

lemma oqVertex_ne_p (M : ℕ) (x : Fin (3 * M) ⊕ Fin (3 * M)) : oqVertex M x ≠ .p := by
  cases x <;> simp [oqVertex]

lemma oqVertex_ne_t (M : ℕ) (x : Fin (3 * M) ⊕ Fin (3 * M)) : oqVertex M x ≠ .t := by
  cases x <;> simp [oqVertex]

lemma card_oq_bounds (m : ℕ) (i : Vertex) :
    6 * bigM m ≤
      Fintype.card (Σ a : Fin (3 * bigM m) ⊕ Fin (3 * bigM m),
        CoordIdx m (oqVertex (bigM m) a) i) ∧
    Fintype.card (Σ a : Fin (3 * bigM m) ⊕ Fin (3 * bigM m),
        CoordIdx m (oqVertex (bigM m) a) i) ≤ 9 * bigM m := by
  let e : (Σ a : Fin (3 * bigM m) ⊕ Fin (3 * bigM m), CoordIdx m (oqVertex (bigM m) a) i) ≃
      (Fin (3 * bigM m) × CoordIdx m .o i) ⊕ (Fin (3 * bigM m) × CoordIdx m .q i) :=
    { toFun
        | ⟨Sum.inl a, α⟩ => Sum.inl (a, α)
        | ⟨Sum.inr a, α⟩ => Sum.inr (a, α)
      invFun
        | Sum.inl (a, α) => ⟨Sum.inl a, α⟩
        | Sum.inr (a, α) => ⟨Sum.inr a, α⟩
      left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
      right_inv | Sum.inl (_, _) => rfl | Sum.inr (_, _) => rfl }
  have heq :
      Fintype.card (Σ a : Fin (3 * bigM m) ⊕ Fin (3 * bigM m),
        CoordIdx m (oqVertex (bigM m) a) i) =
      3 * bigM m * Fintype.card (CoordIdx m .o i) +
      3 * bigM m * Fintype.card (CoordIdx m .q i) := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin]
  rw [heq, card_coordIdx_o, card_coordIdx_q]
  by_cases ho : Vertex.o = i
  · subst ho
    have hq : Vertex.q ≠ Vertex.o := by decide
    simp [hq]; omega
  · by_cases hq : Vertex.q = i
    · subst hq
      simp [ho]; omega
    · simp [ho, hq]; omega

lemma card_compl_of_equiv {α R : Type} [Fintype α] [Fintype R]
    (P : α → Prop) [DecidablePred P] (e : { x : α // P x } ≃ R) :
    Fintype.card { x : α // ¬ P x } + Fintype.card R = Fintype.card α := by
  rw [← Fintype.card_congr e, add_comm, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl P)

lemma card_sigma_unit_sum {β : Type} [Fintype β] (P : Unit ⊕ β → Type)
    [∀ x, Fintype (P x)] :
    Fintype.card (Σ x : Unit ⊕ β, P x) =
      Fintype.card (P (Sum.inl ())) + Fintype.card (Σ b : β, P (Sum.inr b)) := by
  rw [Fintype.card_congr (sigmaSumEquiv P), Fintype.card_sum]
  simp

/-! ### Test 1: `tRow` surjectivity -/

section TRowTest

abbrev TRowP0 (m : ℕ) := Bool ⊕ Fin (15 * bigM m)
abbrev TRowM0 (m : ℕ) := Fin (3 * bigM m) ⊕ Fin (3 * bigM m)
abbrev TRowM2 (m : ℕ) := Fin (3 * bigM m) ⊕ Fin (3 * bigM m)
abbrev TRowT2 (m : ℕ) := Unit ⊕ Fin (10 * bigM m)

abbrev TRowI0 (m : ℕ) := TRowP0 m ⊕ TRowM0 m
abbrev TRowI2 (m : ℕ) := TRowM2 m ⊕ TRowT2 m
abbrev TRowI1 (m : ℕ) := TRowI0 m ⊕ TRowI2 m

abbrev tRowV0 (m : ℕ) : TRowI0 m → Vertex
  | Sum.inl _ => .p
  | Sum.inr a => oqVertex (bigM m) a

abbrev tRowV2 (m : ℕ) : TRowI2 m → Vertex
  | Sum.inl a => oqVertex (bigM m) a
  | Sum.inr _ => .t

abbrev tRowV1 (m : ℕ) : TRowI1 m → Vertex
  | Sum.inl a => tRowV0 m a
  | Sum.inr c => tRowV2 m c

abbrev tRowTStar (m : ℕ) : TRowI1 m := Sum.inr (Sum.inr (Sum.inl ()))
abbrev tRowP1 (m : ℕ) : TRowI0 m := Sum.inl (Sum.inl false)
abbrev tRowP2 (m : ℕ) : TRowI0 m := Sum.inl (Sum.inl true)

def tRowResP0Pred (m : ℕ) (i : Vertex) :
    (Σ _a : TRowP0 m, CoordIdx m .p i) → Prop
  | ⟨Sum.inl false, _⟩ => True
  | ⟨Sum.inl true, _⟩ => i = .t
  | ⟨Sum.inr _, _⟩ => False

instance instDecTRowResP0 (m : ℕ) (i : Vertex) : DecidablePred (tRowResP0Pred m i) := by
  rintro ⟨a, _⟩
  cases a with
  | inl b => cases b <;> dsimp [tRowResP0Pred] <;> infer_instance
  | inr _ => dsimp [tRowResP0Pred]; infer_instance

def tRowResEquiv (m : ℕ) (i : Vertex) :
    { x : Σ _a : TRowP0 m, CoordIdx m .p i // tRowResP0Pred m i x } ≃ CoordIdx m .t i where
  toFun
    | ⟨⟨Sum.inl false, _⟩, _⟩ => .common ()
    | ⟨⟨Sum.inl true, _⟩, h⟩ => .extra h.symm (by decide)
    | ⟨⟨Sum.inr _, _⟩, h⟩ => False.elim h
  invFun
    | .common () => ⟨⟨Sum.inl false, .common ()⟩, trivial⟩
    | .extra hti _ => ⟨⟨Sum.inl true, .common ()⟩, hti.symm⟩
  left_inv := by
    rintro ⟨⟨a, α⟩, h⟩
    cases a with
    | inl b =>
      cases b
      · rw [coordIdx_p_eq α]
      · rw [coordIdx_p_eq α]
    | inr _ => exact False.elim h
  right_inv := by
    rintro (⟨⟩ | ⟨hti, _⟩) <;> rfl

/-- Label-`i` matching bijection for the `tRow` surjectivity test. -/
def tRowEquiv (m : ℕ) (i : Vertex) :
    (Σ a : TRowI0 m, CoordIdx m (tRowV0 m a) i) ⊕
    (Σ c : TRowI2 m, CoordIdx m (tRowV2 m c) i) ≃
    (Σ b : TRowI1 m, CoordIdx m (tRowV1 m b) i) :=
  let P0All := Σ _a : TRowP0 m, CoordIdx m .p i
  let R0 := { x : P0All // tRowResP0Pred m i x }
  let P0' := { x : P0All // ¬ tRowResP0Pred m i x }
  let M0 := Σ a : TRowM0 m, CoordIdx m (oqVertex (bigM m) a) i
  let M2 := Σ c : TRowM2 m, CoordIdx m (oqVertex (bigM m) c) i
  let T2 := Σ _c : TRowT2 m, CoordIdx m .t i
  let M1 := M0 ⊕ M2
  let R1 := CoordIdx m .t i
  let T1' := Σ _c : Fin (10 * bigM m), CoordIdx m .t i
  have hP0All : Fintype.card P0All = 2 + 15 * bigM m := by
    simp [P0All, TRowP0, card_coordIdx_p]
  have hR0 : Fintype.card P0' + Fintype.card R1 = 2 + 15 * bigM m := by
    rw [← hP0All]
    exact card_compl_of_equiv (tRowResP0Pred m i) (tRowResEquiv m i)
  have hM0 : 6 * bigM m ≤ Fintype.card M0 ∧ Fintype.card M0 ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hM2 : 6 * bigM m ≤ Fintype.card M2 ∧ Fintype.card M2 ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hR1 : Fintype.card R1 = 1 + if Vertex.t = i then 1 else 0 := card_coordIdx_t m i
  have hT1' : Fintype.card T1' = 10 * bigM m * Fintype.card R1 := by
    simp [T1', R1]
  have hT2 : Fintype.card T2 = Fintype.card R1 + 10 * bigM m * Fintype.card R1 := by
    rw [card_sigma_unit_sum (fun _ : TRowT2 m ↦ CoordIdx m .t i)]
    simp [R1]
  have hM1 : Fintype.card M1 = Fintype.card M0 + Fintype.card M2 := Fintype.card_sum
  have hM : 6 ≤ bigM m := by unfold bigM; omega
  have hrt : Fintype.card R1 = 1 ∨ Fintype.card R1 = 2 := by
    rw [hR1]; split_ifs <;> simp
  have hc : Fintype.card M0 ≤ Fintype.card T1' := by
    rcases hrt with h | h <;> rw [h] at hT1' <;> omega
  have hw₁ : Fintype.card T1' ≤ Fintype.card P0' + Fintype.card M0 := by
    rcases hrt with h | h <;> rw [h] at hT1' hR0 <;> omega
  have hd : Fintype.card M2 ≤ Fintype.card P0All := by omega
  have hu₁ : Fintype.card P0All ≤ Fintype.card T2 + Fintype.card M2 := by
    rcases hrt with h | h <;> rw [h] at hT2 <;> omega
  have hbal : Fintype.card P0' + Fintype.card M0 + Fintype.card T2 + Fintype.card M2 =
      Fintype.card P0All + Fintype.card M1 + Fintype.card T1' := by omega
  let sw : (P0' ⊕ M0) ⊕ (M2 ⊕ T2) ≃ P0All ⊕ M1 ⊕ T1' := sixWayEquiv hc hw₁ hd hu₁ hbal
  let leftE :
      (Σ a : TRowI0 m, CoordIdx m (tRowV0 m a) i) ⊕
      (Σ c : TRowI2 m, CoordIdx m (tRowV2 m c) i) ≃
      R0 ⊕ ((P0' ⊕ M0) ⊕ (M2 ⊕ T2)) :=
    { toFun
        | Sum.inl ⟨Sum.inl p, α⟩ =>
          if h : tRowResP0Pred m i ⟨p, α⟩ then Sum.inl ⟨⟨p, α⟩, h⟩
          else Sum.inr (Sum.inl (Sum.inl ⟨⟨p, α⟩, h⟩))
        | Sum.inl ⟨Sum.inr m0, α⟩ => Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩))
        | Sum.inr ⟨Sum.inl m2, α⟩ => Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩))
        | Sum.inr ⟨Sum.inr t2, α⟩ => Sum.inr (Sum.inr (Sum.inr ⟨t2, α⟩))
      invFun
        | Sum.inl ⟨⟨p, α⟩, _⟩ => Sum.inl ⟨Sum.inl p, α⟩
        | Sum.inr (Sum.inl (Sum.inl ⟨⟨p, α⟩, _⟩)) => Sum.inl ⟨Sum.inl p, α⟩
        | Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩)) => Sum.inl ⟨Sum.inr m0, α⟩
        | Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩)) => Sum.inr ⟨Sum.inl m2, α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨t2, α⟩)) => Sum.inr ⟨Sum.inr t2, α⟩
      left_inv := by
        rintro (⟨(p | m0), α⟩ | ⟨(m2 | t2), α⟩)
        · by_cases h : tRowResP0Pred m i ⟨p, α⟩ <;> simp [h]
        · rfl
        · rfl
        · rfl
      right_inv := by
        rintro (⟨⟨p, α⟩, h⟩ | ((⟨⟨p, α⟩, h⟩ | ⟨m0, α⟩) | (⟨m2, α⟩ | ⟨t2, α⟩)))
        · simp [h]
        · simp [h]
        · rfl
        · rfl
        · rfl }
  let rightE :
      R1 ⊕ (P0All ⊕ M1 ⊕ T1') ≃ Σ b : TRowI1 m, CoordIdx m (tRowV1 m b) i :=
    { toFun
        | Sum.inl r => ⟨Sum.inr (Sum.inr (Sum.inl ())), r⟩
        | Sum.inr (Sum.inl ⟨p, α⟩) => ⟨Sum.inl (Sum.inl p), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨m0, α⟩))) => ⟨Sum.inl (Sum.inr m0), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩))) => ⟨Sum.inr (Sum.inl m2), α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨t', α⟩)) => ⟨Sum.inr (Sum.inr (Sum.inr t')), α⟩
      invFun
        | ⟨Sum.inl (Sum.inl p), α⟩ => Sum.inr (Sum.inl ⟨p, α⟩)
        | ⟨Sum.inl (Sum.inr m0), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨m0, α⟩)))
        | ⟨Sum.inr (Sum.inl m2), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩)))
        | ⟨Sum.inr (Sum.inr (Sum.inl ())), r⟩ => Sum.inl r
        | ⟨Sum.inr (Sum.inr (Sum.inr t')), α⟩ => Sum.inr (Sum.inr (Sum.inr ⟨t', α⟩))
      left_inv := by rintro (r | (⟨p, α⟩ | ((⟨m0, α⟩ | ⟨m2, α⟩) | ⟨t', α⟩))) <;> rfl
      right_inv := by rintro ⟨((p | m0) | (m2 | (⟨⟩ | t'))), α⟩ <;> rfl }
  leftE.trans (((tRowResEquiv m i).sumCongr sw).trans rightE)

/-- Pure matching for the `tRow` surjectivity test. -/
abbrev tRowMatching (m : ℕ) : PureMatching m where
  I₀ := TRowI0 m
  I₁ := TRowI1 m
  I₂ := TRowI2 m
  v₀ := tRowV0 m
  v₁ := tRowV1 m
  v₂ := tRowV2 m
  equiv := tRowEquiv m
  level_left := by
    intro i ⟨a, α⟩
    cases a with
    | inl p =>
      by_cases hres : tRowResP0Pred m i ⟨p, α⟩
      · simp only [tRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inl]
        simp [level]
      · simp only [tRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inr]
        split
        · cases ‹_›
        · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_P0_ne_inl _ _ _ _ _ _ _)
        · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
        · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
        · simp [level]
    | inr m0 =>
      simp only [tRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M0_val]
      exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) m0)
  level_right := by
    intro i ⟨c, γ⟩
    cases c with
    | inl m2 =>
      simp only [tRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M2_val]
      exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) m2)
    | inr t2 =>
      simp only [tRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      split
      · cases ‹_›
      · simp [level]
      · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
      · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
      · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_T2_ne_inr_inr _ _ _ _ _ _ _)

lemma tRowEquiv_symm_tStar (m : ℕ) (i : Vertex) (β : CoordIdx m .t i) :
    (tRowEquiv m i).symm ⟨tRowTStar m, β⟩ =
      match β with
      | .common () => Sum.inl ⟨tRowP1 m, .common ()⟩
      | .extra _ _ => Sum.inl ⟨tRowP2 m, .common ()⟩ := by
  rcases β with ⟨⟨⟩⟩ | ⟨hti, htp⟩
  · simp only [tRowEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.coe_fn_symm_mk, Sum.map_inl, tRowResEquiv, tRowTStar, tRowP1]
  · simp only [tRowEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.coe_fn_symm_mk, Sum.map_inl, tRowResEquiv, tRowTStar, tRowP2]

lemma tRowEquiv_match_tStar (m : ℕ) (i : Vertex) (a : TRowI0 m) (α : CoordIdx m (tRowV0 m a) i)
    (β : CoordIdx m .t i) :
    tRowEquiv m i (Sum.inl ⟨a, α⟩) = ⟨tRowTStar m, β⟩ ↔
      (a = tRowP1 m ∧ β = .common ()) ∨
      (a = tRowP2 m ∧ ∃ h : Vertex.t = i, β = .extra h (by decide)) := by
  constructor
  · intro h
    have hs := congrArg (tRowEquiv m i).symm h
    rw [Equiv.symm_apply_apply, tRowEquiv_symm_tStar] at hs
    rcases β with ⟨⟨⟩⟩ | ⟨hti, htp⟩
    · have hEq := Sum.inl.inj hs
      exact Or.inl ⟨congrArg Sigma.fst hEq, rfl⟩
    · have hEq := Sum.inl.inj hs
      exact Or.inr ⟨congrArg Sigma.fst hEq, hti, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hti, rfl⟩)
    · rw [coordIdx_p_eq α]
      have h1 := congrArg (tRowEquiv m i) (tRowEquiv_symm_tStar m i (.common ()))
      simpa [Equiv.apply_symm_apply] using h1.symm
    · rw [coordIdx_p_eq α]
      have h1 := congrArg (tRowEquiv m i) (tRowEquiv_symm_tStar m i (.extra hti (by decide)))
      simpa [Equiv.apply_symm_apply] using h1.symm

lemma tRowMatching_eval_p1 {k : Type u} [Field k] {m : ℕ} (X : KRep k m) :
    KLinMap.eval X ((tRowMatching m).f₁ k (tRowP1 m) (tRowTStar m)) = J_sum X := by
  have hmatch := tRowEquiv_match_tStar m
  have hlt : level Vertex.p < level Vertex.t := by decide
  simp only [KLinMap.eval, hlt, ↓reduceDIte]
  rw [sum_kUnit]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have hsing : (Finset.univ : Finset (CoordIdx m .p i)) = {.common ()} := by
    ext α; simp [coordIdx_p_eq α]
  rw [hsing, Finset.sum_singleton]
  rw [Finset.sum_eq_single (.common () : CoordIdx m .t i)]
  · rw [PureMatching.coeff_f₁]
    have h1 := (hmatch i (tRowP1 m) (.common ()) (.common ())).mpr (Or.inl ⟨rfl, rfl⟩)
    split_ifs with hcond
    · rw [one_smul]; rfl
    · exact absurd h1 hcond
  · intro β _ hβ
    rw [PureMatching.coeff_f₁]
    have hne : tRowEquiv m i (Sum.inl ⟨tRowP1 m, .common ()⟩) ≠ ⟨tRowTStar m, β⟩ := by
      intro h
      rcases (hmatch i (tRowP1 m) (.common ()) β).mp h with ⟨_, hβ'⟩ | ⟨hp, _⟩
      · exact hβ hβ'
      · exact (by simp [tRowP1, tRowP2] : tRowP1 m ≠ tRowP2 m) hp
    split_ifs with hcond
    · exact absurd hcond hne
    · rw [zero_smul]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'

lemma tRowMatching_eval_p2 {k : Type u} [Field k] {m : ℕ} (X : KRep k m) :
    KLinMap.eval X ((tRowMatching m).f₁ k (tRowP2 m) (tRowTStar m)) = J_extra X := by
  have hmatch := tRowEquiv_match_tStar m
  have hlt : level Vertex.p < level Vertex.t := by decide
  simp only [KLinMap.eval, hlt, ↓reduceDIte, PureMatching.coeff_f₁]
  rw [Finset.sum_eq_single (⟨.t, .common (), .extra rfl (by decide)⟩ : KUnit m .p .t)]
  · have h1 := (hmatch .t (tRowP2 m) (.common ()) (.extra rfl (by decide))).mpr
      (Or.inr ⟨rfl, rfl, rfl⟩)
    split_ifs with hcond
    · rw [one_smul]; rfl
    · exact absurd h1 hcond
  · intro e _ he
    have hne : tRowEquiv m e.label (Sum.inl ⟨tRowP2 m, e.srcCoord⟩) ≠
        ⟨tRowTStar m, e.dstCoord⟩ := by
      intro h
      rcases (hmatch e.label (tRowP2 m) e.srcCoord e.dstCoord).mp h with
        ⟨hp, _⟩ | ⟨_, hti, hβ⟩
      · exact (by simp [tRowP1, tRowP2] : tRowP2 m ≠ tRowP1 m) hp
      · apply he
        rcases e with ⟨l, α, β⟩
        dsimp only at hti hβ
        subst hti
        rw [coordIdx_p_eq α, hβ]
    split_ifs with hcond
    · exact absurd hcond hne
    · rw [zero_smul]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'

/-- Extracting `tRow X` surjectivity from middle exactness of `tRowMatching`. -/
lemma tRow_surj_of_exact {k : Type u} [Field k] {m : ℕ} (X : KRep k m)
    (hex : ((tRowMatching m).toTest k).IsExactAtMid X) :
    Function.Surjective (tRow X) := by
  -- No arrows leave tRowTStar (since its vertex is .t, of maximal level 4).
  have hf2 : ∀ c : TRowI2 m, (tRowMatching m).f₂ k (tRowTStar m) c = 0 := by
    intro c
    apply KLinMap.eq_zero_of_not_lt
    have hlt : ¬ level Vertex.t < level (tRowV2 m c) := by
      cases c with
      | inl m2 => cases m2 <;> simp [level]
      | inr _ => simp [level]
    exact hlt
  have hmatch := tRowEquiv_match_tStar m
  have hf1_other : ∀ a : TRowI0 m, a ≠ tRowP1 m → a ≠ tRowP2 m →
      (tRowMatching m).f₁ k a (tRowTStar m) = 0 := by
    intro a ha1 ha2
    apply KLinMap.ext_coeff
    intro e
    rw [PureMatching.coeff_f₁, KLinMap.coeff_zero]
    split_ifs with h
    · exfalso
      rcases (hmatch e.label a e.srcCoord e.dstCoord).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha1 rfl
      · exact ha2 rfl
    · rfl
  -- Now prove surjectivity of tRow X.
  intro z
  let y : ∀ b : TRowI1 m, X.X (tRowV1 m b) := fun b ↦
    if hb : b = tRowTStar m then hb ▸ z else 0
  have hy_ker : y ∈ LinearMap.ker (((tRowMatching m).toTest k).eval₂ X) := by
    rw [LinearMap.mem_ker]
    funext c
    rw [PureMatching.toTest_eval₂_apply (tRowMatching m) X y c]
    rw [Finset.sum_eq_single (tRowTStar m)]
    · rw [hf2 c, KLinMap.eval_zero, LinearMap.zero_apply]; rfl
    · intro b _ hb
      simp only [y, hb, ↓reduceDIte, map_zero]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  rw [← hex, LinearMap.mem_range] at hy_ker
  rcases hy_ker with ⟨x, hx⟩
  refine ⟨(x (tRowP1 m), x (tRowP2 m)), ?_⟩
  have hval := congrFun hx (tRowTStar m)
  rw [PureMatching.toTest_eval₁_apply (tRowMatching m) X x (tRowTStar m)] at hval
  simp only [y, ↓reduceDIte] at hval
  have hright1 : (∑ a : TRowM0 m,
      KLinMap.eval X ((tRowMatching m).f₁ k (Sum.inr a) (tRowTStar m)) (x (Sum.inr a))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [hf1_other (Sum.inr a) (by simp [tRowP1]) (by simp [tRowP2]),
      KLinMap.eval_zero, LinearMap.zero_apply]
  have hright2 : (∑ a : Fin (15 * bigM m),
      KLinMap.eval X ((tRowMatching m).f₁ k (Sum.inl (Sum.inr a)) (tRowTStar m))
        (x (Sum.inl (Sum.inr a)))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [hf1_other (Sum.inl (Sum.inr a)) (by simp [tRowP1]) (by simp [tRowP2]),
      KLinMap.eval_zero, LinearMap.zero_apply]
  rw [Fintype.sum_sum_type, hright1, add_zero] at hval
  rw [Fintype.sum_sum_type, hright2, add_zero] at hval
  rw [Fintype.sum_bool, add_comm] at hval
  rw [tRowMatching_eval_p1 X, tRowMatching_eval_p2 X] at hval
  exact hval

end TRowTest

/-! ### Test 2: `tTest` injectivity -/

section TTestTest

abbrev TTestP0 (m : ℕ) := Bool ⊕ Fin (15 * bigM m)
abbrev TTestM0 (m : ℕ) := Fin (3 * bigM m) ⊕ Fin (3 * bigM m)
abbrev TTestM2 (m : ℕ) := Fin (3 * bigM m) ⊕ Fin (3 * bigM m)
abbrev TTestT2 (m : ℕ) := Bool ⊕ Fin (10 * bigM m)

abbrev TTestI0 (m : ℕ) := TTestP0 m ⊕ TTestM0 m
abbrev TTestI2 (m : ℕ) := TTestM2 m ⊕ TTestT2 m
abbrev TTestI1 (m : ℕ) := TTestI0 m ⊕ TTestI2 m

abbrev tTestV0 (m : ℕ) : TTestI0 m → Vertex
  | Sum.inl _ => .p
  | Sum.inr a => oqVertex (bigM m) a

abbrev tTestV2 (m : ℕ) : TTestI2 m → Vertex
  | Sum.inl a => oqVertex (bigM m) a
  | Sum.inr _ => .t

abbrev tTestV1 (m : ℕ) : TTestI1 m → Vertex
  | Sum.inl a => tTestV0 m a
  | Sum.inr c => tTestV2 m c

abbrev tTestP1 (m : ℕ) : TTestI1 m := Sum.inl (Sum.inl (Sum.inl false))
abbrev tTestP2 (m : ℕ) : TTestI1 m := Sum.inl (Sum.inl (Sum.inl true))
abbrev tTestT1 (m : ℕ) : TTestI2 m := Sum.inr (Sum.inl false)
abbrev tTestT2 (m : ℕ) : TTestI2 m := Sum.inr (Sum.inl true)

def tTestResT2Pred (m : ℕ) (i : Vertex) :
    (Σ _c : TTestT2 m, CoordIdx m .t i) → Prop
  | ⟨Sum.inl false, .common _⟩ => True
  | ⟨Sum.inl false, .extra _ _⟩ => True
  | ⟨Sum.inl true, .common _⟩ => i ≠ .t
  | ⟨Sum.inl true, .extra _ _⟩ => False
  | ⟨Sum.inr _, _⟩ => False

instance instDecTTestResT2 (m : ℕ) (i : Vertex) : DecidablePred (tTestResT2Pred m i) := by
  rintro ⟨c, γ⟩
  cases c with
  | inl b => cases b <;> cases γ <;> dsimp [tTestResT2Pred] <;> infer_instance
  | inr _ => dsimp [tTestResT2Pred]; infer_instance

def tTestResEquiv (m : ℕ) (i : Vertex) :
    { x : Σ _c : TTestT2 m, CoordIdx m .t i // tTestResT2Pred m i x } ≃
      (Σ _b : Bool, CoordIdx m .p i) where
  toFun
    | ⟨⟨Sum.inl false, .common _⟩, _⟩ => ⟨false, .common ()⟩
    | ⟨⟨Sum.inl false, .extra _ _⟩, _⟩ => ⟨true, .common ()⟩
    | ⟨⟨Sum.inl true, .common _⟩, _⟩ => ⟨true, .common ()⟩
    | ⟨⟨Sum.inl true, .extra _ _⟩, h⟩ => False.elim h
    | ⟨⟨Sum.inr _, _⟩, h⟩ => False.elim h
  invFun
    | ⟨false, _⟩ => ⟨⟨Sum.inl false, .common ()⟩, trivial⟩
    | ⟨true, _⟩ =>
      if h : Vertex.t = i then
        ⟨⟨Sum.inl false, .extra h (by decide)⟩, trivial⟩
      else
        ⟨⟨Sum.inl true, .common ()⟩, Ne.symm h⟩
  left_inv := by
    rintro ⟨⟨c, γ⟩, h⟩
    cases c with
    | inl b =>
      cases b
      · cases γ with
        | common u => cases u; rfl
        | extra hti _ => simp [hti]
      · cases γ with
        | common u =>
          cases u
          dsimp [tTestResT2Pred] at h
          simp [Ne.symm h]
        | extra _ _ => exact False.elim h
    | inr _ => exact False.elim h
  right_inv := by
    rintro ⟨b, α⟩
    cases b
    · rw [coordIdx_p_eq α]
    · rw [coordIdx_p_eq α]
      by_cases h : Vertex.t = i <;> simp [h]

/-- Label-`i` matching bijection for the `tTest` injectivity test. -/
def tTestEquiv (m : ℕ) (i : Vertex) :
    (Σ a : TTestI0 m, CoordIdx m (tTestV0 m a) i) ⊕
    (Σ c : TTestI2 m, CoordIdx m (tTestV2 m c) i) ≃
    (Σ b : TTestI1 m, CoordIdx m (tTestV1 m b) i) :=
  let P0 := Σ _a : TTestP0 m, CoordIdx m .p i
  let M0 := Σ a : TTestM0 m, CoordIdx m (oqVertex (bigM m) a) i
  let M2 := Σ c : TTestM2 m, CoordIdx m (oqVertex (bigM m) c) i
  let T2All := Σ _c : TTestT2 m, CoordIdx m .t i
  let R2 := { x : T2All // tTestResT2Pred m i x }
  let T2' := { x : T2All // ¬ tTestResT2Pred m i x }
  let R1 := Σ _b : Bool, CoordIdx m .p i
  let P1' := Σ _a : Fin (15 * bigM m), CoordIdx m .p i
  let M1 := M0 ⊕ M2
  have hP0 : Fintype.card P0 = 2 + 15 * bigM m := by
    simp [P0, TTestP0, card_coordIdx_p]
  have hP1' : Fintype.card P1' = 15 * bigM m := by
    simp [P1', card_coordIdx_p]
  have hR1 : Fintype.card R1 = 2 := by
    simp [R1, card_coordIdx_p]
  have hM0 : 6 * bigM m ≤ Fintype.card M0 ∧ Fintype.card M0 ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hM2 : 6 * bigM m ≤ Fintype.card M2 ∧ Fintype.card M2 ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hrt_eq : Fintype.card (CoordIdx m .t i) = 1 + if Vertex.t = i then 1 else 0 :=
    card_coordIdx_t m i
  have hT2All : Fintype.card T2All = (2 + 10 * bigM m) * Fintype.card (CoordIdx m .t i) := by
    simp only [T2All, TTestT2, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  have hT2' : Fintype.card T2' + 2 = Fintype.card T2All := by
    rw [← hR1]
    exact card_compl_of_equiv (tTestResT2Pred m i) (tTestResEquiv m i)
  have hM1 : Fintype.card M1 = Fintype.card M0 + Fintype.card M2 := Fintype.card_sum
  have hM : 6 ≤ bigM m := by unfold bigM; omega
  have hrt : Fintype.card (CoordIdx m .t i) = 1 ∨ Fintype.card (CoordIdx m .t i) = 2 := by
    rw [hrt_eq]; split_ifs <;> simp
  have hc : Fintype.card M0 ≤ Fintype.card T2All := by
    rcases hrt with h | h <;> rw [h] at hT2All <;> omega
  have hw₁ : Fintype.card T2All ≤ Fintype.card P0 + Fintype.card M0 := by
    rcases hrt with h | h <;> rw [h] at hT2All <;> omega
  have hd : Fintype.card M2 ≤ Fintype.card P1' := by omega
  have hu₁ : Fintype.card P1' ≤ Fintype.card T2' + Fintype.card M2 := by
    rcases hrt with h | h <;> rw [h] at hT2All <;> omega
  have hbal : Fintype.card P0 + Fintype.card M0 + Fintype.card T2' + Fintype.card M2 =
      Fintype.card P1' + Fintype.card M1 + Fintype.card T2All := by omega
  let sw : (P0 ⊕ M0) ⊕ (M2 ⊕ T2') ≃ P1' ⊕ M1 ⊕ T2All := sixWayEquiv hc hw₁ hd hu₁ hbal
  let leftE :
      (Σ a : TTestI0 m, CoordIdx m (tTestV0 m a) i) ⊕
      (Σ c : TTestI2 m, CoordIdx m (tTestV2 m c) i) ≃
      R2 ⊕ ((P0 ⊕ M0) ⊕ (M2 ⊕ T2')) :=
    { toFun
        | Sum.inl ⟨Sum.inl p, α⟩ => Sum.inr (Sum.inl (Sum.inl ⟨p, α⟩))
        | Sum.inl ⟨Sum.inr m0, α⟩ => Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩))
        | Sum.inr ⟨Sum.inl m2, α⟩ => Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩))
        | Sum.inr ⟨Sum.inr t2, γ⟩ =>
          if h : tTestResT2Pred m i ⟨t2, γ⟩ then Sum.inl ⟨⟨t2, γ⟩, h⟩
          else Sum.inr (Sum.inr (Sum.inr ⟨⟨t2, γ⟩, h⟩))
      invFun
        | Sum.inl ⟨⟨t2, γ⟩, _⟩ => Sum.inr ⟨Sum.inr t2, γ⟩
        | Sum.inr (Sum.inl (Sum.inl ⟨p, α⟩)) => Sum.inl ⟨Sum.inl p, α⟩
        | Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩)) => Sum.inl ⟨Sum.inr m0, α⟩
        | Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩)) => Sum.inr ⟨Sum.inl m2, α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨⟨t2, γ⟩, _⟩)) => Sum.inr ⟨Sum.inr t2, γ⟩
      left_inv := by
        rintro (⟨(p | m0), α⟩ | ⟨(m2 | t2), γ⟩)
        · rfl
        · rfl
        · rfl
        · by_cases h : tTestResT2Pred m i ⟨t2, γ⟩ <;> simp [h]
      right_inv := by
        rintro (⟨⟨t2, γ⟩, h⟩ | ((⟨p, α⟩ | ⟨m0, α⟩) | (⟨m2, α⟩ | ⟨⟨t2, γ⟩, h⟩)))
        · simp [h]
        · rfl
        · rfl
        · rfl
        · simp [h] }
  let rightE :
      R1 ⊕ (P1' ⊕ M1 ⊕ T2All) ≃ Σ b : TTestI1 m, CoordIdx m (tTestV1 m b) i :=
    { toFun
        | Sum.inl ⟨b, α⟩ => ⟨Sum.inl (Sum.inl (Sum.inl b)), α⟩
        | Sum.inr (Sum.inl ⟨p', α⟩) => ⟨Sum.inl (Sum.inl (Sum.inr p')), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨m0, α⟩))) => ⟨Sum.inl (Sum.inr m0), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩))) => ⟨Sum.inr (Sum.inl m2), α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨t1, α⟩)) => ⟨Sum.inr (Sum.inr t1), α⟩
      invFun
        | ⟨Sum.inl (Sum.inl (Sum.inl b)), α⟩ => Sum.inl ⟨b, α⟩
        | ⟨Sum.inl (Sum.inl (Sum.inr p')), α⟩ => Sum.inr (Sum.inl ⟨p', α⟩)
        | ⟨Sum.inl (Sum.inr m0), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨m0, α⟩)))
        | ⟨Sum.inr (Sum.inl m2), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩)))
        | ⟨Sum.inr (Sum.inr t1), α⟩ => Sum.inr (Sum.inr (Sum.inr ⟨t1, α⟩))
      left_inv := by rintro (⟨b, α⟩ | (⟨p', α⟩ | ((⟨m0, α⟩ | ⟨m2, α⟩) | ⟨t1, α⟩))) <;> rfl
      right_inv := by rintro ⟨(((b | p') | m0) | (m2 | t1)), α⟩ <;> rfl }
  leftE.trans (((tTestResEquiv m i).sumCongr sw).trans rightE)

/-- Pure matching for the `tTest` injectivity test. -/
abbrev tTestMatching (m : ℕ) : PureMatching m where
  I₀ := TTestI0 m
  I₁ := TTestI1 m
  I₂ := TTestI2 m
  v₀ := tTestV0 m
  v₁ := tTestV1 m
  v₂ := tTestV2 m
  equiv := tTestEquiv m
  level_left := by
    intro i ⟨a, α⟩
    cases a with
    | inl p =>
      simp only [tTestEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      split
      · cases ‹_›
      · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_P0_ne_inl _ _ _ _ _ _ _)
      · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
      · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
      · simp [level]
    | inr m0 =>
      simp only [tTestEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M0_val]
      exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) m0)
  level_right := by
    intro i ⟨c, γ⟩
    cases c with
    | inl m2 =>
      simp only [tTestEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M2_val]
      exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) m2)
    | inr t2 =>
      by_cases hres : tTestResT2Pred m i ⟨t2, γ⟩
      · simp only [tTestEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inl]
        simp [level]
      · simp only [tTestEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inr]
        split
        · cases ‹_›
        · simp [level]
        · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
        · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
        · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_T2_ne_inr_inr _ _ _ _ _ _ _)

/-- Extracting `tTest X` injectivity from middle exactness of `tTestMatching`. -/
lemma tTest_inj_of_exact {k : Type u} [Field k] {m : ℕ} (X : KRep k m)
    (hex : ((tTestMatching m).toTest k).IsExactAtMid X) :
    Function.Injective (tTest X) := by
  -- No arrows enter p1 or p2 (level .p = 0 is minimal).
  have hf1_p1 : ∀ a : TTestI0 m, (tTestMatching m).f₁ k a (tTestP1 m) = 0 := by
    intro a; apply KLinMap.eq_zero_of_not_lt; exact Nat.not_lt_zero _
  have hf1_p2 : ∀ a : TTestI0 m, (tTestMatching m).f₁ k a (tTestP2 m) = 0 := by
    intro a; apply KLinMap.eq_zero_of_not_lt; exact Nat.not_lt_zero _
  -- Inverse image of p1 and p2 under tTestEquiv i.
  have hsym_p1 : ∀ i : Vertex,
      (tTestEquiv m i).symm ⟨tTestP1 m, .common ()⟩ = Sum.inr ⟨tTestT1 m, .common ()⟩ := by
    intro i
    simp only [tTestEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.coe_fn_symm_mk, Sum.map_inl, tTestResEquiv, tTestP1, tTestT1]
  have hsym_p2 : ∀ i : Vertex,
      (tTestEquiv m i).symm ⟨tTestP2 m, .common ()⟩ =
        if h : Vertex.t = i then Sum.inr ⟨tTestT1 m, .extra h (by decide : Vertex.t ≠ Vertex.p)⟩
        else Sum.inr ⟨tTestT2 m, .common ()⟩ := by
    intro i
    by_cases h : Vertex.t = i
    · simp only [tTestEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Equiv.coe_fn_symm_mk, Sum.map_inl, tTestResEquiv, tTestP2, tTestT1, h, ↓reduceDIte]
    · simp only [tTestEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Equiv.coe_fn_symm_mk, Sum.map_inl, tTestResEquiv, tTestP2, tTestT2, h, ↓reduceDIte]
  -- Match characterization for p1 and p2.
  have hmatch_p1 : ∀ (i : Vertex) (c : TTestI2 m) (γ : CoordIdx m (tTestV2 m c) i)
      (α : CoordIdx m .p i),
      tTestEquiv m i (Sum.inr ⟨c, γ⟩) = ⟨tTestP1 m, α⟩ ↔
        ∃ hc : c = tTestT1 m, (hc ▸ γ) = .common () := by
    intro i c γ α
    rw [coordIdx_p_eq α]
    constructor
    · intro h
      have hs := congrArg (tTestEquiv m i).symm h
      rw [Equiv.symm_apply_apply, hsym_p1] at hs
      have hEq := Sum.inr.inj hs
      cases hEq
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      have h1 := congrArg (tTestEquiv m i) (hsym_p1 i)
      simpa [Equiv.apply_symm_apply] using h1.symm
  have hmatch_p2 : ∀ (i : Vertex) (c : TTestI2 m) (γ : CoordIdx m (tTestV2 m c) i)
      (α : CoordIdx m .p i),
      tTestEquiv m i (Sum.inr ⟨c, γ⟩) = ⟨tTestP2 m, α⟩ ↔
        (∃ (hc : c = tTestT1 m) (hti : Vertex.t = i),
          (hc ▸ γ) = .extra hti (by decide : Vertex.t ≠ Vertex.p)) ∨
        (∃ (hc : c = tTestT2 m) (_hne : i ≠ .t), (hc ▸ γ) = .common ()) := by
    intro i c γ α
    rw [coordIdx_p_eq α]
    constructor
    · intro h
      have hs := congrArg (tTestEquiv m i).symm h
      rw [Equiv.symm_apply_apply, hsym_p2] at hs
      by_cases hti : Vertex.t = i
      · simp only [hti, ↓reduceDIte] at hs
        have hEq := Sum.inr.inj hs
        cases hEq
        exact Or.inl ⟨rfl, hti, rfl⟩
      · simp only [hti, ↓reduceDIte] at hs
        have hEq := Sum.inr.inj hs
        cases hEq
        exact Or.inr ⟨rfl, Ne.symm hti, rfl⟩
    · rintro (⟨rfl, hti, rfl⟩ | ⟨rfl, hne, rfl⟩)
      · have h1 := hsym_p2 i
        simp only [hti, ↓reduceDIte] at h1
        have h2 := congrArg (tTestEquiv m i) h1
        simpa [Equiv.apply_symm_apply] using h2.symm
      · have h1 := hsym_p2 i
        have hti : Vertex.t ≠ i := Ne.symm hne
        simp only [hti, ↓reduceDIte] at h1
        have h2 := congrArg (tTestEquiv m i) h1
        simpa [Equiv.apply_symm_apply] using h2.symm
  -- Evaluate f₂ on p1 and p2.
  have hf2_p1_t1 : KLinMap.eval X ((tTestMatching m).f₂ k (tTestP1 m) (tTestT1 m)) = J_sum X := by
    have hlt : level Vertex.p < level Vertex.t := by decide
    simp only [KLinMap.eval, hlt, ↓reduceDIte]
    rw [sum_kUnit]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hsing : (Finset.univ : Finset (CoordIdx m .p i)) = {.common ()} := by
      ext α; simp [coordIdx_p_eq α]
    rw [hsing, Finset.sum_singleton]
    rw [Finset.sum_eq_single (.common () : CoordIdx m .t i)]
    · rw [PureMatching.coeff_f₂]
      have h1 := (hmatch_p1 i (tTestT1 m) (.common ()) (.common ())).mpr ⟨rfl, rfl⟩
      split_ifs with hcond
      · rw [one_smul]; rfl
      · exact absurd h1 hcond
    · intro γ _ hγ
      rw [PureMatching.coeff_f₂]
      have hne : tTestEquiv m i (Sum.inr ⟨tTestT1 m, γ⟩) ≠ ⟨tTestP1 m, .common ()⟩ := by
        intro h
        rcases (hmatch_p1 i (tTestT1 m) γ (.common ())).mp h with ⟨_, hγ'⟩
        exact hγ hγ'
      split_ifs with hcond
      · exact absurd hcond hne
      · rw [zero_smul]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hf2_p1_other : ∀ c : TTestI2 m, c ≠ tTestT1 m →
      (tTestMatching m).f₂ k (tTestP1 m) c = 0 := by
    intro c hc
    apply KLinMap.ext_coeff; intro e
    rw [PureMatching.coeff_f₂, KLinMap.coeff_zero]
    split_ifs with h
    · exfalso
      rcases (hmatch_p1 e.label c e.dstCoord e.srcCoord).mp h with ⟨rfl, _⟩
      exact hc rfl
    · rfl
  have hf2_p2_t1 : KLinMap.eval X ((tTestMatching m).f₂ k (tTestP2 m) (tTestT1 m)) = J_extra X := by
    have hlt : level Vertex.p < level Vertex.t := by decide
    simp only [KLinMap.eval, hlt, ↓reduceDIte, PureMatching.coeff_f₂]
    rw [Finset.sum_eq_single (⟨.t, .common (), .extra rfl (by decide)⟩ : KUnit m .p .t)]
    · have h1 := (hmatch_p2 .t (tTestT1 m) (.extra rfl (by decide : Vertex.t ≠ Vertex.p))
        (.common ())).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
      split_ifs with hcond
      · rw [one_smul]; rfl
      · exact absurd h1 hcond
    · intro e _ he
      have hne : tTestEquiv m e.label (Sum.inr ⟨tTestT1 m, e.dstCoord⟩) ≠
          ⟨tTestP2 m, e.srcCoord⟩ := by
        intro h
        rcases (hmatch_p2 e.label (tTestT1 m) e.dstCoord e.srcCoord).mp h with
          ⟨_, hti, hγ⟩ | ⟨hc, _, _⟩
        · apply he
          rcases e with ⟨l, α, γ⟩
          dsimp only at hti hγ
          subst hti
          rw [coordIdx_p_eq α, hγ]
        · exact (by simp [tTestT1, tTestT2] : tTestT1 m ≠ tTestT2 m) hc
      split_ifs with hcond
      · exact absurd hcond hne
      · rw [zero_smul]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hf2_p2_t2 : KLinMap.eval X ((tTestMatching m).f₂ k (tTestP2 m) (tTestT2 m)) =
      J_sum X - J_label X .t := by
    have hlt : level Vertex.p < level Vertex.t := by decide
    simp only [KLinMap.eval, hlt, ↓reduceDIte]
    rw [sum_kUnit]
    have hsplit : J_sum X - J_label X .t =
        ∑ i : Vertex, if i ≠ .t then J_label X i else 0 := by
      unfold J_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Vertex.t), add_sub_cancel_left]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr (by ext i; simp [Finset.mem_erase]) (fun _ _ ↦ rfl)
    rw [hsplit]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hsing : (Finset.univ : Finset (CoordIdx m .p i)) = {.common ()} := by
      ext α; simp [coordIdx_p_eq α]
    rw [hsing, Finset.sum_singleton]
    by_cases hi : i ≠ .t
    · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hi h0)]
      rw [Finset.sum_eq_single (.common () : CoordIdx m .t i)]
      · rw [PureMatching.coeff_f₂]
        have h1 := (hmatch_p2 i (tTestT2 m) (.common ()) (.common ())).mpr (Or.inr ⟨rfl, hi, rfl⟩)
        split_ifs with hcond
        · rw [one_smul]; rfl
        · exact absurd h1 hcond
      · intro γ _ hγ
        rw [PureMatching.coeff_f₂]
        have hne : tTestEquiv m i (Sum.inr ⟨tTestT2 m, γ⟩) ≠ ⟨tTestP2 m, .common ()⟩ := by
          intro h
          rcases (hmatch_p2 i (tTestT2 m) γ (.common ())).mp h with ⟨hc, _, _⟩ | ⟨_, _, hγ'⟩
          · exact (by simp [tTestT1, tTestT2] : tTestT2 m ≠ tTestT1 m) hc
          · exact hγ hγ'
        split_ifs with hcond
        · exact absurd hcond hne
        · rw [zero_smul]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hi)]
      apply Finset.sum_eq_zero; intro γ _
      rw [PureMatching.coeff_f₂]
      have hne : tTestEquiv m i (Sum.inr ⟨tTestT2 m, γ⟩) ≠ ⟨tTestP2 m, .common ()⟩ := by
        intro h
        rcases (hmatch_p2 i (tTestT2 m) γ (.common ())).mp h with ⟨hc, _, _⟩ | ⟨_, hne', _⟩
        · exact (by simp [tTestT1, tTestT2] : tTestT2 m ≠ tTestT1 m) hc
        · exact hi hne'
      split_ifs with hcond
      · exact absurd hcond hne
      · rw [zero_smul]
  have hf2_p2_other : ∀ c : TTestI2 m, c ≠ tTestT1 m → c ≠ tTestT2 m →
      (tTestMatching m).f₂ k (tTestP2 m) c = 0 := by
    intro c hc1 hc2
    apply KLinMap.ext_coeff; intro e
    rw [PureMatching.coeff_f₂, KLinMap.coeff_zero]
    split_ifs with h
    · exfalso
      rcases (hmatch_p2 e.label c e.dstCoord e.srcCoord).mp h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact hc1 rfl
      · exact hc2 rfl
    · rfl
  -- Now prove injectivity of tTest X via kernel = 0.
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have h1 : J_sum X x + J_extra X y = 0 := congrArg Prod.fst hxy
  have h2 : (J_sum X - J_label X .t) y = 0 := congrArg Prod.snd hxy
  let z : ∀ b : TTestI1 m, X.X (tTestV1 m b) := fun b ↦
    if h : b = tTestP1 m then h ▸ x else if h' : b = tTestP2 m then h' ▸ y else 0
  have hz_ker : z ∈ LinearMap.ker (((tTestMatching m).toTest k).eval₂ X) := by
    rw [LinearMap.mem_ker]
    funext c
    change ∑ b : TTestI1 m, KLinMap.eval X ((tTestMatching m).f₂ k b c) (z b) = 0
    have hsum : (∑ b : TTestI1 m, KLinMap.eval X ((tTestMatching m).f₂ k b c) (z b)) =
        KLinMap.eval X ((tTestMatching m).f₂ k (tTestP1 m) c) x +
        KLinMap.eval X ((tTestMatching m).f₂ k (tTestP2 m) c) y := by
      rw [← Finset.sum_subset (s₁ := {tTestP1 m, tTestP2 m}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by simp [tTestP1, tTestP2] : tTestP1 m ≠ tTestP2 m)]
        simp [z, (by simp [tTestP1, tTestP2] : tTestP2 m ≠ tTestP1 m)]
      · intro b _ hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [z, hb.1, hb.2]
    rw [hsum]
    by_cases hc1 : c = tTestT1 m
    · subst hc1; rw [hf2_p1_t1, hf2_p2_t1, h1]
    · by_cases hc2 : c = tTestT2 m
      · subst hc2
        rw [hf2_p1_other (tTestT2 m) (by simp [tTestT1, tTestT2]), KLinMap.eval_zero,
          LinearMap.zero_apply, zero_add, hf2_p2_t2, h2]
      · simp [hf2_p1_other c hc1, hf2_p2_other c hc1 hc2]
  rw [← hex, LinearMap.mem_range] at hz_ker
  rcases hz_ker with ⟨w, hw⟩
  have hx0 : x = 0 := by
    have h := congrFun hw (tTestP1 m)
    change (∑ a : TTestI0 m, KLinMap.eval X ((tTestMatching m).f₁ k a (tTestP1 m)) (w a)) =
      z (tTestP1 m) at h
    simp only [hf1_p1, KLinMap.eval_zero, LinearMap.zero_apply, Finset.sum_const_zero] at h
    simpa [z] using h.symm
  have hy0 : y = 0 := by
    have h := congrFun hw (tTestP2 m)
    change (∑ a : TTestI0 m, KLinMap.eval X ((tTestMatching m).f₁ k a (tTestP2 m)) (w a)) =
      z (tTestP2 m) at h
    simp only [hf1_p2, KLinMap.eval_zero, LinearMap.zero_apply, Finset.sum_const_zero] at h
    simpa [z, (by simp [tTestP1, tTestP2] : tTestP2 m ≠ tTestP1 m)] using h.symm
  exact Prod.ext hx0 hy0

end TTestTest

/-! ### Test 3: `midRow v` surjectivity -/

section MidRowTest

abbrev MidRowP0 (m : ℕ) (v : Vertex) := (CommonIdx m v ⊕ Unit) ⊕ Fin (15 * bigM m)
abbrev MidRowM0 (m : ℕ) := Unit ⊕ (Fin (3 * bigM m) ⊕ Fin (3 * bigM m))
abbrev MidRowM2 (m : ℕ) := Fin (3 * bigM m) ⊕ Fin (3 * bigM m)
abbrev MidRowT2 (m : ℕ) := Fin (10 * bigM m)

abbrev MidRowI0 (m : ℕ) (v : Vertex) := MidRowP0 m v ⊕ MidRowM0 m
abbrev MidRowI2 (m : ℕ) := MidRowM2 m ⊕ MidRowT2 m
abbrev MidRowI1 (m : ℕ) (v : Vertex) := MidRowI0 m v ⊕ MidRowI2 m

abbrev midRowM0V (m : ℕ) (v : Vertex) : MidRowM0 m → Vertex
  | Sum.inl () => v
  | Sum.inr a => oqVertex (bigM m) a

abbrev midRowV0 (m : ℕ) (v : Vertex) : MidRowI0 m v → Vertex
  | Sum.inl _ => .p
  | Sum.inr a => midRowM0V m v a

abbrev midRowV2 (m : ℕ) : MidRowI2 m → Vertex
  | Sum.inl a => oqVertex (bigM m) a
  | Sum.inr _ => .t

abbrev midRowV1 (m : ℕ) (v : Vertex) : MidRowI1 m v → Vertex
  | Sum.inl a => midRowV0 m v a
  | Sum.inr c => midRowV2 m c

abbrev midRowVStar (m : ℕ) (v : Vertex) : MidRowI1 m v := Sum.inl (Sum.inr (Sum.inl ()))
abbrev midRowPH (m : ℕ) (v : Vertex) (h : CommonIdx m v) : MidRowI0 m v :=
  Sum.inl (Sum.inl (Sum.inl h))
abbrev midRowPStar (m : ℕ) (v : Vertex) : MidRowI0 m v := Sum.inl (Sum.inl (Sum.inr ()))

def midRowResP0Pred (m : ℕ) (v i : Vertex) :
    (Σ _a : MidRowP0 m v, CoordIdx m .p i) → Prop
  | ⟨Sum.inl (Sum.inl _), _⟩ => True
  | ⟨Sum.inl (Sum.inr ()), _⟩ => v = i
  | ⟨Sum.inr _, _⟩ => False

instance instDecMidRowResP0 (m : ℕ) (v i : Vertex) :
    DecidablePred (midRowResP0Pred m v i) := by
  rintro ⟨a, _⟩
  cases a with
  | inl b => cases b <;> dsimp [midRowResP0Pred] <;> infer_instance
  | inr _ => dsimp [midRowResP0Pred]; infer_instance

def midRowResEquiv (m : ℕ) (v : Vertex) (hv1 : v ≠ .p) (i : Vertex) :
    { x : Σ _a : MidRowP0 m v, CoordIdx m .p i // midRowResP0Pred m v i x } ≃
      CoordIdx m v i where
  toFun
    | ⟨⟨Sum.inl (Sum.inl h), _⟩, _⟩ => .common h
    | ⟨⟨Sum.inl (Sum.inr ()), _⟩, hvi⟩ => .extra hvi hv1
    | ⟨⟨Sum.inr _, _⟩, h⟩ => False.elim h
  invFun
    | .common h => ⟨⟨Sum.inl (Sum.inl h), .common ()⟩, trivial⟩
    | .extra hvi _ => ⟨⟨Sum.inl (Sum.inr ()), .common ()⟩, hvi⟩
  left_inv := by
    rintro ⟨⟨a, α⟩, h⟩
    cases a with
    | inl b =>
      cases b with
      | inl h' => rw [coordIdx_p_eq α]
      | inr u => cases u; rw [coordIdx_p_eq α]
    | inr _ => exact False.elim h
  right_inv := by
    rintro (h | ⟨hvi, _⟩) <;> rfl

/-- Label-`i` matching bijection for the `midRow v` surjectivity test. -/
def midRowEquiv (m : ℕ) (v : Vertex) (hv1 : v ≠ .p) (i : Vertex) :
    (Σ a : MidRowI0 m v, CoordIdx m (midRowV0 m v a) i) ⊕
    (Σ c : MidRowI2 m, CoordIdx m (midRowV2 m c) i) ≃
    (Σ b : MidRowI1 m v, CoordIdx m (midRowV1 m v b) i) :=
  let P0All := Σ _a : MidRowP0 m v, CoordIdx m .p i
  let R0 := { x : P0All // midRowResP0Pred m v i x }
  let P0' := { x : P0All // ¬ midRowResP0Pred m v i x }
  let M0 := Σ a : MidRowM0 m, CoordIdx m (midRowM0V m v a) i
  let M0Rest := Σ a : Fin (3 * bigM m) ⊕ Fin (3 * bigM m), CoordIdx m (oqVertex (bigM m) a) i
  let M2 := Σ c : MidRowM2 m, CoordIdx m (oqVertex (bigM m) c) i
  let T2 := Σ _c : MidRowT2 m, CoordIdx m .t i
  let R1 := CoordIdx m v i
  let M1' := M0Rest ⊕ M2
  have hP0All : Fintype.card P0All = zCount m v + 1 + 15 * bigM m := by
    simp [P0All, MidRowP0, card_coordIdx_p, card_commonIdx]
  have hP0' : Fintype.card P0' + Fintype.card R1 = zCount m v + 1 + 15 * bigM m := by
    rw [← hP0All]
    exact card_compl_of_equiv (midRowResP0Pred m v i) (midRowResEquiv m v hv1 i)
  have hM0Rest : 6 * bigM m ≤ Fintype.card M0Rest ∧ Fintype.card M0Rest ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hM0 : Fintype.card M0 = Fintype.card R1 + Fintype.card M0Rest :=
    card_sigma_unit_sum (fun a : MidRowM0 m ↦ CoordIdx m (midRowM0V m v a) i)
  have hM2 : 6 * bigM m ≤ Fintype.card M2 ∧ Fintype.card M2 ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hrt_eq : Fintype.card (CoordIdx m .t i) = 1 + if Vertex.t = i then 1 else 0 :=
    card_coordIdx_t m i
  have hT2 : Fintype.card T2 = 10 * bigM m * Fintype.card (CoordIdx m .t i) := by
    simp [T2, MidRowT2]
  have hM1' : Fintype.card M1' = Fintype.card M0Rest + Fintype.card M2 := Fintype.card_sum
  have hrv_le : Fintype.card R1 ≤ zCount m v + 1 := card_coordIdx_mid_le m v i
  have hzv_le : zCount m v + 1 ≤ m ^ 26 + 2 := by have := zCount_le m v; omega
  have hM_def : bigM m = 3 * (m ^ 26 + 2) := rfl
  have hrt : Fintype.card (CoordIdx m .t i) = 1 ∨ Fintype.card (CoordIdx m .t i) = 2 := by
    rw [hrt_eq]; split_ifs <;> simp
  have hc : Fintype.card M0 ≤ Fintype.card T2 := by
    rcases hrt with h | h <;> rw [h] at hT2 <;> omega
  have hw₁ : Fintype.card T2 ≤ Fintype.card P0' + Fintype.card M0 := by
    rcases hrt with h | h <;> rw [h] at hT2 <;> omega
  have hd : Fintype.card M2 ≤ Fintype.card P0All := by omega
  have hu₁ : Fintype.card P0All ≤ Fintype.card T2 + Fintype.card M2 := by
    rcases hrt with h | h <;> rw [h] at hT2 <;> omega
  have hbal : Fintype.card P0' + Fintype.card M0 + Fintype.card T2 + Fintype.card M2 =
      Fintype.card P0All + Fintype.card M1' + Fintype.card T2 := by omega
  let sw : (P0' ⊕ M0) ⊕ (M2 ⊕ T2) ≃ P0All ⊕ M1' ⊕ T2 := sixWayEquiv hc hw₁ hd hu₁ hbal
  let leftE :
      (Σ a : MidRowI0 m v, CoordIdx m (midRowV0 m v a) i) ⊕
      (Σ c : MidRowI2 m, CoordIdx m (midRowV2 m c) i) ≃
      R0 ⊕ ((P0' ⊕ M0) ⊕ (M2 ⊕ T2)) :=
    { toFun
        | Sum.inl ⟨Sum.inl p, α⟩ =>
          if h : midRowResP0Pred m v i ⟨p, α⟩ then Sum.inl ⟨⟨p, α⟩, h⟩
          else Sum.inr (Sum.inl (Sum.inl ⟨⟨p, α⟩, h⟩))
        | Sum.inl ⟨Sum.inr m0, α⟩ => Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩))
        | Sum.inr ⟨Sum.inl m2, α⟩ => Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩))
        | Sum.inr ⟨Sum.inr t2, α⟩ => Sum.inr (Sum.inr (Sum.inr ⟨t2, α⟩))
      invFun
        | Sum.inl ⟨⟨p, α⟩, _⟩ => Sum.inl ⟨Sum.inl p, α⟩
        | Sum.inr (Sum.inl (Sum.inl ⟨⟨p, α⟩, _⟩)) => Sum.inl ⟨Sum.inl p, α⟩
        | Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩)) => Sum.inl ⟨Sum.inr m0, α⟩
        | Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩)) => Sum.inr ⟨Sum.inl m2, α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨t2, α⟩)) => Sum.inr ⟨Sum.inr t2, α⟩
      left_inv := by
        rintro (⟨(p | m0), α⟩ | ⟨(m2 | t2), α⟩)
        · by_cases h : midRowResP0Pred m v i ⟨p, α⟩ <;> simp [h]
        · rfl
        · rfl
        · rfl
      right_inv := by
        rintro (⟨⟨p, α⟩, h⟩ | ((⟨⟨p, α⟩, h⟩ | ⟨m0, α⟩) | (⟨m2, α⟩ | ⟨t2, α⟩)))
        · simp [h]
        · simp [h]
        · rfl
        · rfl
        · rfl }
  let rightE :
      R1 ⊕ (P0All ⊕ M1' ⊕ T2) ≃ Σ b : MidRowI1 m v, CoordIdx m (midRowV1 m v b) i :=
    { toFun
        | Sum.inl r => ⟨Sum.inl (Sum.inr (Sum.inl ())), r⟩
        | Sum.inr (Sum.inl ⟨p, α⟩) => ⟨Sum.inl (Sum.inl p), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨mr, α⟩))) => ⟨Sum.inl (Sum.inr (Sum.inr mr)), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩))) => ⟨Sum.inr (Sum.inl m2), α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨t1, α⟩)) => ⟨Sum.inr (Sum.inr t1), α⟩
      invFun
        | ⟨Sum.inl (Sum.inl p), α⟩ => Sum.inr (Sum.inl ⟨p, α⟩)
        | ⟨Sum.inl (Sum.inr (Sum.inl ())), r⟩ => Sum.inl r
        | ⟨Sum.inl (Sum.inr (Sum.inr mr)), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨mr, α⟩)))
        | ⟨Sum.inr (Sum.inl m2), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩)))
        | ⟨Sum.inr (Sum.inr t1), α⟩ => Sum.inr (Sum.inr (Sum.inr ⟨t1, α⟩))
      left_inv := by rintro (r | (⟨p, α⟩ | ((⟨mr, α⟩ | ⟨m2, α⟩) | ⟨t1, α⟩))) <;> rfl
      right_inv := by rintro ⟨((p | (⟨⟩ | mr)) | (m2 | t1)), α⟩ <;> rfl }
  leftE.trans (((midRowResEquiv m v hv1 i).sumCongr sw).trans rightE)

/-- Pure matching for the `midRow v` surjectivity test at a middle vertex `v`. -/
abbrev midRowMatching (m : ℕ) (v : Vertex) (hv1 : v ≠ .p) (hv2 : v ≠ .t) : PureMatching m where
  I₀ := MidRowI0 m v
  I₁ := MidRowI1 m v
  I₂ := MidRowI2 m
  v₀ := midRowV0 m v
  v₁ := midRowV1 m v
  v₂ := midRowV2 m
  equiv := midRowEquiv m v hv1
  level_left := by
    intro i ⟨a, α⟩
    cases a with
    | inl p =>
      by_cases hres : midRowResP0Pred m v i ⟨p, α⟩
      · simp only [midRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inl]
        exact Vertex.level_p_lt_iff.mpr hv1
      · simp only [midRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inr]
        split
        · cases ‹_›
        · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_P0_ne_inl _ _ _ _ _ _ _)
        · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
        · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
        · simp [level]
    | inr m0 =>
      simp only [midRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M0_val]
      cases m0 with
      | inl _ => exact Vertex.level_lt_t_iff.mpr hv2
      | inr mr => exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) mr)
  level_right := by
    intro i ⟨c, γ⟩
    cases c with
    | inl m2 =>
      simp only [midRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M2_val]
      exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) m2)
    | inr t2 =>
      simp only [midRowEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      split
      · cases ‹_›
      · simp [level]
      · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
      · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
      · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_T2_ne_inr_inr _ _ _ _ _ _ _)

/-- Extracting `midRow X hv1` surjectivity from middle exactness of `midRowMatching`. -/
lemma midRow_surj_of_exact {k : Type u} [Field k] {m : ℕ}
    (v : Vertex) (hv1 : v ≠ .p) (hv2 : v ≠ .t) (X : KRep k m)
    (hex : ((midRowMatching m v hv1 hv2).toTest k).IsExactAtMid X) :
    Function.Surjective (midRow X hv1) := by
  -- Compute inverse image of ⟨midRowVStar m v, β⟩ under midRowEquiv i: ALWAYS in Sum.inl!
  have hsym_vStar : ∀ (i : Vertex) (β : CoordIdx m v i),
      (midRowEquiv m v hv1 i).symm ⟨midRowVStar m v, β⟩ =
        match β with
        | .common h => Sum.inl ⟨midRowPH m v h, .common ()⟩
        | .extra _ _ => Sum.inl ⟨midRowPStar m v, .common ()⟩ := by
    intro i β
    rcases β with ⟨h⟩ | ⟨hvi, hvp⟩
    · simp only [midRowEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Equiv.coe_fn_symm_mk, Sum.map_inl, midRowResEquiv, midRowVStar, midRowPH]
    · simp only [midRowEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Equiv.coe_fn_symm_mk, Sum.map_inl, midRowResEquiv, midRowVStar, midRowPStar]
  -- Hence f₂ vStar c = 0 for all c : MidRowI2 m!
  have hf2 : ∀ c : MidRowI2 m, (midRowMatching m v hv1 hv2).f₂ k (midRowVStar m v) c = 0 := by
    intro c
    apply KLinMap.ext_coeff; intro e
    rw [PureMatching.coeff_f₂, KLinMap.coeff_zero]
    split_ifs with h
    · exfalso
      have hs := congrArg (midRowEquiv m v hv1 e.label).symm h
      rw [Equiv.symm_apply_apply, hsym_vStar] at hs
      rcases e with ⟨l, α, β⟩
      dsimp only at hs
      cases α <;> cases hs
    · rfl
  -- Characterize f₁ a vStar.
  have hmatch : ∀ (i : Vertex) (a : MidRowI0 m v) (α : CoordIdx m (midRowV0 m v a) i)
      (β : CoordIdx m v i),
      midRowEquiv m v hv1 i (Sum.inl ⟨a, α⟩) = ⟨midRowVStar m v, β⟩ ↔
        (∃ h : CommonIdx m v, a = midRowPH m v h ∧ β = .common h) ∨
        (a = midRowPStar m v ∧ ∃ hvi : v = i, β = .extra hvi hv1) := by
    intro i a α β
    constructor
    · intro h
      have hs := congrArg (midRowEquiv m v hv1 i).symm h
      rw [Equiv.symm_apply_apply, hsym_vStar] at hs
      cases β with
      | common h' =>
        have hEq := Sum.inl.inj hs
        exact Or.inl ⟨h', congrArg Sigma.fst hEq, rfl⟩
      | extra hvi _ =>
        have hEq := Sum.inl.inj hs
        exact Or.inr ⟨congrArg Sigma.fst hEq, hvi, rfl⟩
    · rintro (⟨h, rfl, rfl⟩ | ⟨rfl, hvi, rfl⟩)
      · rw [coordIdx_p_eq α]
        have h1 := hsym_vStar i (.common h)
        have h2 := congrArg (midRowEquiv m v hv1 i) h1
        simpa [Equiv.apply_symm_apply] using h2.symm
      · rw [coordIdx_p_eq α]
        have h1 := hsym_vStar i (.extra hvi hv1)
        have h2 := congrArg (midRowEquiv m v hv1 i) h1
        simpa [Equiv.apply_symm_apply] using h2.symm
  have hf1_pH : ∀ h : CommonIdx m v,
      KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k (midRowPH m v h) (midRowVStar m v)) =
        c_common X hv1 h := by
    intro h
    have hlt : level Vertex.p < level v := Vertex.level_p_lt_iff.mpr hv1
    simp only [KLinMap.eval, hlt, ↓reduceDIte, c_common]
    rw [sum_kUnit]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hsing : (Finset.univ : Finset (CoordIdx m .p i)) = {.common ()} := by
      ext α; simp [coordIdx_p_eq α]
    rw [hsing, Finset.sum_singleton]
    rw [Finset.sum_eq_single (.common h : CoordIdx m v i)]
    · rw [PureMatching.coeff_f₁]
      have h1 := (hmatch i (midRowPH m v h) (.common ()) (.common h)).mpr (Or.inl ⟨h, rfl, rfl⟩)
      split_ifs with hcond
      · rw [one_smul]
      · exact absurd h1 hcond
    · intro β _ hβ
      rw [PureMatching.coeff_f₁]
      have hne : midRowEquiv m v hv1 i (Sum.inl ⟨midRowPH m v h, .common ()⟩) ≠
          ⟨midRowVStar m v, β⟩ := by
        intro hm'
        rcases (hmatch i (midRowPH m v h) (.common ()) β).mp hm' with ⟨h', hh, rfl⟩ | ⟨hp, _⟩
        · have : h = h' := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hh))
          subst this; exact hβ rfl
        · simp [midRowPH, midRowPStar] at hp
      split_ifs with hcond
      · exact absurd hcond hne
      · rw [zero_smul]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hf1_pStar :
      KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k (midRowPStar m v) (midRowVStar m v)) =
        c_extra X hv1 := by
    have hlt : level Vertex.p < level v := Vertex.level_p_lt_iff.mpr hv1
    simp only [KLinMap.eval, hlt, ↓reduceDIte, PureMatching.coeff_f₁, c_extra]
    rw [Finset.sum_eq_single (⟨v, .common (), .extra rfl hv1⟩ : KUnit m .p v)]
    · have h1 := (hmatch v (midRowPStar m v) (.common ()) (.extra rfl hv1)).mpr
        (Or.inr ⟨rfl, rfl, rfl⟩)
      split_ifs with hcond
      · rw [one_smul]
      · exact absurd h1 hcond
    · intro e _ he
      have hne : midRowEquiv m v hv1 e.label (Sum.inl ⟨midRowPStar m v, e.srcCoord⟩) ≠
          ⟨midRowVStar m v, e.dstCoord⟩ := by
        intro hm'
        rcases (hmatch e.label (midRowPStar m v) e.srcCoord e.dstCoord).mp hm' with
          ⟨h', hh, _⟩ | ⟨_, hvi, hβ⟩
        · simp [midRowPH, midRowPStar] at hh
        · apply he
          rcases e with ⟨l, α, β⟩
          dsimp only at hvi hβ
          subst hvi
          rw [coordIdx_p_eq α, hβ]
      split_ifs with hcond
      · exact absurd hcond hne
      · rw [zero_smul]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hf1_other : ∀ a : MidRowI0 m v, (∀ h, a ≠ midRowPH m v h) → a ≠ midRowPStar m v →
      (midRowMatching m v hv1 hv2).f₁ k a (midRowVStar m v) = 0 := by
    intro a haH haS
    apply KLinMap.ext_coeff; intro e
    rw [PureMatching.coeff_f₁, KLinMap.coeff_zero]
    split_ifs with hm'
    · exfalso
      rcases (hmatch e.label a e.srcCoord e.dstCoord).mp hm' with ⟨h, rfl, _⟩ | ⟨rfl, _⟩
      · exact haH h rfl
      · exact haS rfl
    · rfl
  -- Prove surjectivity of midRow X hv1.
  intro z
  let y : ∀ b : MidRowI1 m v, X.X (midRowV1 m v b) := fun b ↦
    if hb : b = midRowVStar m v then hb ▸ z else 0
  have hy_ker : y ∈ LinearMap.ker (((midRowMatching m v hv1 hv2).toTest k).eval₂ X) := by
    rw [LinearMap.mem_ker]
    funext c
    change ∑ b : MidRowI1 m v,
      KLinMap.eval X ((midRowMatching m v hv1 hv2).f₂ k b c) (y b) = 0
    apply Finset.sum_eq_zero; intro b _
    by_cases hb : b = midRowVStar m v
    · subst hb; simp [hf2]
    · simp [y, hb]
  rw [← hex, LinearMap.mem_range] at hy_ker
  rcases hy_ker with ⟨x, hx⟩
  refine ⟨(fun h ↦ x (midRowPH m v h), x (midRowPStar m v)), ?_⟩
  have hval := congrFun hx (midRowVStar m v)
  change (∑ a : MidRowI0 m v,
    KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k a (midRowVStar m v)) (x a)) = z at hval
  have hright1 : (∑ a : MidRowM0 m,
      KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k (Sum.inr a) (midRowVStar m v))
        (x (Sum.inr a))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [hf1_other (Sum.inr a) (by simp [midRowPH]) (by simp [midRowPStar]),
      KLinMap.eval_zero, LinearMap.zero_apply]
  have hright2 : (∑ a : Fin (15 * bigM m),
      KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k (Sum.inl (Sum.inr a)) (midRowVStar m v))
        (x (Sum.inl (Sum.inr a)))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [hf1_other (Sum.inl (Sum.inr a)) (by simp [midRowPH]) (by simp [midRowPStar]),
      KLinMap.eval_zero, LinearMap.zero_apply]
  rw [Fintype.sum_sum_type, hright1, add_zero] at hval
  rw [Fintype.sum_sum_type, hright2, add_zero] at hval
  rw [Fintype.sum_sum_type] at hval
  have hunit : (∑ u : Unit,
      KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k (Sum.inl (Sum.inl (Sum.inr u)))
        (midRowVStar m v)) (x (Sum.inl (Sum.inl (Sum.inr u))))) =
      c_extra X hv1 (x (midRowPStar m v)) := by
    simp [hf1_pStar, midRowPStar]
  rw [hunit] at hval
  have hcomm : (∑ h : CommonIdx m v,
      KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k (midRowPH m v h) (midRowVStar m v))
        (x (midRowPH m v h))) =
      ∑ h : CommonIdx m v, c_common X hv1 h (x (midRowPH m v h)) := by
    refine Finset.sum_congr rfl (fun h _ ↦ ?_)
    rw [hf1_pH h]
  change (∑ h : CommonIdx m v,
    KLinMap.eval X ((midRowMatching m v hv1 hv2).f₁ k (midRowPH m v h) (midRowVStar m v))
      (x (midRowPH m v h))) +
    c_extra X hv1 (x (midRowPStar m v)) = z at hval
  rw [hcomm] at hval
  exact hval

end MidRowTest

/-! ### Test 4: `midCol v` injectivity -/

section MidColTest

abbrev MidColP0 (m : ℕ) := Fin (15 * bigM m)
abbrev MidColM0 (m : ℕ) := Unit ⊕ (Fin (3 * bigM m) ⊕ Fin (3 * bigM m))
abbrev MidColM2 (m : ℕ) := Fin (3 * bigM m) ⊕ Fin (3 * bigM m)
abbrev MidColT2 (m : ℕ) (v : Vertex) := (CommonIdx m v ⊕ Unit) ⊕ Fin (10 * bigM m)

abbrev MidColI0 (m : ℕ) := MidColP0 m ⊕ MidColM0 m
abbrev MidColI2 (m : ℕ) (v : Vertex) := MidColM2 m ⊕ MidColT2 m v
abbrev MidColI1 (m : ℕ) (v : Vertex) := MidColI0 m ⊕ MidColI2 m v

abbrev midColM0V (m : ℕ) (v : Vertex) : MidColM0 m → Vertex
  | Sum.inl () => v
  | Sum.inr a => oqVertex (bigM m) a

abbrev midColV0 (m : ℕ) (v : Vertex) : MidColI0 m → Vertex
  | Sum.inl _ => .p
  | Sum.inr a => midColM0V m v a

abbrev midColV2 (m : ℕ) (v : Vertex) : MidColI2 m v → Vertex
  | Sum.inl a => oqVertex (bigM m) a
  | Sum.inr _ => .t

abbrev midColV1 (m : ℕ) (v : Vertex) : MidColI1 m v → Vertex
  | Sum.inl a => midColV0 m v a
  | Sum.inr c => midColV2 m v c

abbrev midColVStar (m : ℕ) (v : Vertex) : MidColI1 m v := Sum.inl (Sum.inr (Sum.inl ()))
abbrev midColTH (m : ℕ) (v : Vertex) (h : CommonIdx m v) : MidColI2 m v :=
  Sum.inr (Sum.inl (Sum.inl h))
abbrev midColTStar (m : ℕ) (v : Vertex) : MidColI2 m v := Sum.inr (Sum.inl (Sum.inr ()))

def midColResT2Pred (m : ℕ) (v i : Vertex) :
    (Σ _c : MidColT2 m v, CoordIdx m .t i) → Prop
  | ⟨Sum.inl (Sum.inl _), .common _⟩ => True
  | ⟨Sum.inl (Sum.inr ()), .common _⟩ => v = i
  | _ => False

instance instDecMidColResT2 (m : ℕ) (v i : Vertex) :
    DecidablePred (midColResT2Pred m v i) := by
  rintro ⟨c, γ⟩
  cases c with
  | inl b =>
    cases b with
    | inl _ => cases γ <;> dsimp [midColResT2Pred] <;> infer_instance
    | inr u => cases u; cases γ <;> dsimp [midColResT2Pred] <;> infer_instance
  | inr _ => cases γ <;> dsimp [midColResT2Pred] <;> infer_instance

def midColResEquiv (m : ℕ) (v : Vertex) (hv1 : v ≠ .p) (i : Vertex) :
    { x : Σ _c : MidColT2 m v, CoordIdx m .t i // midColResT2Pred m v i x } ≃
      CoordIdx m v i where
  toFun
    | ⟨⟨Sum.inl (Sum.inl h), .common _⟩, _⟩ => .common h
    | ⟨⟨Sum.inl (Sum.inr ()), .common _⟩, hvi⟩ => .extra hvi hv1
    | ⟨⟨Sum.inl (Sum.inl _), .extra _ _⟩, h⟩ => False.elim h
    | ⟨⟨Sum.inl (Sum.inr ()), .extra _ _⟩, h⟩ => False.elim h
    | ⟨⟨Sum.inr _, .common _⟩, h⟩ => False.elim h
    | ⟨⟨Sum.inr _, .extra _ _⟩, h⟩ => False.elim h
  invFun
    | .common h => ⟨⟨Sum.inl (Sum.inl h), .common ()⟩, trivial⟩
    | .extra hvi _ => ⟨⟨Sum.inl (Sum.inr ()), .common ()⟩, hvi⟩
  left_inv := by
    rintro ⟨⟨c, γ⟩, h⟩
    cases c with
    | inl b =>
      cases b with
      | inl h' =>
        cases γ with
        | common u => cases u; rfl
        | extra _ _ => exact False.elim h
      | inr u =>
        cases u
        cases γ with
        | common u' => cases u'; rfl
        | extra _ _ => exact False.elim h
    | inr _ => cases γ <;> exact False.elim h
  right_inv := by
    rintro (h | ⟨hvi, _⟩) <;> rfl

/-- Label-`i` matching bijection for the `midCol v` injectivity test. -/
def midColEquiv (m : ℕ) (v : Vertex) (hv1 : v ≠ .p) (i : Vertex) :
    (Σ a : MidColI0 m, CoordIdx m (midColV0 m v a) i) ⊕
    (Σ c : MidColI2 m v, CoordIdx m (midColV2 m v c) i) ≃
    (Σ b : MidColI1 m v, CoordIdx m (midColV1 m v b) i) :=
  let P0 := Σ _a : MidColP0 m, CoordIdx m .p i
  let M0 := Σ a : MidColM0 m, CoordIdx m (midColM0V m v a) i
  let M0Rest := Σ a : Fin (3 * bigM m) ⊕ Fin (3 * bigM m), CoordIdx m (oqVertex (bigM m) a) i
  let M2 := Σ c : MidColM2 m, CoordIdx m (oqVertex (bigM m) c) i
  let T2All := Σ _c : MidColT2 m v, CoordIdx m .t i
  let R2 := { x : T2All // midColResT2Pred m v i x }
  let T2' := { x : T2All // ¬ midColResT2Pred m v i x }
  let R1 := CoordIdx m v i
  let M1' := M0Rest ⊕ M2
  have hP0 : Fintype.card P0 = 15 * bigM m := by
    simp [P0, MidColP0, card_coordIdx_p]
  have hM0Rest : 6 * bigM m ≤ Fintype.card M0Rest ∧ Fintype.card M0Rest ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hM0 : Fintype.card M0 = Fintype.card R1 + Fintype.card M0Rest :=
    card_sigma_unit_sum (fun a : MidColM0 m ↦ CoordIdx m (midColM0V m v a) i)
  have hM2 : 6 * bigM m ≤ Fintype.card M2 ∧ Fintype.card M2 ≤ 9 * bigM m :=
    card_oq_bounds m i
  have hrt_eq : Fintype.card (CoordIdx m .t i) = 1 + if Vertex.t = i then 1 else 0 :=
    card_coordIdx_t m i
  have hT2All : Fintype.card T2All =
      (zCount m v + 1 + 10 * bigM m) * Fintype.card (CoordIdx m .t i) := by
    simp only [T2All, MidColT2, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, card_commonIdx, Fintype.card_unit, Fintype.card_fin, smul_eq_mul]
  have hT2' : Fintype.card T2' + Fintype.card R1 = Fintype.card T2All :=
    card_compl_of_equiv (midColResT2Pred m v i) (midColResEquiv m v hv1 i)
  have hM1' : Fintype.card M1' = Fintype.card M0Rest + Fintype.card M2 := Fintype.card_sum
  have hrv_le : Fintype.card R1 ≤ zCount m v + 1 := card_coordIdx_mid_le m v i
  have hzv_le : zCount m v + 1 ≤ m ^ 26 + 2 := by have := zCount_le m v; omega
  have hM_def : bigM m = 3 * (m ^ 26 + 2) := rfl
  have hrt : Fintype.card (CoordIdx m .t i) = 1 ∨ Fintype.card (CoordIdx m .t i) = 2 := by
    rw [hrt_eq]; split_ifs <;> simp
  have hc : Fintype.card M0 ≤ Fintype.card T2All := by
    rcases hrt with h | h <;> rw [h] at hT2All <;> omega
  have hw₁ : Fintype.card T2All ≤ Fintype.card P0 + Fintype.card M0 := by
    rcases hrt with h | h <;> rw [h] at hT2All <;> omega
  have hd : Fintype.card M2 ≤ Fintype.card P0 := by omega
  have hu₁ : Fintype.card P0 ≤ Fintype.card T2' + Fintype.card M2 := by
    rcases hrt with h | h <;> rw [h] at hT2All <;> omega
  have hbal : Fintype.card P0 + Fintype.card M0 + Fintype.card T2' + Fintype.card M2 =
      Fintype.card P0 + Fintype.card M1' + Fintype.card T2All := by omega
  let sw : (P0 ⊕ M0) ⊕ (M2 ⊕ T2') ≃ P0 ⊕ M1' ⊕ T2All := sixWayEquiv hc hw₁ hd hu₁ hbal
  let leftE :
      (Σ a : MidColI0 m, CoordIdx m (midColV0 m v a) i) ⊕
      (Σ c : MidColI2 m v, CoordIdx m (midColV2 m v c) i) ≃
      R2 ⊕ ((P0 ⊕ M0) ⊕ (M2 ⊕ T2')) :=
    { toFun
        | Sum.inl ⟨Sum.inl p, α⟩ => Sum.inr (Sum.inl (Sum.inl ⟨p, α⟩))
        | Sum.inl ⟨Sum.inr m0, α⟩ => Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩))
        | Sum.inr ⟨Sum.inl m2, α⟩ => Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩))
        | Sum.inr ⟨Sum.inr t2, γ⟩ =>
          if h : midColResT2Pred m v i ⟨t2, γ⟩ then Sum.inl ⟨⟨t2, γ⟩, h⟩
          else Sum.inr (Sum.inr (Sum.inr ⟨⟨t2, γ⟩, h⟩))
      invFun
        | Sum.inl ⟨⟨t2, γ⟩, _⟩ => Sum.inr ⟨Sum.inr t2, γ⟩
        | Sum.inr (Sum.inl (Sum.inl ⟨p, α⟩)) => Sum.inl ⟨Sum.inl p, α⟩
        | Sum.inr (Sum.inl (Sum.inr ⟨m0, α⟩)) => Sum.inl ⟨Sum.inr m0, α⟩
        | Sum.inr (Sum.inr (Sum.inl ⟨m2, α⟩)) => Sum.inr ⟨Sum.inl m2, α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨⟨t2, γ⟩, _⟩)) => Sum.inr ⟨Sum.inr t2, γ⟩
      left_inv := by
        rintro (⟨(p | m0), α⟩ | ⟨(m2 | t2), γ⟩)
        · rfl
        · rfl
        · rfl
        · by_cases h : midColResT2Pred m v i ⟨t2, γ⟩ <;> simp [h]
      right_inv := by
        rintro (⟨⟨t2, γ⟩, h⟩ | ((⟨p, α⟩ | ⟨m0, α⟩) | (⟨m2, α⟩ | ⟨⟨t2, γ⟩, h⟩)))
        · simp [h]
        · rfl
        · rfl
        · rfl
        · simp [h] }
  let rightE :
      R1 ⊕ (P0 ⊕ M1' ⊕ T2All) ≃ Σ b : MidColI1 m v, CoordIdx m (midColV1 m v b) i :=
    { toFun
        | Sum.inl r => ⟨Sum.inl (Sum.inr (Sum.inl ())), r⟩
        | Sum.inr (Sum.inl ⟨p, α⟩) => ⟨Sum.inl (Sum.inl p), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨mr, α⟩))) => ⟨Sum.inl (Sum.inr (Sum.inr mr)), α⟩
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩))) => ⟨Sum.inr (Sum.inl m2), α⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨t1, α⟩)) => ⟨Sum.inr (Sum.inr t1), α⟩
      invFun
        | ⟨Sum.inl (Sum.inl p), α⟩ => Sum.inr (Sum.inl ⟨p, α⟩)
        | ⟨Sum.inl (Sum.inr (Sum.inl ())), r⟩ => Sum.inl r
        | ⟨Sum.inl (Sum.inr (Sum.inr mr)), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨mr, α⟩)))
        | ⟨Sum.inr (Sum.inl m2), α⟩ => Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨m2, α⟩)))
        | ⟨Sum.inr (Sum.inr t1), α⟩ => Sum.inr (Sum.inr (Sum.inr ⟨t1, α⟩))
      left_inv := by rintro (r | (⟨p, α⟩ | ((⟨mr, α⟩ | ⟨m2, α⟩) | ⟨t1, α⟩))) <;> rfl
      right_inv := by rintro ⟨((p | (⟨⟩ | mr)) | (m2 | t1)), α⟩ <;> rfl }
  leftE.trans (((midColResEquiv m v hv1 i).sumCongr sw).trans rightE)

/-- Pure matching for the `midCol v` injectivity test at a middle vertex `v`. -/
abbrev midColMatching (m : ℕ) (v : Vertex) (hv1 : v ≠ .p) (hv2 : v ≠ .t) : PureMatching m where
  I₀ := MidColI0 m
  I₁ := MidColI1 m v
  I₂ := MidColI2 m v
  v₀ := midColV0 m v
  v₁ := midColV1 m v
  v₂ := midColV2 m v
  equiv := midColEquiv m v hv1
  level_left := by
    intro i ⟨a, α⟩
    cases a with
    | inl p =>
      simp only [midColEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      split
      · cases ‹_›
      · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_P0_ne_inl _ _ _ _ _ _ _)
      · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
      · exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) _)
      · simp [level]
    | inr m0 =>
      simp only [midColEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M0_val]
      cases m0 with
      | inl _ => exact Vertex.level_lt_t_iff.mpr hv2
      | inr mr => exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) mr)
  level_right := by
    intro i ⟨c, γ⟩
    cases c with
    | inl m2 =>
      simp only [midColEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
      rw [sixWayEquiv_M2_val]
      exact Vertex.level_p_lt_iff.mpr (oqVertex_ne_p (bigM m) m2)
    | inr t2 =>
      by_cases hres : midColResT2Pred m v i ⟨t2, γ⟩
      · simp only [midColEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inl]
        exact Vertex.level_lt_t_iff.mpr hv2
      · simp only [midColEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hres, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inr]
        split
        · cases ‹_›
        · simp [level]
        · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
        · exact Vertex.level_lt_t_iff.mpr (oqVertex_ne_t (bigM m) _)
        · exact absurd (Sum.inr.inj ‹_›) (sixWayEquiv_T2_ne_inr_inr _ _ _ _ _ _ _)

/-- Extracting `midCol X hv1 hv2` injectivity from middle exactness of `midColMatching`. -/
lemma midCol_inj_of_exact {k : Type u} [Field k] {m : ℕ}
    (v : Vertex) (hv1 : v ≠ .p) (hv2 : v ≠ .t) (X : KRep k m)
    (hex : ((midColMatching m v hv1 hv2).toTest k).IsExactAtMid X) :
    Function.Injective (midCol X hv1 hv2) := by
  -- Inverse image of ⟨midColVStar m v, β⟩ is ALWAYS in Sum.inr!
  have hsym_vStar : ∀ (i : Vertex) (β : CoordIdx m v i),
      (midColEquiv m v hv1 i).symm ⟨midColVStar m v, β⟩ =
        match β with
        | .common h => Sum.inr ⟨midColTH m v h, .common ()⟩
        | .extra _ _ => Sum.inr ⟨midColTStar m v, .common ()⟩ := by
    intro i β
    rcases β with ⟨h⟩ | ⟨hvi, hvp⟩
    · simp only [midColEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Equiv.coe_fn_symm_mk, Sum.map_inl, midColResEquiv, midColVStar, midColTH]
    · simp only [midColEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Equiv.coe_fn_symm_mk, Sum.map_inl, midColResEquiv, midColVStar, midColTStar]
  -- Hence f₁ a vStar = 0 for all a : MidColI0 m!
  have hf1 : ∀ a : MidColI0 m, (midColMatching m v hv1 hv2).f₁ k a (midColVStar m v) = 0 := by
    intro a
    apply KLinMap.ext_coeff; intro e
    rw [PureMatching.coeff_f₁, KLinMap.coeff_zero]
    split_ifs with h
    · exfalso
      have hs := congrArg (midColEquiv m v hv1 e.label).symm h
      rw [Equiv.symm_apply_apply, hsym_vStar] at hs
      rcases e with ⟨l, β, γ⟩
      dsimp only at hs
      cases γ <;> cases hs
    · rfl
  -- Characterize f₂ vStar c.
  have hmatch : ∀ (i : Vertex) (c : MidColI2 m v) (γ : CoordIdx m (midColV2 m v c) i)
      (β : CoordIdx m v i),
      midColEquiv m v hv1 i (Sum.inr ⟨c, γ⟩) = ⟨midColVStar m v, β⟩ ↔
        (∃ (h : CommonIdx m v) (hc : c = midColTH m v h), (hc ▸ γ) = .common () ∧ β = .common h) ∨
        (∃ (hc : c = midColTStar m v) (hvi : v = i), (hc ▸ γ) = .common () ∧ β = .extra hvi hv1) := by
    intro i c γ β
    constructor
    · intro h
      have hs := congrArg (midColEquiv m v hv1 i).symm h
      rw [Equiv.symm_apply_apply, hsym_vStar] at hs
      cases β with
      | common h' =>
        have hEq := Sum.inr.inj hs
        cases hEq
        exact Or.inl ⟨h', rfl, rfl, rfl⟩
      | extra hvi _ =>
        have hEq := Sum.inr.inj hs
        cases hEq
        exact Or.inr ⟨rfl, hvi, rfl, rfl⟩
    · rintro (⟨h, rfl, rfl, rfl⟩ | ⟨rfl, hvi, rfl, rfl⟩)
      · have h1 := hsym_vStar i (.common h)
        have h2 := congrArg (midColEquiv m v hv1 i) h1
        simpa [Equiv.apply_symm_apply] using h2.symm
      · have h1 := hsym_vStar i (.extra hvi hv1)
        have h2 := congrArg (midColEquiv m v hv1 i) h1
        simpa [Equiv.apply_symm_apply] using h2.symm
  have hf2_tH : ∀ h : CommonIdx m v,
      KLinMap.eval X ((midColMatching m v hv1 hv2).f₂ k (midColVStar m v) (midColTH m v h)) =
        d_common X hv2 h := by
    intro h
    have hlt : level v < level Vertex.t := Vertex.level_lt_t_iff.mpr hv2
    simp only [KLinMap.eval, hlt, ↓reduceDIte, d_common]
    rw [sum_kUnit]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Finset.sum_eq_single (.common h : CoordIdx m v i)]
    · rw [Finset.sum_eq_single (.common () : CoordIdx m .t i)]
      · rw [PureMatching.coeff_f₂]
        have h1 := (hmatch i (midColTH m v h) (.common ()) (.common h)).mpr
          (Or.inl ⟨h, rfl, rfl, rfl⟩)
        split_ifs with hcond
        · rw [one_smul]
        · exact absurd h1 hcond
      · intro γ _ hγ
        rw [PureMatching.coeff_f₂]
        have hne : midColEquiv m v hv1 i (Sum.inr ⟨midColTH m v h, γ⟩) ≠
            ⟨midColVStar m v, .common h⟩ := by
          intro hm'
          rcases (hmatch i (midColTH m v h) γ (.common h)).mp hm' with ⟨h', hc, hγ', _⟩ | ⟨hc, _⟩
          · have : h = h' := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hc))
            subst this; exact hγ hγ'
          · simp [midColTH, midColTStar] at hc
        split_ifs with hcond
        · exact absurd hcond hne
        · rw [zero_smul]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · intro β _ hβ
      apply Finset.sum_eq_zero; intro γ _
      rw [PureMatching.coeff_f₂]
      have hne : midColEquiv m v hv1 i (Sum.inr ⟨midColTH m v h, γ⟩) ≠ ⟨midColVStar m v, β⟩ := by
        intro hm'
        rcases (hmatch i (midColTH m v h) γ β).mp hm' with ⟨h', hc, _, rfl⟩ | ⟨hc, _⟩
        · have : h = h' := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hc))
          subst this; exact hβ rfl
        · simp [midColTH, midColTStar] at hc
      split_ifs with hcond
      · exact absurd hcond hne
      · rw [zero_smul]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hf2_tStar :
      KLinMap.eval X ((midColMatching m v hv1 hv2).f₂ k (midColVStar m v) (midColTStar m v)) =
        d_extra X hv1 hv2 := by
    have hlt : level v < level Vertex.t := Vertex.level_lt_t_iff.mpr hv2
    simp only [KLinMap.eval, hlt, ↓reduceDIte, PureMatching.coeff_f₂, d_extra]
    rw [Finset.sum_eq_single (⟨v, .extra rfl hv1, .common ()⟩ : KUnit m v .t)]
    · have h1 := (hmatch v (midColTStar m v) (.common ()) (.extra rfl hv1)).mpr
        (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      split_ifs with hcond
      · rw [one_smul]
      · exact absurd h1 hcond
    · intro e _ he
      have hne : midColEquiv m v hv1 e.label (Sum.inr ⟨midColTStar m v, e.dstCoord⟩) ≠
          ⟨midColVStar m v, e.srcCoord⟩ := by
        intro hm'
        rcases (hmatch e.label (midColTStar m v) e.dstCoord e.srcCoord).mp hm' with
          ⟨_, hc, _⟩ | ⟨_, hvi, hγ, hβ⟩
        · simp [midColTH, midColTStar] at hc
        · apply he
          rcases e with ⟨l, β, γ⟩
          dsimp only at hvi hγ hβ
          subst hvi
          rw [hβ, hγ]
      split_ifs with hcond
      · exact absurd hcond hne
      · rw [zero_smul]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hf2_other : ∀ c : MidColI2 m v, (∀ h, c ≠ midColTH m v h) → c ≠ midColTStar m v →
      (midColMatching m v hv1 hv2).f₂ k (midColVStar m v) c = 0 := by
    intro c hcH hcS
    apply KLinMap.ext_coeff; intro e
    rw [PureMatching.coeff_f₂, KLinMap.coeff_zero]
    split_ifs with hm'
    · exfalso
      rcases (hmatch e.label c e.dstCoord e.srcCoord).mp hm' with ⟨h, rfl, _⟩ | ⟨rfl, _⟩
      · exact hcH h rfl
      · exact hcS rfl
    · rfl
  -- Prove injectivity of midCol X hv1 hv2 via kernel = 0.
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz1 : ∀ h : CommonIdx m v, d_common X hv2 h z = 0 :=
    fun h ↦ congrFun (congrArg Prod.fst hz) h
  have hz2 : d_extra X hv1 hv2 z = 0 := congrArg Prod.snd hz
  let y : ∀ b : MidColI1 m v, X.X (midColV1 m v b) := fun b ↦
    if hb : b = midColVStar m v then hb ▸ z else 0
  have hy_ker : y ∈ LinearMap.ker (((midColMatching m v hv1 hv2).toTest k).eval₂ X) := by
    rw [LinearMap.mem_ker]
    funext c
    change ∑ b : MidColI1 m v,
      KLinMap.eval X ((midColMatching m v hv1 hv2).f₂ k b c) (y b) = 0
    rw [Finset.sum_eq_single (midColVStar m v)]
    · simp only [y, ↓reduceDIte]
      cases c with
      | inl m2 =>
        rw [hf2_other (Sum.inl m2) (by simp [midColTH]) (by simp [midColTStar]),
          KLinMap.eval_zero, LinearMap.zero_apply]
      | inr t2 =>
        cases t2 with
        | inl b =>
          cases b with
          | inl h =>
            change KLinMap.eval X ((midColMatching m v hv1 hv2).f₂ k (midColVStar m v)
              (midColTH m v h)) z = 0
            rw [hf2_tH h, hz1 h]
          | inr u =>
            cases u
            change KLinMap.eval X ((midColMatching m v hv1 hv2).f₂ k (midColVStar m v)
              (midColTStar m v)) z = 0
            rw [hf2_tStar, hz2]
        | inr k' =>
          rw [hf2_other (Sum.inr (Sum.inr k')) (by simp [midColTH]) (by simp [midColTStar]),
            KLinMap.eval_zero, LinearMap.zero_apply]
    · intro b _ hb; simp [y, hb]
    · intro hm'; exact absurd (Finset.mem_univ (midColVStar m v)) hm'
  rw [← hex, LinearMap.mem_range] at hy_ker
  rcases hy_ker with ⟨w, hw⟩
  have hval := congrFun hw (midColVStar m v)
  change (∑ a : MidColI0 m,
    KLinMap.eval X ((midColMatching m v hv1 hv2).f₁ k a (midColVStar m v)) (w a)) =
    y (midColVStar m v) at hval
  simp only [hf1, KLinMap.eval_zero, LinearMap.zero_apply, Finset.sum_const_zero] at hval
  simpa [y] using hval.symm

end MidColTest

/-! ## Section 6: Finite index `KTestIdx`, the complete test family `allKTests`, and main theorems -/

/-- Index type for the 32 three-term `K`-tests characterizing matrix diagrams:
`tRow` (1), `tTest` (1), `midRow v` (15 middle vertices), and `midCol v` (15 middle vertices). -/
inductive KTestIdx : Type
  | tRow
  | tTest
  | midRow (v : Vertex) (hv1 : v ≠ .p) (hv2 : v ≠ .t)
  | midCol (v : Vertex) (hv1 : v ≠ .p) (hv2 : v ≠ .t)
  deriving DecidableEq

/-- Equivalence identifying `KTestIdx` with a finite sum of `Unit`s and middle vertices. -/
def kTestIdxEquiv :
    KTestIdx ≃
      Unit ⊕ Unit ⊕ { v : Vertex // v ≠ .p ∧ v ≠ .t } ⊕ { v : Vertex // v ≠ .p ∧ v ≠ .t } where
  toFun
    | .tRow => Sum.inl ()
    | .tTest => Sum.inr (Sum.inl ())
    | .midRow v hv1 hv2 => Sum.inr (Sum.inr (Sum.inl ⟨v, hv1, hv2⟩))
    | .midCol v hv1 hv2 => Sum.inr (Sum.inr (Sum.inr ⟨v, hv1, hv2⟩))
  invFun
    | Sum.inl () => .tRow
    | Sum.inr (Sum.inl ()) => .tTest
    | Sum.inr (Sum.inr (Sum.inl ⟨v, hv1, hv2⟩)) => .midRow v hv1 hv2
    | Sum.inr (Sum.inr (Sum.inr ⟨v, hv1, hv2⟩)) => .midCol v hv1 hv2
  left_inv
    | .tRow => rfl
    | .tTest => rfl
    | .midRow _ _ _ => rfl
    | .midCol _ _ _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl ()) => rfl
    | Sum.inr (Sum.inr (Sum.inl ⟨_, _, _⟩)) => rfl
    | Sum.inr (Sum.inr (Sum.inr ⟨_, _, _⟩)) => rfl

instance instFintypeKTestIdx : Fintype KTestIdx :=
  Fintype.ofEquiv _ kTestIdxEquiv.symm

/-- The explicit finite family of 32 three-term `K`-tests characterizing matrix diagrams. -/
def allKTests (k : Type u) [Field k] (m : ℕ) (_hm : 0 < m) :
    KTestIdx → ThreeTermKTest k m
  | .tRow => (tRowMatching m).toTest k
  | .tTest => (tTestMatching m).toTest k
  | .midRow v hv1 hv2 => (midRowMatching m v hv1 hv2).toTest k
  | .midCol v hv1 hv2 => (midColMatching m v hv1 hv2).toTest k

/-- Every test in `allKTests` is short exact on every arbitrary-dimensional matrix diagram
`matrixDiag k m L`. -/
theorem allKTests_shortExact_matrixDiag {k : Type u} [Field k] {m : ℕ} (hm : 0 < m)
    (L : Vertex → Type u) [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    (idx : KTestIdx) :
    (allKTests k m hm idx).IsShortExact (matrixDiag k m L) := by
  cases idx with
  | tRow => exact (tRowMatching m).toTest_shortExact_matrixDiag k L
  | tTest => exact (tTestMatching m).toTest_shortExact_matrixDiag k L
  | midRow v hv1 hv2 => exact (midRowMatching m v hv1 hv2).toTest_shortExact_matrixDiag k L
  | midCol v hv1 hv2 => exact (midColMatching m v hv1 hv2).toTest_shortExact_matrixDiag k L

/-- Middle exactness of all 32 three-term tests on an arbitrary-dimensional `K`-representation
`X` implies `RecognitionCond X`. -/
theorem recognitionCond_of_allKTests_exact {k : Type u} [Field k] {m : ℕ} (hm : 0 < m)
    (X : KRep k m) (h : ∀ idx : KTestIdx, (allKTests k m hm idx).IsExactAtMid X) :
    RecognitionCond X where
  tRow_surj := tRow_surj_of_exact X (h .tRow)
  midRow_surj v hv1 hv2 := midRow_surj_of_exact v hv1 hv2 X (h (.midRow v hv1 hv2))
  midCol_inj v hv1 hv2 := midCol_inj_of_exact v hv1 hv2 X (h (.midCol v hv1 hv2))
  tTest_inj := tTest_inj_of_exact X (h .tTest)

/-- **Three-term test characterization of matrix diagrams**: an arbitrary-dimensional
`K`-representation `X` is isomorphic to `matrixDiag k m L` (for some family of `k`-vector spaces
`L`) if and only if all 32 three-term `K`-tests in `allKTests` are exact at their middle term on
`X`. -/
theorem isMatrixDiag_iff_allKTests_exact {k : Type u} [Field k] {m : ℕ} (hm : 0 < m)
    (X : KRep k m) :
    (∃ (L : Vertex → Type u) (_ : ∀ i, AddCommGroup (L i)) (_ : ∀ i, Module k (L i)),
      Nonempty (KRepIso (matrixDiag k m L) X)) ↔
      ∀ idx : KTestIdx, (allKTests k m hm idx).IsExactAtMid X := by
  constructor
  · rintro ⟨L, _, _, ⟨e⟩⟩ idx
    exact (allKTests k m hm idx).isExactAtMid_of_iso e
      (allKTests_shortExact_matrixDiag hm L idx).2.2
  · intro h
    exact (kRep_recognition_iff X).mpr (recognitionCond_of_allKTests_exact hm X h)

end GorensteinSymmetry.Part4
