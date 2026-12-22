module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The five-level quiver and its category of matrix units -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! ## Section 1: The 17 vertices and 5 levels -/

/-- The 17 vertices `{p} < {o} < {0, …, 12} < {q} < {t}` of the quiver. -/
inductive Vertex : Type
  | p
  | o
  | line (a : Fin 13)
  | q
  | t
  deriving DecidableEq, Repr

namespace Vertex

/-- The 5 levels: `p ↦ 0`, `o ↦ 1`, `line _ ↦ 2`, `q ↦ 3`, `t ↦ 4`. -/
def level : Vertex → Fin 5
  | .p => 0
  | .o => 1
  | .line _ => 2
  | .q => 3
  | .t => 4

/-- Whether a vertex lies on the 13-vertex line `0, …, 12`. -/
def isLine : Vertex → Bool
  | .line _ => true
  | _ => false

/-- Whether a vertex lies outside the line (i.e. `p, o, q, t`). -/
def isOutside (v : Vertex) : Bool := !isLine v

/-- Strict linear index `Vertex → Fin 17` refining the level order. -/
def toFin : Vertex → Fin 17
  | .p => ⟨0, by decide⟩
  | .o => ⟨1, by decide⟩
  | .line a => ⟨a.val + 2, by omega⟩
  | .q => ⟨15, by decide⟩
  | .t => ⟨16, by decide⟩

/-- Inverse of `Vertex.toFin`. -/
def ofFin (n : Fin 17) : Vertex :=
  if n.val = 0 then .p
  else if n.val = 1 then .o
  else if h : n.val < 15 then .line ⟨n.val - 2, by omega⟩
  else if n.val = 15 then .q
  else .t

lemma ofFin_toFin (v : Vertex) : ofFin (toFin v) = v := by
  cases v with
  | p => rfl
  | o => rfl
  | line a =>
    simp only [toFin, ofFin]
    have h2 : a.val + 2 ≠ 1 := by omega
    have h3 : a.val + 2 < 15 := by omega
    simp [h2, h3]
  | q => rfl
  | t => rfl

lemma toFin_ofFin (n : Fin 17) : toFin (ofFin n) = n := by
  fin_cases n <;> rfl

/-- Equivalence `Vertex ≃ Fin 17` defining the linear order on vertices. -/
def idx : Vertex ≃ Fin 17 where
  toFun := toFin
  invFun := ofFin
  left_inv := ofFin_toFin
  right_inv := toFin_ofFin

instance : Fintype Vertex :=
  Fintype.ofEquiv (Fin 17) idx.symm

lemma card_vertex : Fintype.card Vertex = 17 := by
  rw [Fintype.card_congr idx, Fintype.card_fin]

/-- Strict total order on `Vertex` induced by `Vertex.idx`. -/
instance : LinearOrder Vertex :=
  LinearOrder.lift' idx idx.injective

lemma lt_iff_idx_lt {v w : Vertex} : v < w ↔ idx v < idx w := Iff.rfl

lemma le_iff_idx_le {v w : Vertex} : v ≤ w ↔ idx v ≤ idx w := Iff.rfl

lemma p_le (v : Vertex) : Vertex.p ≤ v := by
  change (idx .p).val ≤ (idx v).val
  simp [idx, toFin]

lemma level_lt_imp_lt {v w : Vertex} (h : level v < level w) : v < w := by
  change (toFin v).val < (toFin w).val
  cases v <;> cases w <;> simp only [level, toFin, Fin.lt_def] at h ⊢ <;> omega

lemma level_eq_zero_iff {v : Vertex} : level v = 0 ↔ v = .p := by
  cases v <;> simp [level]

lemma level_eq_four_iff {v : Vertex} : level v = 4 ↔ v = .t := by
  cases v <;> simp [level]

lemma level_p_lt_iff {v : Vertex} : level .p < level v ↔ v ≠ .p := by
  cases v <;> simp [level]

lemma level_lt_t_iff {v : Vertex} : level v < level .t ↔ v ≠ .t := by
  cases v <;> simp [level]

lemma ne_p_of_level_lt {u v : Vertex} (h : level u < level v) : v ≠ .p := by
  intro hv
  subst hv
  exact Nat.not_lt_zero _ h

/-- Canonical representative vertex in each of the 5 levels. -/
def canonVertex : Fin 5 → Vertex
  | ⟨0, _⟩ => .p
  | ⟨1, _⟩ => .o
  | ⟨2, _⟩ => .line ⟨0, by decide⟩
  | ⟨3, _⟩ => .q
  | ⟨4, _⟩ => .t

@[simp]
lemma level_canonVertex (ℓ : Fin 5) : level (canonVertex ℓ) = ℓ := by
  fin_cases ℓ <;> rfl

end Vertex

export Vertex (level isLine isOutside)

/-! ## Section 2: Common space `H`, coordinate indices, and unimodularity -/

/-- A tag is a basis index of `W = k^m ⊗ k^m`, i.e., an ordered pair in `Fin m × Fin m`. -/
abbrev Tag (m : ℕ) : Type := Fin m × Fin m

/-- The first tag `(0, 0)` when `0 < m`. -/
def tagZero {m : ℕ} (hm : 0 < m) : Tag m := (⟨0, hm⟩, ⟨0, hm⟩)

/-- Basis index set of the common tensor space `H = (⨂_{a=1}^{12} W_a) ⊗ W'`, of size `m ^ 26`. -/
abbrev HIdx (m : ℕ) : Type := (Fin 12 → Tag m) × Tag m

/-- The distinguished first basis vector of `H` when `0 < m`. -/
def hZero {m : ℕ} (hm : 0 < m) : HIdx m := (fun _ ↦ tagZero hm, tagZero hm)

lemma card_tag (m : ℕ) : Fintype.card (Tag m) = m ^ 2 := by
  simp [Tag, pow_two]

lemma card_hIdx (m : ℕ) : Fintype.card (HIdx m) = m ^ 26 := by
  simp only [HIdx, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- Common coordinate indices at vertex `v`: `HIdx m` on the line, `Unit` outside. -/
def CommonIdx (m : ℕ) : Vertex → Type
  | .line _ => HIdx m
  | _ => Unit

instance instDecidableEqCommonIdx (m : ℕ) : ∀ v : Vertex, DecidableEq (CommonIdx m v)
  | .p => inferInstanceAs (DecidableEq Unit)
  | .o => inferInstanceAs (DecidableEq Unit)
  | .line _ => inferInstanceAs (DecidableEq (HIdx m))
  | .q => inferInstanceAs (DecidableEq Unit)
  | .t => inferInstanceAs (DecidableEq Unit)

instance instFintypeCommonIdx (m : ℕ) : ∀ v : Vertex, Fintype (CommonIdx m v)
  | .p => inferInstanceAs (Fintype Unit)
  | .o => inferInstanceAs (Fintype Unit)
  | .line _ => inferInstanceAs (Fintype (HIdx m))
  | .q => inferInstanceAs (Fintype Unit)
  | .t => inferInstanceAs (Fintype Unit)

/-- Distinguished common coordinate at vertex `v` when `0 < m`. -/
def commonZero {m : ℕ} (hm : 0 < m) : (v : Vertex) → CommonIdx m v
  | .line _ => hZero hm
  | .p => ()
  | .o => ()
  | .q => ()
  | .t => ()

/-- Number `z_v` of common coordinates per label at vertex `v`: `m ^ 26` on the line, `1` outside. -/
def zCount (m : ℕ) : Vertex → ℕ
  | .line _ => m ^ 26
  | _ => 1

lemma card_commonIdx (m : ℕ) (v : Vertex) : Fintype.card (CommonIdx m v) = zCount m v := by
  cases v with
  | p => rfl
  | o => rfl
  | line _ => exact card_hIdx m
  | q => rfl
  | t => rfl

/-- Coordinate index of label `i` inside the right `S`-space `V_v` at vertex `v`. -/
inductive CoordIdx (m : ℕ) (v i : Vertex) : Type
  | common (h : CommonIdx m v)
  | extra (hvi : v = i) (hvp : v ≠ Vertex.p)
  deriving DecidableEq

/-- Distinguished common coordinate in `CoordIdx m v i` when `0 < m`. -/
def coordZero {m : ℕ} (hm : 0 < m) (v i : Vertex) : CoordIdx m v i :=
  .common (commonZero hm v)

/-- Equivalence identifying `CoordIdx m v i` with `CommonIdx m v ⊕ { u : Unit // v = i ∧ v ≠ .p }`. -/
def coordIdxEquiv (m : ℕ) (v i : Vertex) :
    CoordIdx m v i ≃ CommonIdx m v ⊕ { _u : Unit // v = i ∧ v ≠ Vertex.p } where
  toFun
    | .common h => Sum.inl h
    | .extra hvi hvp => Sum.inr ⟨(), hvi, hvp⟩
  invFun
    | Sum.inl h => .common h
    | Sum.inr ⟨(), hvi, hvp⟩ => .extra hvi hvp
  left_inv
    | .common _ => rfl
    | .extra _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨(), _, _⟩ => rfl

instance instFintypeCoordIdx (m : ℕ) (v i : Vertex) : Fintype (CoordIdx m v i) :=
  Fintype.ofEquiv _ (coordIdxEquiv m v i).symm

lemma card_coordIdx (m : ℕ) (v i : Vertex) :
    Fintype.card (CoordIdx m v i) = zCount m v + if v = i ∧ v ≠ Vertex.p then 1 else 0 := by
  rw [Fintype.card_congr (coordIdxEquiv m v i), Fintype.card_sum, card_commonIdx]
  by_cases h : v = i ∧ v ≠ Vertex.p
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
    have e : { _u : Unit // v = i ∧ v ≠ Vertex.p } ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨(), h⟩
        left_inv := fun ⟨(), _⟩ ↦ rfl
        right_inv := fun () ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_unit]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    have : IsEmpty { _u : Unit // v = i ∧ v ≠ Vertex.p } := ⟨fun x ↦ h x.2⟩
    rw [Fintype.card_eq_zero]

/-- At vertex `p`, every coordinate index is `.common ()`. -/
lemma coordIdx_p_eq {m : ℕ} {i : Vertex} (α : CoordIdx m .p i) : α = .common () := by
  cases α with
  | common h => cases h; rfl
  | extra _ hvp => exact absurd rfl hvp

/-- The `17 × 17` multiplicity matrix `T_{v, i} = dim_k (V_v)_i`. -/
def multMatrix (m : ℕ) (v i : Vertex) : ℕ :=
  Fintype.card (CoordIdx m v i)

lemma multMatrix_eq (m : ℕ) (v i : Vertex) :
    multMatrix m v i = zCount m v + if v = i ∧ v ≠ Vertex.p then 1 else 0 :=
  card_coordIdx m v i

lemma multMatrix_pos {m : ℕ} (hm : 0 < m) (v i : Vertex) : 0 < multMatrix m v i := by
  rw [multMatrix_eq]
  have hz : 0 < zCount m v := by
    cases v with
    | line _ => exact pow_pos hm 26
    | p => simp [zCount]
    | o => simp [zCount]
    | q => simp [zCount]
    | t => simp [zCount]
  omega

/-- The multiplicity matrix `T` is unimodular over `ℤ`: `det T = 1`. -/
theorem multMatrix_det_int (m : ℕ) :
    Matrix.det (fun v i : Vertex ↦ (multMatrix m v i : ℤ)) = 1 := by
  let A : Matrix Vertex Vertex ℤ := fun v i ↦ (multMatrix m v i : ℤ)
  let L : Matrix Vertex Vertex ℤ :=
    fun v w ↦ (if v = w then (1 : ℤ) else 0) +
      (if v ≠ Vertex.p ∧ w = Vertex.p then (zCount m v : ℤ) else 0)
  let U : Matrix Vertex Vertex ℤ :=
    fun v w ↦ if v = Vertex.p then 1 else if v = w then 1 else 0
  have hLU : A = L * U := by
    ext v i
    rw [Matrix.mul_apply]
    by_cases hv : v = Vertex.p
    · subst hv
      rw [Finset.sum_eq_single Vertex.p]
      · simp [A, L, U, multMatrix_eq, zCount]
      · intro w _ hw
        simp [L, Ne.symm hw]
      · intro hp; exact absurd (Finset.mem_univ _) hp
    · have hsum :
          ∑ w : Vertex, L v w * U w i = L v Vertex.p * U Vertex.p i + L v v * U v i := by
        rw [← Finset.sum_subset (s₁ := {Vertex.p, v}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (Ne.symm hv)]
        · intro w _ hw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          simp [L, Ne.symm hw.2, hw.1]
      rw [hsum]
      by_cases hvi : v = i
      · subst hvi; simp [A, L, U, multMatrix_eq, hv]
      · simp [A, L, U, multMatrix_eq, hv, hvi]
  have hL_tri : L.IsLowerTriangular := by
    intro v w hlt
    have hne : v ≠ w := ne_of_lt hlt
    have hwp : w ≠ Vertex.p := by
      intro hw
      subst hw
      exact not_lt_of_ge (Vertex.p_le v) hlt
    simp [L, hne, hwp]
  have hU_tri : U.IsUpperTriangular := by
    intro v w hlt
    have hne : v ≠ w := ne_of_gt hlt
    have hvp : v ≠ Vertex.p := by
      intro hv
      subst hv
      exact not_lt_of_ge (Vertex.p_le w) hlt
    simp [U, hvp, hne]
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    apply Finset.prod_eq_one
    intro v _
    by_cases hv : v = Vertex.p <;> simp [L, hv]
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    apply Finset.prod_eq_one
    intro v _
    by_cases hv : v = Vertex.p <;> simp [U, hv]
  change A.det = 1
  rw [hLU, Matrix.det_mul, hdetL, hdetU, one_mul]

/-! ## Section 3: The finite directed matrix-unit category `K`, `KRep`, and `matrixDiag` -/

/-- A label-preserving matrix-unit arrow in `K` from vertex `v` to vertex `w`. -/
structure KUnit (m : ℕ) (v w : Vertex) : Type where
  label : Vertex
  srcCoord : CoordIdx m v label
  dstCoord : CoordIdx m w label
  deriving DecidableEq

/-- Partial composition of matrix units in `K`: returns `some` iff labels and middle coordinates
match, and `none` (representing zero) otherwise. -/
def KUnit.comp? {m : ℕ} {u v w : Vertex} (e₂ : KUnit m v w) (e₁ : KUnit m u v) :
    Option (KUnit m u w) :=
  if h : e₁.label = e₂.label then
    if (h ▸ e₁.dstCoord) = e₂.srcCoord then
      some ⟨e₁.label, e₁.srcCoord, h.symm ▸ e₂.dstCoord⟩
    else
      none
  else
    none

@[simp]
lemma KUnit.comp?_same {m : ℕ} {u v w : Vertex} (i : Vertex)
    (α : CoordIdx m u i) (β : CoordIdx m v i) (γ : CoordIdx m w i) :
    (KUnit.mk i β γ).comp? (KUnit.mk i α β) = some (KUnit.mk i α γ) := by
  simp [KUnit.comp?]

lemma KUnit.comp?_same_iff {m : ℕ} {u v w : Vertex} (i : Vertex)
    (α : CoordIdx m u i) (β β' : CoordIdx m v i) (γ : CoordIdx m w i) :
    (KUnit.mk i β' γ).comp? (KUnit.mk i α β) =
      if β = β' then some (KUnit.mk i α γ) else none := by
  simp [KUnit.comp?]

lemma KUnit.comp?_ne_label {m : ℕ} {u v w : Vertex} {i j : Vertex} (h : i ≠ j)
    (α : CoordIdx m u i) (β : CoordIdx m v i) (β' : CoordIdx m v j) (γ : CoordIdx m w j) :
    (KUnit.mk j β' γ).comp? (KUnit.mk i α β) = none := by
  simp [KUnit.comp?, h]

lemma KUnit.comp?_assoc {m : ℕ} {u v w z : Vertex}
    (e₃ : KUnit m w z) (e₂ : KUnit m v w) (e₁ : KUnit m u v) :
    (e₃.comp? e₂).bind (fun e₃₂ ↦ e₃₂.comp? e₁) =
      (e₂.comp? e₁).bind (fun e₂₁ ↦ e₃.comp? e₂₁) := by
  rcases e₁ with ⟨i, α, β⟩
  rcases e₂ with ⟨j, β', γ⟩
  rcases e₃ with ⟨l, γ', δ⟩
  by_cases h12 : i = j
  · subst h12
    by_cases h23 : i = l
    · subst h23
      by_cases hb : β = β' <;> by_cases hc : γ = γ' <;> simp [KUnit.comp?, hb, hc]
    · by_cases hb : β = β' <;> simp [KUnit.comp?, h23, hb]
  · by_cases h23 : j = l
    · subst h23
      by_cases hc : γ = γ' <;> simp [KUnit.comp?, h12, hc]
    · simp [KUnit.comp?, h12, h23]

/-- A representation of the finite directed matrix-unit category `K` over a field `k`. -/
structure KRep (k : Type u) [Field k] (m : ℕ) where
  X : Vertex → Type u
  [addCommGroup : ∀ v, AddCommGroup (X v)]
  [module : ∀ v, Module k (X v)]
  map : ∀ {v w : Vertex}, level v < level w → KUnit m v w → (X v →ₗ[k] X w)
  map_comp : ∀ {u v w : Vertex} (huv : level u < level v) (hvw : level v < level w)
    (e₂ : KUnit m v w) (e₁ : KUnit m u v),
    (map hvw e₂).comp (map huv e₁) =
      match e₂.comp? e₁ with
      | some e => map (lt_trans huv hvw) e
      | none => 0

attribute [instance] KRep.addCommGroup KRep.module

namespace KRep

variable {k : Type u} [Field k] {m : ℕ} (R : KRep k m)

lemma map_comp_same {u v w : Vertex} (huv : level u < level v) (hvw : level v < level w)
    (i : Vertex) (α : CoordIdx m u i) (β : CoordIdx m v i) (γ : CoordIdx m w i) :
    (R.map hvw ⟨i, β, γ⟩).comp (R.map huv ⟨i, α, β⟩) = R.map (lt_trans huv hvw) ⟨i, α, γ⟩ := by
  rw [R.map_comp, KUnit.comp?_same]

lemma map_comp_ne_label {u v w : Vertex} (huv : level u < level v) (hvw : level v < level w)
    {i j : Vertex} (h : i ≠ j) (α : CoordIdx m u i) (β : CoordIdx m v i)
    (β' : CoordIdx m v j) (γ : CoordIdx m w j) :
    (R.map hvw ⟨j, β', γ⟩).comp (R.map huv ⟨i, α, β⟩) = 0 := by
  rw [R.map_comp, KUnit.comp?_ne_label h]

lemma map_comp_ne_coord {u v w : Vertex} (huv : level u < level v) (hvw : level v < level w)
    (i : Vertex) (α : CoordIdx m u i) {β β' : CoordIdx m v i} (h : β ≠ β')
    (γ : CoordIdx m w i) :
    (R.map hvw ⟨i, β', γ⟩).comp (R.map huv ⟨i, α, β⟩) = 0 := by
  rw [R.map_comp, KUnit.comp?_same_iff, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]

end KRep

/-- A morphism of `K`-representations. -/
@[ext]
structure KRepHom {k : Type u} [Field k] {m : ℕ} (R S : KRep k m) where
  toFun : ∀ v : Vertex, R.X v →ₗ[k] S.X v
  comm : ∀ {v w : Vertex} (hvw : level v < level w) (e : KUnit m v w),
    (toFun w).comp (R.map hvw e) = (S.map hvw e).comp (toFun v)

namespace KRepHom

variable {k : Type u} [Field k] {m : ℕ}

instance instAdd (R S : KRep k m) : Add (KRepHom R S) where
  add f g :=
    { toFun := fun v ↦ f.toFun v + g.toFun v
      comm := fun hvw e ↦ by
        rw [LinearMap.add_comp, LinearMap.comp_add, f.comm, g.comm] }

instance instZero (R S : KRep k m) : Zero (KRepHom R S) where
  zero :=
    { toFun := fun _ ↦ 0
      comm := fun _ _ ↦ by simp }

instance instNeg (R S : KRep k m) : Neg (KRepHom R S) where
  neg f :=
    { toFun := fun v ↦ -f.toFun v
      comm := fun hvw e ↦ by
        rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm] }

instance instSub (R S : KRep k m) : Sub (KRepHom R S) where
  sub f g :=
    { toFun := fun v ↦ f.toFun v - g.toFun v
      comm := fun hvw e ↦ by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, f.comm, g.comm] }

instance instSMul {R₀ : Type*} [Semiring R₀] [Module R₀ k] [IsScalarTower R₀ k k]
    (R S : KRep k m) : SMul R₀ (KRepHom R S) where
  smul c f :=
    { toFun := fun v ↦ (c • (1 : k)) • f.toFun v
      comm := fun hvw e ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm] }

instance instAddCommGroup (R S : KRep k m) : AddCommGroup (KRepHom R S) :=
  Function.Injective.addCommGroup KRepHom.toFun
    (fun _ _ h ↦ KRepHom.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by
      funext v
      show (n • (1 : k)) • f.toFun v = n • f.toFun v
      rw [smul_assoc, one_smul])
    (fun f z ↦ by
      funext v
      show (z • (1 : k)) • f.toFun v = z • f.toFun v
      rw [smul_assoc, one_smul])

instance instModule (R S : KRep k m) : Module k (KRepHom R S) :=
  Function.Injective.module k
    { toFun := KRepHom.toFun
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ KRepHom.ext h)
    (fun c f ↦ by
      funext v
      show (c • (1 : k)) • f.toFun v = c • f.toFun v
      rw [smul_eq_mul, mul_one])

end KRepHom

/-- An isomorphism of `K`-representations. -/
structure KRepIso {k : Type u} [Field k] {m : ℕ} (R S : KRep k m) where
  equiv : ∀ v : Vertex, R.X v ≃ₗ[k] S.X v
  comm : ∀ {v w : Vertex} (hvw : level v < level w) (e : KUnit m v w),
    (equiv w).toLinearMap.comp (R.map hvw e) = (S.map hvw e).comp (equiv v).toLinearMap

namespace KRepIso

variable {k : Type u} [Field k] {m : ℕ}

def symm {R S : KRep k m} (e : KRepIso R S) : KRepIso S R where
  equiv v := (e.equiv v).symm
  comm hvw u := by
    ext x
    apply (e.equiv _).injective
    have h := LinearMap.congr_fun (e.comm hvw u) ((e.equiv _).symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h ⊢
    exact h.symm

end KRepIso

/-- The vector space `V_v ⊗_S (⨁_i L_i)` at vertex `v` for a family of label spaces `L`. -/
abbrev MatrixSpace (m : ℕ) (L : Vertex → Type u) (v : Vertex) : Type u :=
  ∀ i : Vertex, CoordIdx m v i → L i

namespace MatrixSpace

variable {k : Type u} [Field k] {m : ℕ} {L : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

/-- Inclusion of a single coordinate `(i, α)` of `L i` into `MatrixSpace m L v`. -/
def single (v i : Vertex) (α : CoordIdx m v i) : L i →ₗ[k] MatrixSpace m L v where
  toFun a j β :=
    if h : i = j then
      if (h ▸ α) = β then h ▸ a else 0
    else 0
  map_add' a b := by
    funext j β
    by_cases h : i = j
    · subst h
      by_cases hα : α = β <;> simp [hα]
    · simp [h]
  map_smul' c a := by
    funext j β
    by_cases h : i = j
    · subst h
      by_cases hα : α = β <;> simp [hα]
    · simp [h]

@[simp]
lemma single_apply_same (v i : Vertex) (α : CoordIdx m v i) (a : L i) :
    single (k := k) v i α a i α = a := by
  simp [single]

lemma single_apply_eq_ite (v i : Vertex) (α β : CoordIdx m v i) (a : L i) :
    single (k := k) v i α a i β = if α = β then a else 0 := by
  simp [single]

lemma single_apply_ne_label (v : Vertex) {i j : Vertex} (h : i ≠ j)
    (α : CoordIdx m v i) (β : CoordIdx m v j) (a : L i) :
    single (k := k) v i α a j β = 0 := by
  simp [single, h]

/-- Decomposition of any element of `MatrixSpace m L v` into its single-coordinate components. -/
lemma sum_single (v : Vertex) (x : MatrixSpace m L v) :
    (∑ i : Vertex, ∑ α : CoordIdx m v i, single (k := k) v i α (x i α)) = x := by
  funext j β
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hα
      rw [single_apply_eq_ite, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hα)]
    · intro h; exact absurd (Finset.mem_univ β) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro α _
    exact single_apply_ne_label v hi α β _
  · intro h; exact absurd (Finset.mem_univ j) h

end MatrixSpace

/-- Actual matrix-unit linear map `MatrixSpace m L v →ₗ[k] MatrixSpace m L w` for `e : KUnit m v w`. -/
def matrixUnitMap {k : Type u} [Field k] {m : ℕ} {L : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    {v w : Vertex} (e : KUnit m v w) :
    MatrixSpace m L v →ₗ[k] MatrixSpace m L w where
  toFun x j γ :=
    if h : e.label = j then
      if (h ▸ e.dstCoord) = γ then
        h ▸ x e.label e.srcCoord
      else 0
    else 0
  map_add' x y := by
    funext j γ
    by_cases h : e.label = j
    · subst h
      by_cases hγ : e.dstCoord = γ <;> simp [hγ]
    · simp [h]
  map_smul' c x := by
    funext j γ
    by_cases h : e.label = j
    · subst h
      by_cases hγ : e.dstCoord = γ <;> simp [hγ]
    · simp [h]

lemma matrixUnitMap_single {k : Type u} [Field k] {m : ℕ} {L : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    {v w : Vertex} (e : KUnit m v w) (i : Vertex) (α : CoordIdx m v i) (a : L i) :
    matrixUnitMap (k := k) e (MatrixSpace.single (k := k) v i α a) =
      if h : i = e.label then
        if (h ▸ α) = e.srcCoord then
          MatrixSpace.single (k := k) w e.label e.dstCoord (h ▸ a)
        else 0
      else 0 := by
  rcases e with ⟨l, β, γ⟩
  funext j δ
  by_cases h1 : i = l
  · subst h1
    by_cases h2 : α = β
    · subst h2
      by_cases h3 : i = j
      · subst h3
        by_cases h4 : γ = δ <;> simp [matrixUnitMap, MatrixSpace.single, h4]
      · simp [matrixUnitMap, MatrixSpace.single, h3]
    · by_cases h3 : i = j
      · subst h3
        by_cases h4 : γ = δ <;> simp [matrixUnitMap, MatrixSpace.single, h2, h4]
      · simp [matrixUnitMap, MatrixSpace.single, h2, h3]
  · by_cases h3 : l = j
    · subst h3
      by_cases h4 : γ = δ <;> simp [matrixUnitMap, MatrixSpace.single, h1, h4]
    · simp [matrixUnitMap, MatrixSpace.single, h1, h3]

lemma matrixUnitMap_comp {k : Type u} [Field k] {m : ℕ} {L : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    {u v w : Vertex} (e₂ : KUnit m v w) (e₁ : KUnit m u v) :
    (matrixUnitMap (k := k) (L := L) e₂).comp (matrixUnitMap e₁) =
      match e₂.comp? e₁ with
      | some e => matrixUnitMap e
      | none => 0 := by
  rcases e₁ with ⟨i, α, β⟩
  rcases e₂ with ⟨j, β', γ⟩
  apply LinearMap.ext; intro x
  funext l δ
  by_cases h12 : i = j
  · subst h12
    by_cases hb : β = β'
    · subst hb
      by_cases hl : i = l
      · subst hl
        by_cases hd : γ = δ <;> simp [matrixUnitMap, KUnit.comp?, hd]
      · simp [matrixUnitMap, KUnit.comp?, hl]
    · by_cases hl : i = l
      · subst hl
        by_cases hd : γ = δ <;> simp [matrixUnitMap, KUnit.comp?, hb, hd]
      · simp [matrixUnitMap, KUnit.comp?, hb, hl]
  · by_cases hl : j = l
    · subst hl
      by_cases hd : γ = δ <;> simp [matrixUnitMap, KUnit.comp?, h12, hd]
    · simp [matrixUnitMap, KUnit.comp?, h12, hl]

/-- The matrix diagram `K`-representation `V ⊗_S (⨁_i L_i)` associated to arbitrary-dimensional
label spaces `L : Vertex → Type u`. -/
abbrev matrixDiag (k : Type u) [Field k] (m : ℕ) (L : Vertex → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)] : KRep k m where
  X := MatrixSpace m L
  map _ e := matrixUnitMap e
  map_comp _ _ e₂ e₁ := matrixUnitMap_comp e₂ e₁

/-- Action of `matrixDiag` on a family of `k`-linear maps between label spaces. -/
def matrixDiagMap {k : Type u} [Field k] {m : ℕ} {L L' : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]
    (f : ∀ i : Vertex, L i →ₗ[k] L' i) :
    KRepHom (matrixDiag k m L) (matrixDiag k m L') where
  toFun v :=
    { toFun := fun x i α ↦ f i (x i α)
      map_add' := fun x y ↦ by funext i α; exact (f i).map_add _ _
      map_smul' := fun c x ↦ by funext i α; exact (f i).map_smul _ _ }
  comm _ e := by
    rcases e with ⟨l, α, β⟩
    apply LinearMap.ext; intro x
    funext j γ
    change f j (matrixUnitMap (k := k) ⟨l, α, β⟩ x j γ) =
      matrixUnitMap (k := k) ⟨l, α, β⟩ (fun i α' ↦ f i (x i α')) j γ
    by_cases h : l = j
    · subst h
      by_cases hγ : β = γ <;> simp [matrixUnitMap, hγ]
    · simp [matrixUnitMap, h]

section Diagonal

variable {k : Type u} [Field k] {m : ℕ} {L L' : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]

/-- The diagonal blocks at the first vertex. -/
def matrixDiagPart (g : MatrixSpace m L .p →ₗ[k] MatrixSpace m L' .p) (i : Vertex) :
    L i →ₗ[k] L' i :=
  (LinearMap.proj (.common ())).comp
    ((LinearMap.proj i).comp (g.comp (MatrixSpace.single .p i (.common ()))))

/-- Action at one vertex is already determined by the arrows from `p` to `o`
and from `p` to this vertex. This also works on initial segments of the quiver. -/
theorem matrixDiagPart_apply (φ : ∀ v, MatrixSpace m L v →ₗ[k] MatrixSpace m L' v)
    (v : Vertex) (h : ∀ w, w = .o ∨ w = v → level .p < level w → ∀ e : KUnit m .p w,
      (φ w).comp (matrixUnitMap e) = (matrixUnitMap e).comp (φ .p)) :
    (matrixDiagMap (matrixDiagPart (φ .p))).toFun v = φ v := by
  have hp : (matrixDiagMap (matrixDiagPart (φ .p))).toFun .p = φ .p := by
    apply LinearMap.ext
    intro x
    funext i α
    rw [coordIdx_p_eq α]
    let e : KUnit m .p .o := ⟨i, .common (), .common ()⟩
    have he := h .o (.inl rfl) (by decide) e
    have hs : matrixUnitMap (k := k) e
        (MatrixSpace.single (k := k) .p i (.common ()) (x i (.common ()))) =
        matrixUnitMap (k := k) e x := by
      change _ = MatrixSpace.single (k := k) .o i (.common ()) (x i (.common ()))
      simp [e, matrixUnitMap_single]
    have heq := congrArg (φ .o) hs
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (φ .o), he] at heq
    simpa [e, matrixUnitMap, matrixDiagMap, matrixDiagPart] using
      congrFun (congrFun heq i) (.common ())
  by_cases hv : v = .p
  · subst v; exact hp
  apply LinearMap.ext
  intro x
  · rw [← MatrixSpace.sum_single (k := k) v x]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hpv := Vertex.level_p_lt_iff.mpr hv
    let e : KUnit m .p v := ⟨i, .common (), α⟩
    have he := h v (.inr rfl) hpv e
    let a := MatrixSpace.single (k := k) (m := m) .p i (.common ()) (x i α)
    have hs : matrixUnitMap (k := k) e a = MatrixSpace.single (k := k) v i α (x i α) := by
      simp [e, a, matrixUnitMap_single]
    rw [← hs, ← LinearMap.comp_apply, ← LinearMap.comp_apply (φ v), he,
      (matrixDiagMap (matrixDiagPart (φ .p))).comm hpv e]
    rw [hp]

end Diagonal

/-- **Full faithfulness of `matrixDiag`** on arbitrary-dimensional label spaces `L, L'`. -/
def matrixDiag_fullFaithful (k : Type u) [Field k] (m : ℕ)
    (L L' : Vertex → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)] :
    KRepHom (matrixDiag k m L) (matrixDiag k m L') ≃ₗ[k] (∀ i : Vertex, L i →ₗ[k] L' i) where
  toFun φ := matrixDiagPart (φ.toFun .p)
  map_add' _ _ := rfl
  map_smul' c φ := by
    funext i; ext a
    change (((c • (1 : k)) • φ.toFun .p)
      (MatrixSpace.single (k := k) .p i (.common ()) a)) i (.common ()) = _
    rw [smul_eq_mul, mul_one]; rfl
  invFun := matrixDiagMap
  left_inv φ := by
    apply KRepHom.ext
    funext v
    exact matrixDiagPart_apply φ.toFun v (fun _ _ hpw e ↦ φ.comm hpw e)
  right_inv f := by
    funext i
    ext a
    change f i (MatrixSpace.single (k := k) .p i (.common ()) a i (.common ())) = f i a
    simp

end GorensteinSymmetry.Part1
