module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import GorensteinSymmetry.Part1.LineOperators

/-! # Relation identities and their evaluation

The four families of Part 1 identities are expressed as formal combinations
of relation multiples. This module proves that arrow variations respect the
identities, establishes rewriting for words of cost at most twelve, and
eliminates the values on products of matrix units. -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! ## Section 1: Finiteness of paths, `RelExpr`, `evalPoly`, `evalAssign`, and `varToRelAssign` -/

section RelExprSection

/-- Every `CPath m u w` type is finite (since `CQuiver m` is finite and strictly directed). -/
lemma finite_cPath_aux (m : ℕ) :
    ∀ (n : ℕ) (u w : Vertex), (Vertex.idx w).val - (Vertex.idx u).val ≤ n → Finite (CPath m u w)
  | 0, u, w, hn => by
    by_cases h : u = w
    · subst h
      refine Finite.of_surjective (fun _ : Unit ↦ (CPath.nil : CPath m u u)) fun p ↦ ?_
      cases p with
      | nil => exact ⟨(), rfl⟩
      | cons α q =>
        exfalso
        exact lt_irrefl u (lt_of_le_of_lt q.src_le_tgt α.src_lt_tgt)
    · have : IsEmpty (CPath m u w) := ⟨fun p ↦ by
        have hle : (Vertex.idx u).val ≤ (Vertex.idx w).val := p.src_le_tgt
        have heq : (Vertex.idx u).val = (Vertex.idx w).val := by omega
        exact h (Vertex.idx.injective (Fin.ext heq))⟩
      infer_instance
  | n + 1, u, w, hn => by
    have : ∀ v : Vertex, Finite (PLift (v < w) × CArrow m v w × CPath m u v) := fun v ↦ by
      by_cases hlt : v < w
      · have hvn : (Vertex.idx v).val - (Vertex.idx u).val ≤ n := by
          have hvlt : (Vertex.idx v).val < (Vertex.idx w).val := hlt
          omega
        have : Finite (CPath m u v) := finite_cPath_aux m n u v hvn
        infer_instance
      · have : IsEmpty (PLift (v < w)) := ⟨fun h ↦ hlt h.down⟩
        infer_instance
    refine Finite.of_surjective
      (f := fun (s : PLift (u = w) ⊕ Σ v : Vertex, PLift (v < w) × CArrow m v w × CPath m u v) ↦
        match s with
        | Sum.inl ⟨huw⟩ => huw ▸ CPath.nil
        | Sum.inr ⟨_, _, α, p⟩ => CPath.cons α p) fun p ↦ ?_
    cases p with
    | nil => exact ⟨Sum.inl ⟨rfl⟩, rfl⟩
    | cons α q => exact ⟨Sum.inr ⟨_, ⟨α.src_lt_tgt⟩, α, q⟩, rfl⟩

noncomputable instance instFintypeCPath (m : ℕ) (u w : Vertex) : Fintype (CPath m u w) :=
  letI : Finite (CPath m u w) := finite_cPath_aux m 17 u w (by omega)
  Fintype.ofFinite _

/-- A single formal relation-multiple basis term `pL * r * pR` from `u` to `w`,
where `pR : u → r.src` acts on the right and `pL : r.tgt → w` acts on the left. -/
abbrev RelTerm (u w : Vertex) : Type :=
  Σ r : ARel, CPath m₀ r.tgt w × CPath m₀ u r.src

noncomputable instance instDecidableEqRelTerm (u w : Vertex) : DecidableEq (RelTerm u w) :=
  Classical.decEq _

noncomputable instance instFintypeRelTerm (u w : Vertex) : Fintype (RelTerm u w) := by
  classical
  infer_instance

/-- Formal `k`-linear combinations of relation multiples `∑ c • (pL * r * pR)` from `u` to `w`. -/
abbrev RelExpr (k : Type u) [Field k] (u w : Vertex) : Type u :=
  RelTerm u w →₀ k

namespace RelExpr

variable (k : Type u) [Field k]

/-- Single formal multiple `pL * r * pR` with coefficient `1`. -/
noncomputable def single {u w : Vertex} (r : ARel) (pL : CPath m₀ r.tgt w) (pR : CPath m₀ u r.src) :
    RelExpr k u w :=
  Finsupp.single ⟨r, pL, pR⟩ 1

/-- Evaluation of a formal relation expression in the free path algebra `PathPoly k m₀ u w`. -/
noncomputable def evalPoly {u w : Vertex} : RelExpr k u w →ₗ[k] PathPoly k m₀ u w where
  toFun E := E.sum fun t c ↦
    c • PathPoly.comp (PathPoly.ofPath t.2.1) (PathPoly.comp (aRelPoly k t.1) (PathPoly.ofPath t.2.2))
  map_add' E₁ E₂ := by
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])
  map_smul' a E := by
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ smul_assoc _ _ _

@[simp]
lemma evalPoly_single {u w : Vertex} (r : ARel) (pL : CPath m₀ r.tgt w) (pR : CPath m₀ u r.src) :
    evalPoly k (single k r pL pR) =
      PathPoly.comp (PathPoly.ofPath pL) (PathPoly.comp (aRelPoly k r) (PathPoly.ofPath pR)) := by
  simp [evalPoly, single]

/-- Evaluation of a formal relation expression on a raw assignment `Φ : ARelAssign k X Y`. -/
noncomputable def evalAssign {X Y : CRep k m₀} (Φ : ARelAssign k X Y) {u w : Vertex} :
    RelExpr k u w →ₗ[k] (X.X u →ₗ[k] Y.X w) where
  toFun E := E.sum fun t c ↦
    c • ((Y.evalPath t.2.1).comp ((Φ t.1).comp (X.evalPath t.2.2)))
  map_add' E₁ E₂ := by
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])
  map_smul' a E := by
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ smul_assoc _ _ _

@[simp]
lemma evalAssign_single {X Y : CRep k m₀} (Φ : ARelAssign k X Y) {u w : Vertex}
    (r : ARel) (pL : CPath m₀ r.tgt w) (pR : CPath m₀ u r.src) :
    evalAssign k Φ (single k r pL pR) =
      (Y.evalPath pL).comp ((Φ r).comp (X.evalPath pR)) := by
  simp [evalAssign, single]

lemma evalAssign_add_assign {X Y : CRep k m₀} (Φ₁ Φ₂ : ARelAssign k X Y) {u w : Vertex}
    (E : RelExpr k u w) :
    evalAssign k (Φ₁ + Φ₂) E = evalAssign k Φ₁ E + evalAssign k Φ₂ E := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]; abel
  | single t c =>
    rcases t with ⟨r, pL, pR⟩
    have hs : Finsupp.single (⟨r, pL, pR⟩ : RelTerm u w) c = c • single k r pL pR := by
      rw [single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, map_smul, evalAssign_single, evalAssign_single, evalAssign_single]
    simp only [Pi.add_apply, LinearMap.add_comp, LinearMap.comp_add, smul_add]

lemma evalAssign_smul_assign {X Y : CRep k m₀} (a : k) (Φ : ARelAssign k X Y) {u w : Vertex}
    (E : RelExpr k u w) :
    evalAssign k (a • Φ) E = a • evalAssign k Φ E := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, smul_add]
  | single t c =>
    rcases t with ⟨r, pL, pR⟩
    have hs : Finsupp.single (⟨r, pL, pR⟩ : RelTerm u w) c = c • single k r pL pR := by
      rw [single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, evalAssign_single, evalAssign_single]
    show c • ((Y.evalPath pL).comp (((a • Φ) r).comp (X.evalPath pR))) =
      a • c • ((Y.evalPath pL).comp ((Φ r).comp (X.evalPath pR)))
    rw [Pi.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul, smul_comm]

lemma evalAssign_neg_assign {X Y : CRep k m₀} (Φ : ARelAssign k X Y) {u w : Vertex}
    (E : RelExpr k u w) :
    evalAssign k (-Φ) E = -evalAssign k Φ E := by
  rw [← neg_one_smul k Φ, evalAssign_smul_assign, neg_one_smul]

lemma evalAssign_sub_assign {X Y : CRep k m₀} (Φ₁ Φ₂ : ARelAssign k X Y) {u w : Vertex}
    (E : RelExpr k u w) :
    evalAssign k (Φ₁ - Φ₂) E = evalAssign k Φ₁ E - evalAssign k Φ₂ E := by
  rw [sub_eq_add_neg, evalAssign_add_assign, evalAssign_neg_assign, ← sub_eq_add_neg]

end RelExpr

variable (k : Type u) [Field k]

/-- Product rule for `evalPathDeriv` on path composition. -/
lemma evalPathDeriv_comp (X Y : CRep k m₀) (ξ : CVariation k X Y)
    {u v w : Vertex} (q : CPath m₀ v w) (p : CPath m₀ u v) :
    evalPathDeriv k X Y ξ (q.comp p) =
      (Y.evalPath q).comp (evalPathDeriv k X Y ξ p) +
        (evalPathDeriv k X Y ξ q).comp (X.evalPath p) := by
  induction q with
  | nil => simp [CPath.nil_comp, CRep.evalPath, evalPathDeriv]
  | cons α q' ih =>
    simp only [CPath.comp, evalPathDeriv, CRep.evalPath, CRep.evalPath_comp, ih,
      LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
    abel

/-- Linearity of `evalPolyDeriv` in the polynomial argument. -/
lemma evalPolyDeriv_poly_zero (X Y : CRep k m₀) (ξ : CVariation k X Y) {u w : Vertex} :
    evalPolyDeriv k X Y ξ (0 : PathPoly k m₀ u w) = 0 := by
  simp [evalPolyDeriv]

lemma evalPolyDeriv_poly_ofPath (X Y : CRep k m₀) (ξ : CVariation k X Y) {u w : Vertex}
    (p : CPath m₀ u w) :
    evalPolyDeriv k X Y ξ (PathPoly.ofPath p) = evalPathDeriv k X Y ξ p := by
  simp [evalPolyDeriv, PathPoly.ofPath]

lemma evalPolyDeriv_poly_add (X Y : CRep k m₀) (ξ : CVariation k X Y) {u w : Vertex}
    (P Q : PathPoly k m₀ u w) :
    evalPolyDeriv k X Y ξ (P + Q) = evalPolyDeriv k X Y ξ P + evalPolyDeriv k X Y ξ Q := by
  unfold evalPolyDeriv
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])

lemma evalPolyDeriv_poly_smul (X Y : CRep k m₀) (ξ : CVariation k X Y) {u w : Vertex}
    (c : k) (P : PathPoly k m₀ u w) :
    evalPolyDeriv k X Y ξ (c • P) = c • evalPolyDeriv k X Y ξ P := by
  unfold evalPolyDeriv
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ smul_assoc _ _ _

lemma evalPolyDeriv_poly_sub (X Y : CRep k m₀) (ξ : CVariation k X Y) {u w : Vertex}
    (P Q : PathPoly k m₀ u w) :
    evalPolyDeriv k X Y ξ (P - Q) = evalPolyDeriv k X Y ξ P - evalPolyDeriv k X Y ξ Q := by
  rw [sub_eq_add_neg, evalPolyDeriv_poly_add, ← neg_one_smul k Q, evalPolyDeriv_poly_smul,
    neg_one_smul, ← sub_eq_add_neg]

lemma evalPolyDeriv_poly_sum {ι : Type*} (s : Finset ι) (X Y : CRep k m₀) (ξ : CVariation k X Y)
    {u w : Vertex} (f : ι → PathPoly k m₀ u w) :
    evalPolyDeriv k X Y ξ (∑ i ∈ s, f i) = ∑ i ∈ s, evalPolyDeriv k X Y ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPolyDeriv_poly_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, evalPolyDeriv_poly_add, ih, Finset.sum_insert ha]

/-- Product rule for `evalPolyDeriv` on polynomial composition. -/
lemma evalPolyDeriv_poly_comp (X Y : CRep k m₀) (ξ : CVariation k X Y)
    {u v w : Vertex} (Q : PathPoly k m₀ v w) (P : PathPoly k m₀ u v) :
    evalPolyDeriv k X Y ξ (PathPoly.comp Q P) =
      (Y.evalPoly Q).comp (evalPolyDeriv k X Y ξ P) +
        (evalPolyDeriv k X Y ξ Q).comp (X.evalPoly P) := by
  induction Q using Finsupp.induction_linear with
  | zero => simp [evalPolyDeriv_poly_zero]
  | add q₁ q₂ h₁ h₂ =>
    rw [PathPoly.add_comp, evalPolyDeriv_poly_add, h₁, h₂, CRep.evalPoly_add,
      evalPolyDeriv_poly_add, LinearMap.add_comp, LinearMap.add_comp]
    abel
  | single q c₂ =>
    induction P using Finsupp.induction_linear with
    | zero => simp [evalPolyDeriv_poly_zero]
    | add p₁ p₂ h₁ h₂ =>
      rw [PathPoly.comp_add, evalPolyDeriv_poly_add, h₁, h₂, CRep.evalPoly_add,
        evalPolyDeriv_poly_add, LinearMap.comp_add, LinearMap.comp_add]
      abel
    | single p c₁ =>
      rw [PathPoly.comp_single]
      have h1 : Finsupp.single (q.comp p) (c₂ * c₁) = (c₂ * c₁) • PathPoly.ofPath (q.comp p) := by
        simp [PathPoly.ofPath, Finsupp.smul_single]
      have h2 : Finsupp.single q c₂ = c₂ • PathPoly.ofPath q := by
        simp [PathPoly.ofPath, Finsupp.smul_single]
      have h3 : Finsupp.single p c₁ = c₁ • PathPoly.ofPath p := by
        simp [PathPoly.ofPath, Finsupp.smul_single]
      rw [h1, h2, h3, evalPolyDeriv_poly_smul, evalPolyDeriv_poly_ofPath,
        CRep.evalPoly_smul, CRep.evalPoly_ofPath, evalPolyDeriv_poly_smul,
        evalPolyDeriv_poly_ofPath, CRep.evalPoly_smul, CRep.evalPoly_ofPath,
        evalPolyDeriv_poly_smul, evalPolyDeriv_poly_ofPath, evalPathDeriv_comp]
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_add, smul_smul, mul_comm]

/-- Relation assignment induced by an arrow variation `η` via the product rule on `aRelPoly`. -/
noncomputable def varToRelAssign {X Y : CRep k m₀} (η : CVariation k X Y) : ARelAssign k X Y :=
  fun r ↦ evalPolyDeriv k X Y η (aRelPoly k r)

lemma varToRelAssign_add {X Y : CRep k m₀} (η₁ η₂ : CVariation k X Y) :
    varToRelAssign k (η₁ + η₂) = varToRelAssign k η₁ + varToRelAssign k η₂ := by
  funext r; exact evalPolyDeriv_add k X Y η₁ η₂ (aRelPoly k r)

lemma varToRelAssign_zero {X Y : CRep k m₀} :
    varToRelAssign k (0 : CVariation k X Y) = 0 := by
  funext r; exact evalPolyDeriv_zero k X Y (aRelPoly k r)

lemma ARep.evalPoly_aRelPoly (X : ARep k) (r : ARel) :
    X.toCRep.evalPoly (aRelPoly k r) = 0 := by
  cases r with
  | inl sr => exact X.struct_rel sr
  | inr tr => exact X.test_rel tr

/-- At `A`-representations `X, Y`, evaluating `E : RelExpr k u w` on `varToRelAssign k η`
equals `evalPolyDeriv k X.toCRep Y.toCRep η (RelExpr.evalPoly k E)`. -/
theorem evalAssign_varToRelAssign {X Y : ARep k} (η : CVariation k X.toCRep Y.toCRep)
    {u w : Vertex} (E : RelExpr k u w) :
    RelExpr.evalAssign k (varToRelAssign k η) E =
      evalPolyDeriv k X.toCRep Y.toCRep η (RelExpr.evalPoly k E) := by
  induction E using Finsupp.induction_linear with
  | zero => simp [evalPolyDeriv_poly_zero]
  | add f g hf hg =>
    rw [map_add, map_add, evalPolyDeriv_poly_add, hf, hg]
  | single t c =>
    rcases t with ⟨r, pL, pR⟩
    have hs : Finsupp.single (⟨r, pL, pR⟩ : RelTerm u w) c = c • RelExpr.single k r pL pR := by
      simp [RelExpr.single, Finsupp.smul_single]
    rw [hs, map_smul, map_smul, evalPolyDeriv_poly_smul, RelExpr.evalAssign_single,
      RelExpr.evalPoly_single]
    congr 1
    rw [evalPolyDeriv_poly_comp, evalPolyDeriv_poly_comp, CRep.evalPoly_ofPath,
      CRep.evalPoly_ofPath, CRep.evalPoly_comp, X.evalPoly_aRelPoly k r, Y.evalPoly_aRelPoly k r]
    simp [varToRelAssign]

/-- Every arrow variation respects every formal identity at `A`-representations. -/
theorem varToRelAssign_respects_identity {X Y : ARep k} (η : CVariation k X.toCRep Y.toCRep)
    {u w : Vertex} (E : RelExpr k u w) (hE : RelExpr.evalPoly k E = 0) :
    RelExpr.evalAssign k (varToRelAssign k η) E = 0 := by
  rw [evalAssign_varToRelAssign, hE, evalPolyDeriv_poly_zero]

end RelExprSection

/-! ## Section 2: The finite generating identity list (`Part1IdentityIdx`) -/

section IdentityList

variable (k : Type u) [Field k]

/-- Whether an `ARel` is a line relation (`shortLine`, `longLineStruct`, or `longLineTest`). -/
def isLineRel : ARel → Bool
  | Sum.inl (.shortLine _ _) => true
  | Sum.inl (.longLineStruct _ _) => true
  | Sum.inr (.longLineTest _ _) => true
  | _ => false

/-- Line-internal formal relation terms between line vertices `a` and `b`. -/
abbrev LineRelTerm (a b : Fin 13) : Type :=
  { t : RelTerm (.line a) (.line b) // isLineRel t.1 = true }

noncomputable instance instDecidableEqLineRelTerm (a b : Fin 13) :
    DecidableEq (LineRelTerm a b) := Classical.decEq _

noncomputable instance instFintypeLineRelTerm (a b : Fin 13) :
    Fintype (LineRelTerm a b) := by
  classical
  infer_instance

/-- Space of formal linear combinations of line-internal relation multiples on `line a → line b`. -/
abbrev LineRelExpr (a b : Fin 13) : Type u :=
  LineRelTerm a b →₀ k

/-- Linear inclusion `LineRelExpr k a b →ₗ[k] RelExpr k (.line a) (.line b)`. -/
noncomputable def lineRelExprIncl (a b : Fin 13) :
    LineRelExpr k a b →ₗ[k] RelExpr k (.line a) (.line b) :=
  Finsupp.lmapDomain k k Subtype.val

/-- Path-polynomial evaluation restricted to `LineRelExpr k a b`. -/
noncomputable def lineEvalPoly (a b : Fin 13) :
    LineRelExpr k a b →ₗ[k] PathPoly k m₀ (.line a) (.line b) :=
  (RelExpr.evalPoly k).comp (lineRelExprIncl k a b)

/-- Submodule of all internal line identities on `line a → line b`. -/
noncomputable def lineIdentitySubmodule (a b : Fin 13) :
    Submodule k (LineRelExpr k a b) :=
  LinearMap.ker (lineEvalPoly k a b)

noncomputable instance instFiniteDimensionalLineRelExpr (a b : Fin 13) :
    FiniteDimensional k (LineRelExpr k a b) :=
  Module.Finite.equiv (Finsupp.linearEquivFunOnFinite k k (LineRelTerm a b)).symm

noncomputable instance instFiniteDimensionalLineIdentity (a b : Fin 13) :
    FiniteDimensional k (lineIdentitySubmodule k a b) :=
  Submodule.finiteDimensional_of_le (le_top : lineIdentitySubmodule k a b ≤ ⊤)

/-- Finite `k`-basis of `lineIdentitySubmodule k a b`. -/
noncomputable def lineIdentityBasis (a b : Fin 13) :
    Module.Basis (Fin (Module.finrank k (lineIdentitySubmodule k a b))) k
      (lineIdentitySubmodule k a b) :=
  letI : Module.Free k ↥(lineIdentitySubmodule k a b) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace k ↥(lineIdentitySubmodule k a b))
  Module.finBasis k (lineIdentitySubmodule k a b)

/-- Cast the target vertex of a path along an equality `v₁ = v₂`. -/
def CPath.castTgt {m : ℕ} {u v₁ v₂ : Vertex} (hv : v₁ = v₂) (p : CPath m u v₁) : CPath m u v₂ :=
  hv ▸ p

/-- Split a `wordPath` on `J : StepInterval` after its first step (`step J.start (w 0)`). -/
noncomputable def wordPathTail (J : StepInterval) (w : Fin J.len → Tag m₀) :
    CPath m₀ (.line J.start.succ) J.tgt :=
  CPath.castTgt
    (congrArg Vertex.line (Fin.ext (by
      show J.start.val + 1 + (J.len - 1) = J.start.val + J.len
      have := J.hpos; omega)))
    (StepInterval.wordPathAux (J.start.val + 1) (J.len - 1)
      (by have := J.hpos; have := J.hbound; omega)
      (fun i ↦ w ⟨i.val + 1, by have := i.isLt; have := J.hpos; omega⟩))

lemma wordPath_eq_tail_comp_first (J : StepInterval) (w : Fin J.len → Tag m₀) :
    J.wordPath w =
      (wordPathTail J w).comp (.single (.step J.start (w ⟨0, J.hpos⟩) rfl rfl)) := by
  have haux : ∀ (s len : ℕ) (hpos : 0 < len) (hb : s + len ≤ 12) (w : Fin len → Tag m₀),
      StepInterval.wordPathAux s len hb w =
        (CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + 1 + (len - 1) = s + len by omega)))
          (StepInterval.wordPathAux (s + 1) (len - 1) (by omega)
            (fun i ↦ w ⟨i.val + 1, by have := i.isLt; omega⟩))).comp
          (.single (.step ⟨s, by omega⟩ (w ⟨0, hpos⟩) rfl rfl)) := by
    intro s len hpos
    induction len with
    | zero => omega
    | succ len' ih =>
      intro hb w
      cases len' with
      | zero =>
        simp [StepInterval.wordPathAux, CPath.castTgt, CPath.single]
      | succ len'' =>
        conv_lhs => rw [StepInterval.wordPathAux]
        rw [ih (by omega) (by omega)]
        dsimp only [Nat.add_sub_cancel]
        have hstep_eq :
            CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + 1 + (len'' + 1) = s + (len'' + 1 + 1) by omega)))
              (StepInterval.wordPathAux (s + 1) (len'' + 1) (by omega)
                (fun i ↦ w ⟨i.val + 1, by have := i.isLt; omega⟩)) =
            CPath.cons (.step ⟨s + (len'' + 1), by omega⟩ (w ⟨len'' + 1, by omega⟩) rfl rfl)
              (CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + 1 + len'' = s + (len'' + 1) by omega)))
                (StepInterval.wordPathAux (s + 1) len'' (by omega)
                  (fun i ↦ w ⟨i.val + 1, by have := i.isLt; omega⟩))) := by
          have hgen : ∀ (n₁ n₂ : ℕ) (h1 : n₁ = n₂) (ha1 : n₁ < 12) (ha2 : n₂ < 12)
              (p : CPath m₀ (.line ⟨s + 1, by omega⟩) (.line ⟨n₁, by omega⟩)) (y : Tag m₀),
              CPath.castTgt (congrArg Vertex.line (Fin.ext (show n₁ + 1 = n₂ + 1 by omega)))
                (CPath.cons (.step ⟨n₁, ha1⟩ y rfl rfl) p) =
              CPath.cons (.step ⟨n₂, ha2⟩ y rfl rfl)
                (CPath.castTgt (congrArg Vertex.line (Fin.ext h1)) p) := by
            rintro n₁ _ rfl ha1 _ p y; rfl
          exact hgen (s + 1 + len'') (s + (len'' + 1)) (by omega) (by omega) (by omega) _ (w ⟨len'' + 1, by omega⟩)
        change CPath.cons (.step ⟨s + (len'' + 1), by omega⟩ (w ⟨len'' + 1, by omega⟩) rfl rfl)
            ((CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + 1 + len'' = s + (len'' + 1) by omega)))
              (StepInterval.wordPathAux (s + 1) len'' (by omega)
                (fun i ↦ w ⟨i.val + 1, by have := i.isLt; omega⟩))).comp
              (.single (.step ⟨s, by omega⟩ (w ⟨0, hpos⟩) rfl rfl))) =
          (CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + 1 + (len'' + 1) = s + (len'' + 1 + 1) by omega)))
            (StepInterval.wordPathAux (s + 1) (len'' + 1) (by omega)
              (fun i ↦ w ⟨i.val + 1, by have := i.isLt; omega⟩))).comp
            (.single (.step ⟨s, by omega⟩ (w ⟨0, hpos⟩) rfl rfl))
        rw [hstep_eq, CPath.comp]
  exact haux J.start.val J.len J.hpos J.hbound w

/-- Prefix of `J.wordPath w` before its last step. -/
noncomputable def wordPathInit (J : StepInterval) (w : Fin J.len → Tag m₀) :
    CPath m₀ J.src (.line ⟨J.start.val + J.len - 1, by have := J.hpos; have := J.hbound; omega⟩) :=
  CPath.castTgt
    (congrArg Vertex.line (Fin.ext (by
      show J.start.val + (J.len - 1) = J.start.val + J.len - 1
      have := J.hpos; omega)))
    (StepInterval.wordPathAux J.start.val (J.len - 1) (by have := J.hpos; have := J.hbound; omega)
      (fun i ↦ w ⟨i.val, by have := i.isLt; omega⟩))

lemma wordPath_eq_last_comp_init (J : StepInterval) (w : Fin J.len → Tag m₀) :
    J.wordPath w =
      (CPath.single (.step ⟨J.start.val + J.len - 1, by have := J.hpos; have := J.hbound; omega⟩
        (w ⟨J.len - 1, by have := J.hpos; omega⟩) rfl
        (congrArg Vertex.line (Fin.ext (by
          show J.start.val + J.len = J.start.val + J.len - 1 + 1
          have := J.hpos; omega))))).comp (wordPathInit J w) := by
  rcases J with ⟨st, len, hpos, hb⟩
  cases len with
  | zero => omega
  | succ len' =>
    have hlt1 : st.val + len' < 12 := by omega
    have hlt2 : st.val + (len' + 1) - 1 < 12 := by omega
    have hlt3 : st.val + (len' + 1) < 13 := by omega
    dsimp only [StepInterval.wordPath, StepInterval.wordPathAux, wordPathInit, CPath.single,
      CPath.comp, StepInterval.src, StepInterval.tgt]
    have hgen : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (ha1 : n₁ < 12) (ha2 : n₂ < 12) (y : Tag m₀)
        (p : CPath m₀ (.line st.castSucc) (.line ⟨n₁, by omega⟩))
        (ht : Vertex.line ⟨st.val + (len' + 1), hlt3⟩ = Vertex.line ⟨n₂ + 1, by omega⟩)
        (ht' : Vertex.line ⟨st.val + (len' + 1), hlt3⟩ = Vertex.line ⟨n₁ + 1, by omega⟩),
        CPath.cons (.step ⟨n₁, ha1⟩ y rfl ht') p =
          CPath.cons (.step ⟨n₂, ha2⟩ y rfl ht) (CPath.castTgt (congrArg Vertex.line (Fin.ext h)) p) := by
      rintro n₁ _ rfl ha1 _ y p ht ht'; rfl
    exact hgen (st.val + len') (st.val + (len' + 1) - 1) (by omega) hlt1 hlt2
      (w ⟨len', Nat.lt_succ_self len'⟩)
      (StepInterval.wordPathAux st.val len' (by omega) (fun i ↦ w i.castSucc))
      (congrArg Vertex.line (Fin.ext (show st.val + (len' + 1) = st.val + (len' + 1) - 1 + 1 by omega)))
      rfl

/-- Index type for all line relations (`shortLine`, `longLineStruct`, `longLineTest`). -/
inductive LineRelIdx : Type
  | short (I : ShortInterval) (s : ShortLawSlot b₀ m₀)
  | longStruct (I : LongInterval) (s : LongStructSlot b₀ m₀)
  | longTest (I : LongInterval) (s : LongTestSlot b₀ m₀)

namespace LineRelIdx

@[reducible] def interval : LineRelIdx → StepInterval
  | .short I _ => I.1
  | .longStruct I _ => I.1
  | .longTest I _ => I.1

@[reducible] def toARel : LineRelIdx → ARel
  | .short I s => Sum.inl (.shortLine I s)
  | .longStruct I s => Sum.inl (.longLineStruct I s)
  | .longTest I s => Sum.inr (.longLineTest I s)

noncomputable def wordLaw : (r : LineRelIdx) → WordLaw r.interval.len m₀
  | .short I s => I.2.symm ▸ shortLawWord s
  | .longStruct I s => I.2.symm ▸ longStructLawWord s
  | .longTest I s => I.2.symm ▸ longTestLawWord s

lemma toARel_src (r : LineRelIdx) : r.toARel.src = r.interval.src := by
  cases r <;> rfl

lemma toARel_tgt (r : LineRelIdx) : r.toARel.tgt = r.interval.tgt := by
  cases r <;> rfl

lemma aRelPoly_toARel (r : LineRelIdx) :
    aRelPoly k r.toARel =
      r.toARel_src.symm ▸ r.toARel_tgt.symm ▸ evalWordLawPoly k r.interval r.wordLaw := by
  cases r <;> rfl

def equivSum :
    LineRelIdx ≃
      (ShortInterval × ShortLawSlot b₀ m₀) ⊕
      ((LongInterval × LongStructSlot b₀ m₀) ⊕ (LongInterval × LongTestSlot b₀ m₀)) where
  toFun
    | .short I s => Sum.inl (I, s)
    | .longStruct I s => Sum.inr (Sum.inl (I, s))
    | .longTest I s => Sum.inr (Sum.inr (I, s))
  invFun
    | Sum.inl (I, s) => .short I s
    | Sum.inr (Sum.inl (I, s)) => .longStruct I s
    | Sum.inr (Sum.inr (I, s)) => .longTest I s
  left_inv
    | .short _ _ => rfl | .longStruct _ _ => rfl | .longTest _ _ => rfl
  right_inv
    | Sum.inl (_, _) => rfl | Sum.inr (Sum.inl (_, _)) => rfl | Sum.inr (Sum.inr (_, _)) => rfl

noncomputable instance : Fintype LineRelIdx := by
  classical
  exact Fintype.ofEquiv _ equivSum.symm

end LineRelIdx

/-- Finite index type `Part1IdentityIdx k` for the generating list of the 4 groups of identities. -/
inductive Part1IdentityIdx : Type
  -- Group 1a: associativity on composable triples in K
  | kAssoc (u v w z : Vertex) (huv : level u < level v) (hvw : level v < level w)
      (hwz : level w < level z) (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
  -- Group 1b: finite basis of all internal line dependencies on line a → line b
  | lineInternal (a b : Fin 13) (i : Fin (Module.finrank k (lineIdentitySubmodule k a b)))
  -- Group 2a: incoming extra step relation precomposed with p → o unit
  | inExtraPrecomp (a : Fin 12) (e : KUnit m₀ .p .o) (y : Tag m₀)
  -- Group 2b: incoming constant-action relation from o precomposed with p → o unit
  | inConstPrecomp (a : Fin 12) (i : Vertex) (α : CoordIdx 1 .o i) (h : HIdx m₀)
      (κ : { y : Tag m₀ // isConstTag y = true }) (e : KUnit m₀ .p .o)
  -- Group 2c: outgoing extra step relation to q postcomposed with q → t unit
  | outExtraPostcomp (a : Fin 12) (e : KUnit m₀ .q .t) (y : Tag m₀)
  -- Group 3a: overlap b_a y_a (a-1)°
  | extraInOutOverlap (a : Fin 12) (v : InOutsideVertex) (w : OutOutsideVertex) (y : Tag m₀)
  -- Group 3b: overlap b_a κ_a A_{a-1, h}
  | constExtraOutOverlap (a : Fin 12) (base : InFamBase) (h : HIdx m₀)
      (w : OutOutsideVertex) (κ : { y : Tag m₀ // isConstTag y = true })
  -- Group 4a: line relation on incoming extra column
  | lineOnExtraIn (r : LineRelIdx) (v : InOutsideVertex)
  -- Group 4b: outgoing extra row on line relation
  | lineOnExtraOut (r : LineRelIdx) (w : OutOutsideVertex)
  -- Group 4c: short constant law on incoming common column
  | shortConstOnInCommon (I : ShortInterval)
      (s : { s : ShortLawSlot b₀ m₀ // isShortConstLaw s = true })
      (base : InFamBase) (h : HIdx m₀)

/-- Equivalence witnessing `Fintype (Part1IdentityIdx k)`. -/
def Part1IdentityIdx.equivSum :
    Part1IdentityIdx k ≃
      (((Σ (u v w z : Vertex) (_ : PLift (level u < level v)) (_ : PLift (level v < level w))
          (_ : PLift (level w < level z)), KUnit m₀ w z × KUnit m₀ v w × KUnit m₀ u v) ⊕
        (Σ (a b : Fin 13), Fin (Module.finrank k (lineIdentitySubmodule k a b)))) ⊕
       (((Fin 12 × KUnit m₀ .p .o × Tag m₀) ⊕
         (Fin 12 × (Σ (i : Vertex), CoordIdx 1 .o i × HIdx m₀ ×
            { y : Tag m₀ // isConstTag y = true } × KUnit m₀ .p .o))) ⊕
        (Fin 12 × KUnit m₀ .q .t × Tag m₀))) ⊕
      (((Fin 12 × InOutsideVertex × OutOutsideVertex × Tag m₀) ⊕
        (Fin 12 × InFamBase × HIdx m₀ × OutOutsideVertex × { y : Tag m₀ // isConstTag y = true })) ⊕
       (((LineRelIdx × InOutsideVertex) ⊕ (LineRelIdx × OutOutsideVertex)) ⊕
        (ShortInterval × { s : ShortLawSlot b₀ m₀ // isShortConstLaw s = true } ×
          InFamBase × HIdx m₀))) where
  toFun
    | .kAssoc u v w z huv hvw hwz e₃ e₂ e₁ =>
        Sum.inl (Sum.inl (Sum.inl ⟨u, v, w, z, ⟨huv⟩, ⟨hvw⟩, ⟨hwz⟩, e₃, e₂, e₁⟩))
    | .lineInternal a b i => Sum.inl (Sum.inl (Sum.inr ⟨a, b, i⟩))
    | .inExtraPrecomp a e y => Sum.inl (Sum.inr (Sum.inl (Sum.inl (a, e, y))))
    | .inConstPrecomp a i α h κ e => Sum.inl (Sum.inr (Sum.inl (Sum.inr (a, ⟨i, α, h, κ, e⟩))))
    | .outExtraPostcomp a e y => Sum.inl (Sum.inr (Sum.inr (a, e, y)))
    | .extraInOutOverlap a v w y => Sum.inr (Sum.inl (Sum.inl (a, v, w, y)))
    | .constExtraOutOverlap a base h w κ => Sum.inr (Sum.inl (Sum.inr (a, base, h, w, κ)))
    | .lineOnExtraIn r v => Sum.inr (Sum.inr (Sum.inl (Sum.inl (r, v))))
    | .lineOnExtraOut r w => Sum.inr (Sum.inr (Sum.inl (Sum.inr (r, w))))
    | .shortConstOnInCommon I s base h => Sum.inr (Sum.inr (Sum.inr (I, s, base, h)))
  invFun
    | Sum.inl (Sum.inl (Sum.inl ⟨u, v, w, z, ⟨huv⟩, ⟨hvw⟩, ⟨hwz⟩, e₃, e₂, e₁⟩)) =>
        .kAssoc u v w z huv hvw hwz e₃ e₂ e₁
    | Sum.inl (Sum.inl (Sum.inr ⟨a, b, i⟩)) => .lineInternal a b i
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (a, e, y)))) => .inExtraPrecomp a e y
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (a, ⟨i, α, h, κ, e⟩)))) => .inConstPrecomp a i α h κ e
    | Sum.inl (Sum.inr (Sum.inr (a, e, y))) => .outExtraPostcomp a e y
    | Sum.inr (Sum.inl (Sum.inl (a, v, w, y))) => .extraInOutOverlap a v w y
    | Sum.inr (Sum.inl (Sum.inr (a, base, h, w, κ))) => .constExtraOutOverlap a base h w κ
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (r, v)))) => .lineOnExtraIn r v
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (r, w)))) => .lineOnExtraOut r w
    | Sum.inr (Sum.inr (Sum.inr (I, s, base, h))) => .shortConstOnInCommon I s base h
  left_inv
    | .kAssoc _ _ _ _ _ _ _ _ _ _ => rfl
    | .lineInternal _ _ _ => rfl
    | .inExtraPrecomp _ _ _ => rfl
    | .inConstPrecomp _ _ _ _ _ _ => rfl
    | .outExtraPostcomp _ _ _ => rfl
    | .extraInOutOverlap _ _ _ _ => rfl
    | .constExtraOutOverlap _ _ _ _ _ => rfl
    | .lineOnExtraIn _ _ => rfl
    | .lineOnExtraOut _ _ => rfl
    | .shortConstOnInCommon _ _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl (Sum.inl ⟨_, _, _, _, ⟨_⟩, ⟨_⟩, ⟨_⟩, _, _, _⟩)) => rfl
    | Sum.inl (Sum.inl (Sum.inr ⟨_, _, _⟩)) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (_, _, _)))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (_, ⟨_, _, _, _, _⟩)))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (_, _, _))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (_, _, _, _))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (_, _, _, _, _))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (_, _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (_, _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (_, _, _, _))) => rfl

noncomputable instance instFintypePart1IdentityIdx : Fintype (Part1IdentityIdx k) := by
  classical
  haveI : Fintype (Σ (u v w z : Vertex) (_ : PLift (level u < level v)) (_ : PLift (level v < level w))
      (_ : PLift (level w < level z)), KUnit m₀ w z × KUnit m₀ v w × KUnit m₀ u v) := inferInstance
  haveI : Fintype (Σ (a b : Fin 13), Fin (Module.finrank k (lineIdentitySubmodule k a b))) := inferInstance
  haveI : Fintype (Fin 12 × KUnit m₀ .p .o × Tag m₀) := inferInstance
  haveI : Fintype (Fin 12 × (Σ (i : Vertex), CoordIdx 1 .o i × HIdx m₀ ×
      { y : Tag m₀ // isConstTag y = true } × KUnit m₀ .p .o)) := inferInstance
  haveI : Fintype (Fin 12 × KUnit m₀ .q .t × Tag m₀) := inferInstance
  haveI : Fintype (Fin 12 × InOutsideVertex × OutOutsideVertex × Tag m₀) := inferInstance
  haveI : Fintype (Fin 12 × InFamBase × HIdx m₀ × OutOutsideVertex × { y : Tag m₀ // isConstTag y = true }) := inferInstance
  haveI : Fintype (LineRelIdx × InOutsideVertex) := inferInstance
  haveI : Fintype (LineRelIdx × OutOutsideVertex) := inferInstance
  haveI : Fintype (ShortInterval × { s : ShortLawSlot b₀ m₀ // isShortConstLaw s = true } ×
      InFamBase × HIdx m₀) := inferInstance
  exact Fintype.ofEquiv _ (Part1IdentityIdx.equivSum k).symm

/-- Cleaner characterization of `extraIn_o.comp? e`. -/
lemma extraIn_o_comp?_iff (a : Fin 13) (e : KUnit m₀ .p .o) :
    ((ScalarArrowIdx.extraIn ⟨.o, Or.inr rfl⟩ a).toKUnit m₀).comp? e =
      if e = (KUnit.mk (.line a) (.common ()) (.common ()) : KUnit m₀ .p .o) then
        some ((ScalarArrowIdx.extraIn ⟨.p, Or.inl rfl⟩ a).toKUnit m₀)
      else none := by
  rcases e with ⟨i, α, β⟩
  have hα : α = .common () := coordIdx_p_eq α
  subst hα
  by_cases hi : i = .line a
  · subst hi
    cases β with
    | common u0 =>
      cases u0
      simp only [KUnit.comp?, ScalarArrowIdx.toKUnit, ↓reduceDIte, ↓reduceIte]
      rfl
    | extra h1 _ => cases h1
  · simp [KUnit.comp?, ScalarArrowIdx.toKUnit, hi]

/-- Characterization of `e.comp? extraOut_q` for `e : KUnit m₀ .q .t`. -/
lemma extraOut_q_comp?_iff (a : Fin 13) (e : KUnit m₀ .q .t) :
    e.comp? ((ScalarArrowIdx.extraOut a ⟨.q, Or.inl rfl⟩).toKUnit m₀) =
      if e = (KUnit.mk (.line a) (.common ()) (.common ()) : KUnit m₀ .q .t) then
        some ((ScalarArrowIdx.extraOut a ⟨.t, Or.inr rfl⟩).toKUnit m₀)
      else none := by
  rcases e with ⟨i, α, β⟩
  by_cases hi : Vertex.line a = i
  · subst hi
    cases α with
    | common u0 =>
      cases u0
      cases β with
      | common u1 =>
        cases u1
        simp only [KUnit.comp?, ScalarArrowIdx.toKUnit, ↓reduceDIte, ↓reduceIte]
        rfl
      | extra h1 _ => cases h1
    | extra h1 _ => cases h1
  · simp [KUnit.comp?, ScalarArrowIdx.toKUnit, hi, Ne.symm hi]

/-- Characterization of `inFam_o.comp? e` for `e : KUnit m₀ .p .o`. -/
lemma inFam_o_comp?_iff (i : Vertex) (α : CoordIdx 1 .o i) (a : Fin 13) (h : HIdx m₀)
    (e : KUnit m₀ .p .o) :
    (InFamIdx.toKUnit m₀ ⟨⟨⟨.o, Or.inr rfl⟩, i, α⟩, a⟩ h).comp? e =
      if e = (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o) then
        some (InFamIdx.toKUnit m₀ ⟨⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩, a⟩ h)
      else none := by
  rcases e with ⟨j, γ, β⟩
  have hγ : γ = .common () := coordIdx_p_eq γ
  subst hγ
  by_cases hij : j = i
  · subst hij
    by_cases hβ : β = outsideCoordEquiv m₀ rfl j α
    · subst hβ
      simp only [KUnit.comp?, InFamIdx.toKUnit, ↓reduceDIte, ↓reduceIte]
      rfl
    · simp [KUnit.comp?, InFamIdx.toKUnit, hβ]
  · simp [KUnit.comp?, InFamIdx.toKUnit, hij]

/-- Helper for Group 1a (`kAssoc`) formal relation expression. -/
noncomputable def kAssocExpr (u v w z : Vertex) (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) : RelExpr k u z :=
  let t1 := RelExpr.single k (Sum.inl (.kComp u v w huv hvw e₂ e₁))
    (.single (.kUnit hwz e₃)) .nil
  let tL := match e₃.comp? e₂ with
    | none => 0
    | some e₃₂ => RelExpr.single k (Sum.inl (.kComp u v z huv (lt_trans hvw hwz) e₃₂ e₁)) .nil .nil
  let tR := match e₂.comp? e₁ with
    | none => 0
    | some e₂₁ => RelExpr.single k (Sum.inl (.kComp u w z (lt_trans huv hvw) hwz e₃ e₂₁)) .nil .nil
  let t2 := RelExpr.single k (Sum.inl (.kComp v w z hvw hwz e₃ e₂))
    .nil (.single (.kUnit huv e₁))
  t1 - tL + tR - t2

/-- Helper for Group 2a (`inExtraPrecomp`) formal relation expression. -/
noncomputable def inExtraPrecompExpr (a : Fin 12) (e : KUnit m₀ .p .o) (y : Tag m₀) :
    RelExpr k .p (.line a.succ) :=
  let e_o := (ScalarArrowIdx.extraIn ⟨.o, Or.inr rfl⟩ a.castSucc).toKUnit m₀
  let hpo : level Vertex.p < level Vertex.o := by decide
  let hol : level Vertex.o < level (.line a.castSucc) := by simp [Vertex.level]
  let lhs := RelExpr.single k (Sum.inl (.stepExtraIn a ⟨.o, Or.inr rfl⟩ y)) .nil
    (.single (.kUnit hpo e))
  let rhs1 := RelExpr.single k (Sum.inl (.kComp .p .o (.line a.castSucc) hpo hol e_o e))
    (.single (.step a y rfl rfl)) .nil
  let rhs2 := if e = (KUnit.mk (.line a.castSucc) (.common ()) (.common ()) : KUnit m₀ .p .o) then
      RelExpr.single k (Sum.inl (.stepExtraIn a ⟨.p, Or.inl rfl⟩ y)) .nil .nil
    else 0
  lhs - (rhs1 + rhs2)

/-- Helper for Group 2b (`inConstPrecomp`) formal relation expression. -/
noncomputable def inConstPrecompExpr (a : Fin 12) (i : Vertex) (α : CoordIdx 1 .o i)
    (h : HIdx m₀) (κ : { y : Tag m₀ // isConstTag y = true }) (e : KUnit m₀ .p .o) :
    RelExpr k .p (.line a.succ) :=
  let base_o : InFamBase := ⟨⟨.o, Or.inr rfl⟩, i, α⟩
  let base_p : InFamBase := ⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩
  let hpo : level Vertex.p < level Vertex.o := by decide
  let hol0 : level Vertex.o < level (.line a.castSucc) := by simp [Vertex.level]
  let hol1 : level Vertex.o < level (.line a.succ) := by simp [Vertex.level]
  let A0 : KUnit m₀ .o (.line a.castSucc) := InFamIdx.toKUnit m₀ ⟨base_o, a.castSucc⟩ h
  let lhs := RelExpr.single k (Sum.inl (.constActionEq a base_o h κ)) .nil (.single (.kUnit hpo e)) +
    ∑ h' : HIdx m₀, constAction k i κ.1 h' h •
      RelExpr.single k (Sum.inl (.kComp .p .o (.line a.succ) hpo hol1
        (InFamIdx.toKUnit m₀ ⟨base_o, a.succ⟩ h') e)) .nil .nil
  let rhs1 := RelExpr.single k (Sum.inl (.kComp .p .o (.line a.castSucc) hpo hol0 A0 e))
    (.single (.step a κ.1 rfl rfl)) .nil
  let rhs2 := if e = (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o) then
      RelExpr.single k (Sum.inl (.constActionEq a base_p h κ)) .nil .nil
    else 0
  lhs - (rhs1 + rhs2)

/-- Helper for Group 2c (`outExtraPostcomp`) formal relation expression. -/
noncomputable def outExtraPostcompExpr (a : Fin 12) (e : KUnit m₀ .q .t) (y : Tag m₀) :
    RelExpr k (.line a.castSucc) .t :=
  let e_q := (ScalarArrowIdx.extraOut a.succ ⟨.q, Or.inl rfl⟩).toKUnit m₀
  let hlq : level (.line a.succ) < level Vertex.q := by simp [Vertex.level]
  let hqt : level Vertex.q < level Vertex.t := by decide
  let lhs := RelExpr.single k (Sum.inl (.stepExtraOut a ⟨.q, Or.inl rfl⟩ y))
    (.single (.kUnit hqt e)) .nil
  let rhs1 := RelExpr.single k (Sum.inl (.kComp (.line a.succ) .q .t hlq hqt e e_q))
    .nil (.single (.step a y rfl rfl))
  let rhs2 := if e = (KUnit.mk (.line a.succ) (.common ()) (.common ()) : KUnit m₀ .q .t) then
      RelExpr.single k (Sum.inl (.stepExtraOut a ⟨.t, Or.inr rfl⟩ y)) .nil .nil
    else 0
  lhs - (rhs1 + rhs2)

/-- Helper for Group 3a (`extraInOutOverlap`) formal relation expression. -/
noncomputable def extraInOutOverlapExpr (a : Fin 12) (v : InOutsideVertex) (w : OutOutsideVertex)
    (y : Tag m₀) : RelExpr k v.1 w.1 :=
  let sIn : ScalarArrowIdx := .extraIn v a.castSucc
  let sOut : ScalarArrowIdx := .extraOut a.succ w
  RelExpr.single k (Sum.inl (.stepExtraIn a v y)) (.single (.kUnit sOut.level_lt (sOut.toKUnit m₀))) .nil -
  RelExpr.single k (Sum.inl (.stepExtraOut a w y)) .nil (.single (.kUnit sIn.level_lt (sIn.toKUnit m₀)))

/-- Helper for Group 3b (`constExtraOutOverlap`) formal relation expression. -/
noncomputable def constExtraOutOverlapExpr (a : Fin 12) (base : InFamBase) (h : HIdx m₀)
    (w : OutOutsideVertex) (κ : { y : Tag m₀ // isConstTag y = true }) :
    RelExpr k base.v.1 w.1 :=
  let sOut : ScalarArrowIdx := .extraOut a.succ w
  let eOut : KUnit m₀ (.line a.succ) w.1 := sOut.toKUnit m₀
  let A0 : KUnit m₀ base.v.1 (.line a.castSucc) := InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ h
  let lhs := RelExpr.single k (Sum.inl (.constActionEq a base h κ))
      (.single (.kUnit sOut.level_lt eOut)) .nil +
    ∑ h' : HIdx m₀, constAction k base.label κ.1 h' h •
      RelExpr.single k (Sum.inl (.kComp base.v.1 (.line a.succ) w.1
        (base.v.level_lt_line a.succ) sOut.level_lt eOut
        (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h'))) .nil .nil
  let rhs := RelExpr.single k (Sum.inl (.stepExtraOut a w κ.1)) .nil
    (.single (.kUnit (base.v.level_lt_line a.castSucc) A0))
  lhs - rhs

/-- Helper for Group 4a (`lineOnExtraIn`) formal relation expression. -/
noncomputable def lineOnExtraInExpr (r : LineRelIdx) (v : InOutsideVertex) :
    RelExpr k v.1 r.interval.tgt :=
  let J := r.interval
  let sIn : ScalarArrowIdx := .extraIn v J.start.castSucc
  let eIn : KUnit m₀ v.1 J.src := sIn.toKUnit m₀
  let hlt : level v.1 < level r.toARel.src := by rw [r.toARel_src]; exact sIn.level_lt
  let lhs := RelExpr.single k r.toARel (r.toARel_tgt ▸ .nil)
    (.single (.kUnit hlt (r.toARel_src.symm ▸ eIn)))
  let rhs := ∑ w : Fin J.len → Tag m₀,
    (r.wordLaw w).toField k •
      RelExpr.single k (Sum.inl (.stepExtraIn J.start v (w ⟨0, J.hpos⟩)))
        (wordPathTail J w) .nil
  lhs - rhs

/-- Helper for Group 4b (`lineOnExtraOut`) formal relation expression. -/
noncomputable def lineOnExtraOutExpr (r : LineRelIdx) (w : OutOutsideVertex) :
    RelExpr k r.interval.src w.1 :=
  let J := r.interval
  let aLast : Fin 12 := ⟨J.start.val + J.len - 1, by have := J.hpos; have := J.hbound; omega⟩
  have haLast_succ : Vertex.line aLast.succ = J.tgt :=
    congrArg Vertex.line (Fin.ext (by show J.start.val + J.len - 1 + 1 = J.start.val + J.len; have := J.hpos; omega))
  let sOut : ScalarArrowIdx := .extraOut aLast.succ w
  let eOut : KUnit m₀ J.tgt w.1 := haLast_succ ▸ sOut.toKUnit m₀
  let hlt : level r.toARel.tgt < level w.1 := by rw [r.toARel_tgt, ← haLast_succ]; exact sOut.level_lt
  let lhs := RelExpr.single k r.toARel
    (.single (.kUnit hlt (r.toARel_tgt.symm ▸ eOut)))
    (r.toARel_src ▸ .nil)
  let rhs := ∑ word : Fin J.len → Tag m₀,
    (r.wordLaw word).toField k •
      RelExpr.single k (Sum.inl (.stepExtraOut aLast w (word ⟨J.len - 1, by have := J.hpos; omega⟩)))
        .nil (wordPathInit J word)
  lhs - rhs

/-- Helper for Group 4c (`shortConstOnInCommon`) formal relation expression. -/
noncomputable def shortConstOnInCommonExpr (I : ShortInterval)
    (s : { s : ShortLawSlot b₀ m₀ // isShortConstLaw s = true })
    (base : InFamBase) (h : HIdx m₀) : RelExpr k base.v.1 I.1.tgt :=
  let a₀ : Fin 12 := I.1.start
  let a₁ : Fin 12 := ⟨I.1.start.val + 1, by have := I.1.hbound; have := I.2; omega⟩
  have ha1_cast : Vertex.line a₁.castSucc = Vertex.line a₀.succ := rfl
  have ha1_succ : Vertex.line a₁.succ = I.1.tgt :=
    congrArg Vertex.line (Fin.ext (by show I.1.start.val + 1 + 1 = I.1.start.val + I.1.len; have := I.2; omega))
  let A0 : KUnit m₀ base.v.1 I.1.src := InFamIdx.toKUnit m₀ ⟨base, a₀.castSucc⟩ h
  let lhs := RelExpr.single k (Sum.inl (.shortLine I s.1)) .nil
    (.single (.kUnit (base.v.level_lt_line a₀.castSucc) A0))
  let rhs := ∑ w : Fin 2 → Tag m₀,
    if hw : shortLawWord s.1 w ≠ .zero then
      let κ₀ : { y : Tag m₀ // isConstTag y = true } := ⟨w ⟨0, by decide⟩, shortLawWord_const_tags s.2 hw ⟨0, by decide⟩⟩
      let κ₁ : { y : Tag m₀ // isConstTag y = true } := ⟨w ⟨1, by decide⟩, shortLawWord_const_tags s.2 hw ⟨1, by decide⟩⟩
      (shortLawWord s.1 w).toField k •
        (RelExpr.single k (Sum.inl (.constActionEq a₀ base h κ₀))
            (.single (.step a₁ κ₁.1 ha1_cast.symm ha1_succ.symm)) .nil +
         ∑ h₁ : HIdx m₀, constAction k base.label κ₀.1 h₁ h •
            RelExpr.single k (Sum.inl (.constActionEq a₁ base h₁ κ₁)) (ha1_succ ▸ .nil) .nil)
    else 0
  lhs - rhs

/-- The explicit formal relation expression attached to every index `ι : Part1IdentityIdx k`. -/
noncomputable def part1IdentityExpr : (ι : Part1IdentityIdx k) → Σ u w : Vertex, RelExpr k u w
  | .kAssoc u v w z huv hvw hwz e₃ e₂ e₁ =>
      ⟨u, z, kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁⟩
  | .lineInternal a b i =>
      ⟨.line a, .line b, lineRelExprIncl k a b (lineIdentityBasis k a b i).1⟩
  | .inExtraPrecomp a e y =>
      ⟨.p, .line a.succ, inExtraPrecompExpr k a e y⟩
  | .inConstPrecomp a i α h κ e =>
      ⟨.p, .line a.succ, inConstPrecompExpr k a i α h κ e⟩
  | .outExtraPostcomp a e y =>
      ⟨.line a.castSucc, .t, outExtraPostcompExpr k a e y⟩
  | .extraInOutOverlap a v w y =>
      ⟨v.1, w.1, extraInOutOverlapExpr k a v w y⟩
  | .constExtraOutOverlap a base h w κ =>
      ⟨base.v.1, w.1, constExtraOutOverlapExpr k a base h w κ⟩
  | .lineOnExtraIn r v =>
      ⟨v.1, r.interval.tgt, lineOnExtraInExpr k r v⟩
  | .lineOnExtraOut r w =>
      ⟨r.interval.src, w.1, lineOnExtraOutExpr k r w⟩
  | .shortConstOnInCommon I s base h =>
      ⟨base.v.1, I.1.tgt, shortConstOnInCommonExpr k I s base h⟩

/-- Helper: `evalPoly` of `kAssocExpr` is `0`. -/
private lemma evalPoly_kAssocExpr (u v w z : Vertex) (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) :
    RelExpr.evalPoly k (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  unfold kAssocExpr
  simp only [map_sub, map_add, RelExpr.evalPoly_single, aRelPoly, structRelPoly]
  have h1 : ∀ {a b : Vertex} (P : PathPoly k m₀ a b),
      PathPoly.comp (PathPoly.ofPath CPath.nil) P = P := fun P ↦ PathPoly.one_comp P
  have h2 : ∀ {a b : Vertex} (P : PathPoly k m₀ a b),
      PathPoly.comp P (PathPoly.ofPath CPath.nil) = P := fun P ↦ PathPoly.comp_one P
  have h3 : ∀ {a b : Vertex} (α : CArrow m₀ a b),
      PathPoly.ofPath (CPath.single α) = PathPoly.ofArrow (k := k) α := fun _ ↦ rfl
  simp only [h1, h2, h3]
  have hassoc := KUnit.comp?_assoc e₃ e₂ e₁
  cases h32 : e₃.comp? e₂ with
  | none =>
    cases h21 : e₂.comp? e₁ with
    | none =>
      simp only [map_zero, PathPoly.comp_assoc]
      abel
    | some e₂₁ =>
      rw [h32, h21] at hassoc
      dsimp only [Option.bind] at hassoc
      have hnone : e₃.comp? e₂₁ = none := hassoc.symm
      simp only [hnone, map_zero, RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2,
        PathPoly.comp_sub, PathPoly.comp_assoc]
      abel
  | some e₃₂ =>
    cases h21 : e₂.comp? e₁ with
    | none =>
      rw [h32, h21] at hassoc
      dsimp only [Option.bind] at hassoc
      have hnone : e₃₂.comp? e₁ = none := hassoc
      simp only [hnone, map_zero, RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2,
        PathPoly.sub_comp, PathPoly.comp_assoc]
      abel
    | some e₂₁ =>
      rw [h32, h21] at hassoc
      dsimp only [Option.bind] at hassoc
      cases h321 : e₃₂.comp? e₁ with
      | none =>
        have h321' : e₃.comp? e₂₁ = none := hassoc.symm.trans h321
        simp only [h321, h321', RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2,
          PathPoly.comp_sub, PathPoly.sub_comp, PathPoly.comp_assoc]
        abel
      | some e₃₂₁ =>
        have h321' : e₃.comp? e₂₁ = some e₃₂₁ := hassoc.symm.trans h321
        simp only [h321, h321', RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2,
          PathPoly.comp_sub, PathPoly.sub_comp, PathPoly.comp_assoc]
        abel

/-- Every generating identity in `Part1IdentityIdx k` evaluates to `0` in `PathPoly`. -/
theorem part1IdentityExpr_evalPoly_eq_zero (ι : Part1IdentityIdx k) :
    RelExpr.evalPoly k (part1IdentityExpr k ι).2.2 = 0 := by
  have h1 : ∀ {a b : Vertex} (P : PathPoly k m₀ a b),
      PathPoly.comp (PathPoly.ofPath CPath.nil) P = P := fun P ↦ PathPoly.one_comp P
  have h2 : ∀ {a b : Vertex} (P : PathPoly k m₀ a b),
      PathPoly.comp P (PathPoly.ofPath CPath.nil) = P := fun P ↦ PathPoly.comp_one P
  have h3 : ∀ {a b : Vertex} (α : CArrow m₀ a b),
      PathPoly.ofPath (CPath.single α) = PathPoly.ofArrow (k := k) α := fun _ ↦ rfl
  cases ι with
  | kAssoc u v w z huv hvw hwz e₃ e₂ e₁ =>
    exact evalPoly_kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁
  | lineInternal a b i =>
    exact (lineIdentityBasis k a b i).2
  | inExtraPrecomp a e y =>
    change RelExpr.evalPoly k (inExtraPrecompExpr k a e y) = 0
    unfold inExtraPrecompExpr
    rw [map_sub, map_add, RelExpr.evalPoly_single, RelExpr.evalPoly_single]
    dsimp only [aRelPoly, structRelPoly]
    rw [extraIn_o_comp?_iff]
    split_ifs with he
    · simp only [RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2, h3,
        PathPoly.comp_sub, PathPoly.comp_assoc]
      abel
    · simp only [map_zero, h1, h2, h3, PathPoly.comp_assoc]
      abel
  | inConstPrecomp a i α h κ e =>
    change RelExpr.evalPoly k (inConstPrecompExpr k a i α h κ e) = 0
    unfold inConstPrecompExpr
    have hpo : level Vertex.p < level Vertex.o := by decide
    have hol1 : level Vertex.o < level (.line a.succ) := by simp [Vertex.level]
    have hpl1 : level Vertex.p < level (.line a.succ) := by simp [Vertex.level]
    rw [map_sub, map_add, map_add, map_sum, RelExpr.evalPoly_single, RelExpr.evalPoly_single]
    dsimp only [aRelPoly, structRelPoly]
    rw [inFam_o_comp?_iff]
    have hsum : (∑ h' : HIdx m₀, RelExpr.evalPoly k (constAction k i κ.1 h' h •
        RelExpr.single k (Sum.inl (.kComp .p .o (.line a.succ) hpo hol1
          (InFamIdx.toKUnit m₀ ⟨⟨⟨.o, Or.inr rfl⟩, i, α⟩, a.succ⟩ h') e)) .nil .nil)) =
        if e = (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o) then
          ∑ h' : HIdx m₀, constAction k i κ.1 h' h •
            (PathPoly.comp (PathPoly.ofArrow (CArrow.kUnit hol1
              (InFamIdx.toKUnit m₀ ⟨⟨⟨.o, Or.inr rfl⟩, i, α⟩, a.succ⟩ h')))
              (PathPoly.ofArrow (CArrow.kUnit hpo e)) -
             PathPoly.ofArrow (CArrow.kUnit hpl1
              (InFamIdx.toKUnit m₀ ⟨⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩, a.succ⟩ h')))
        else
          ∑ h' : HIdx m₀, constAction k i κ.1 h' h •
            PathPoly.comp (PathPoly.ofArrow (CArrow.kUnit hol1
              (InFamIdx.toKUnit m₀ ⟨⟨⟨.o, Or.inr rfl⟩, i, α⟩, a.succ⟩ h')))
              (PathPoly.ofArrow (CArrow.kUnit hpo e)) := by
      split_ifs with he
      · refine Finset.sum_congr rfl fun h' _ ↦ ?_
        rw [map_smul, RelExpr.evalPoly_single]
        dsimp only [aRelPoly, structRelPoly]
        rw [inFam_o_comp?_iff, ite_eq_left_iff.mpr (fun h0 ↦ absurd he h0)]
        simp only [h1, h2]
      · refine Finset.sum_congr rfl fun h' _ ↦ ?_
        rw [map_smul, RelExpr.evalPoly_single]
        dsimp only [aRelPoly, structRelPoly]
        rw [inFam_o_comp?_iff, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 he)]
        simp only [h1, h2]
    rw [hsum]
    split_ifs with he
    · simp only [RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2, h3,
        PathPoly.sub_comp, PathPoly.comp_sub, PathPoly.sum_comp, PathPoly.smul_comp,
        PathPoly.comp_assoc, smul_sub, Finset.sum_sub_distrib]
      abel
    · simp only [map_zero, h1, h2, h3, PathPoly.sub_comp, PathPoly.sum_comp, PathPoly.smul_comp,
        PathPoly.comp_assoc]
      abel
  | outExtraPostcomp a e y =>
    change RelExpr.evalPoly k (outExtraPostcompExpr k a e y) = 0
    unfold outExtraPostcompExpr
    rw [map_sub, map_add, RelExpr.evalPoly_single, RelExpr.evalPoly_single]
    dsimp only [aRelPoly, structRelPoly]
    rw [extraOut_q_comp?_iff]
    split_ifs with he
    · simp only [RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2, h3,
        PathPoly.sub_comp, PathPoly.comp_assoc]
      abel
    · simp only [map_zero, h1, h2, h3, PathPoly.comp_assoc]
      abel
  | extraInOutOverlap a v w y =>
    change RelExpr.evalPoly k (extraInOutOverlapExpr k a v w y) = 0
    unfold extraInOutOverlapExpr
    simp only [map_sub, RelExpr.evalPoly_single, aRelPoly, structRelPoly, h1, h2, h3,
      PathPoly.comp_assoc, sub_self]
  | constExtraOutOverlap a base h w κ =>
    change RelExpr.evalPoly k (constExtraOutOverlapExpr k a base h w κ) = 0
    rcases base with ⟨bv, bi, bα⟩
    unfold constExtraOutOverlapExpr
    rw [map_sub, map_add, map_sum, RelExpr.evalPoly_single, RelExpr.evalPoly_single]
    have hnone : ∀ h' : HIdx m₀,
        ((ScalarArrowIdx.extraOut a.succ w).toKUnit m₀).comp?
          (InFamIdx.toKUnit m₀ ⟨⟨bv, bi, bα⟩, a.succ⟩ h') = none := fun h' ↦ by
      unfold KUnit.comp? ScalarArrowIdx.toKUnit InFamIdx.toKUnit
      dsimp only
      split_ifs with h1' h2'
      · subst h1'; cases h2'
      · rfl
      · rfl
    have hsum : (∑ h' : HIdx m₀, RelExpr.evalPoly k (constAction k bi κ.1 h' h •
        RelExpr.single k (Sum.inl (.kComp bv.1 (.line a.succ) w.1
          (bv.level_lt_line a.succ) (ScalarArrowIdx.extraOut a.succ w).level_lt
          ((ScalarArrowIdx.extraOut a.succ w).toKUnit m₀)
          (InFamIdx.toKUnit m₀ ⟨⟨bv, bi, bα⟩, a.succ⟩ h'))) .nil .nil)) =
        ∑ h' : HIdx m₀, constAction k bi κ.1 h' h •
          PathPoly.comp
            (PathPoly.ofArrow (CArrow.kUnit (ScalarArrowIdx.extraOut a.succ w).level_lt
              ((ScalarArrowIdx.extraOut a.succ w).toKUnit m₀)))
            (PathPoly.ofArrow (CArrow.kUnit (bv.level_lt_line a.succ)
              (InFamIdx.toKUnit m₀ ⟨⟨bv, bi, bα⟩, a.succ⟩ h'))) := by
      refine Finset.sum_congr rfl fun h' _ ↦ ?_
      rw [map_smul, RelExpr.evalPoly_single]
      dsimp only [aRelPoly, structRelPoly]
      rw [hnone h']
      simp only [h1, h2]
    rw [hsum]
    dsimp only [aRelPoly, structRelPoly]
    simp only [h1, h2, h3, PathPoly.comp_sub, PathPoly.comp_sum, PathPoly.comp_smul,
      PathPoly.comp_assoc]
    abel
  | lineOnExtraIn r v =>
    cases r with
    | short I s =>
      change RelExpr.evalPoly k (lineOnExtraInExpr k (.short I s) v) = 0
      unfold lineOnExtraInExpr
      dsimp only [LineRelIdx.toARel, LineRelIdx.interval, LineRelIdx.wordLaw]
      rw [map_sub, map_sum, RelExpr.evalPoly_single]
      dsimp only [aRelPoly, structRelPoly, evalWordLawPoly]
      rw [h1, h3, WordLaw.eval_eq_smul (k := k), PathPoly.sum_comp]
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, RelExpr.evalPoly_single, PathPoly.smul_comp]
      congr 1
      dsimp only [aRelPoly, structRelPoly, StepInterval.src]
      rw [h2, wordPath_eq_tail_comp_first, ← PathPoly.ofPath_comp, h3]
      exact PathPoly.comp_assoc _ _ _
    | longStruct I s =>
      change RelExpr.evalPoly k (lineOnExtraInExpr k (.longStruct I s) v) = 0
      unfold lineOnExtraInExpr
      dsimp only [LineRelIdx.toARel, LineRelIdx.interval, LineRelIdx.wordLaw]
      rw [map_sub, map_sum, RelExpr.evalPoly_single]
      dsimp only [aRelPoly, structRelPoly, evalWordLawPoly]
      rw [h1, h3, WordLaw.eval_eq_smul (k := k), PathPoly.sum_comp]
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, RelExpr.evalPoly_single, PathPoly.smul_comp]
      congr 1
      dsimp only [aRelPoly, structRelPoly, StepInterval.src]
      rw [h2, wordPath_eq_tail_comp_first, ← PathPoly.ofPath_comp, h3]
      exact PathPoly.comp_assoc _ _ _
    | longTest I s =>
      change RelExpr.evalPoly k (lineOnExtraInExpr k (.longTest I s) v) = 0
      unfold lineOnExtraInExpr
      dsimp only [LineRelIdx.toARel, LineRelIdx.interval, LineRelIdx.wordLaw]
      rw [map_sub, map_sum, RelExpr.evalPoly_single]
      dsimp only [aRelPoly, testRelPoly, evalWordLawPoly]
      rw [h1, h3, WordLaw.eval_eq_smul (k := k), PathPoly.sum_comp]
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, RelExpr.evalPoly_single, PathPoly.smul_comp]
      congr 1
      dsimp only [aRelPoly, structRelPoly, StepInterval.src]
      rw [h2, wordPath_eq_tail_comp_first, ← PathPoly.ofPath_comp, h3]
      exact PathPoly.comp_assoc _ _ _
  | lineOnExtraOut r w =>
    have hstep_cast : ∀ (J : StepInterval) (word : Fin J.len → Tag m₀),
        let aLast : Fin 12 := ⟨J.start.val + J.len - 1, by have := J.hpos; have := J.hbound; omega⟩
        let haLast_succ : Vertex.line aLast.succ = J.tgt :=
          congrArg Vertex.line (Fin.ext (by show J.start.val + J.len - 1 + 1 = J.start.val + J.len; have := J.hpos; omega))
        PathPoly.comp
          (PathPoly.ofArrow (k := k) (CArrow.kUnit (haLast_succ ▸ (ScalarArrowIdx.extraOut aLast.succ w).level_lt)
            (haLast_succ ▸ (ScalarArrowIdx.extraOut aLast.succ w).toKUnit m₀)))
          (PathPoly.ofPath (J.wordPath word)) =
        PathPoly.comp
          (PathPoly.comp
            (PathPoly.ofArrow (CArrow.kUnit (ScalarArrowIdx.extraOut aLast.succ w).level_lt
              ((ScalarArrowIdx.extraOut aLast.succ w).toKUnit m₀)))
            (PathPoly.ofArrow (CArrow.step aLast (word ⟨J.len - 1, by have := J.hpos; omega⟩) rfl rfl)))
          (PathPoly.ofPath (wordPathInit J word)) := by
      intro J word aLast haLast_succ
      rw [wordPath_eq_last_comp_init]
      have hgen : ∀ {v₁ v₂ : Vertex} (hv : v₁ = v₂) (e : KUnit m₀ v₁ w.1) (hlt : level v₁ < level w.1)
          (a : Fin 12) (y : Tag m₀) (h1' : v₁ = .line a.succ) (h2' : v₂ = .line a.succ)
          (p₂ : CPath m₀ J.src (.line a.castSucc)),
          PathPoly.comp (PathPoly.ofArrow (k := k) (CArrow.kUnit (hv ▸ hlt) (hv ▸ e)))
            (PathPoly.ofPath ((CPath.single (.step a y rfl h2')).comp p₂)) =
          PathPoly.comp (PathPoly.comp (PathPoly.ofArrow (CArrow.kUnit hlt e))
            (PathPoly.ofArrow (.step a y rfl h1'))) (PathPoly.ofPath p₂) := by
        rintro _ _ rfl e hlt a y h1' h2' p₂
        rw [← PathPoly.ofPath_comp, PathPoly.comp_assoc]; rfl
      exact hgen haLast_succ ((ScalarArrowIdx.extraOut aLast.succ w).toKUnit m₀)
        (ScalarArrowIdx.extraOut aLast.succ w).level_lt aLast
        (word ⟨J.len - 1, by have := J.hpos; omega⟩) rfl haLast_succ.symm (wordPathInit J word)
    cases r with
    | short I s =>
      change RelExpr.evalPoly k (lineOnExtraOutExpr k (.short I s) w) = 0
      unfold lineOnExtraOutExpr
      dsimp only [LineRelIdx.toARel, LineRelIdx.interval, LineRelIdx.wordLaw]
      rw [map_sub, map_sum, RelExpr.evalPoly_single]
      dsimp only [aRelPoly, structRelPoly, evalWordLawPoly]
      rw [h2, h3, WordLaw.eval_eq_smul (k := k), PathPoly.comp_sum]
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun word _ ↦ ?_
      rw [map_smul, RelExpr.evalPoly_single, PathPoly.comp_smul]
      congr 1; dsimp only [aRelPoly, structRelPoly]; rw [h1]; exact hstep_cast I.1 word
    | longStruct I s =>
      change RelExpr.evalPoly k (lineOnExtraOutExpr k (.longStruct I s) w) = 0
      unfold lineOnExtraOutExpr
      dsimp only [LineRelIdx.toARel, LineRelIdx.interval, LineRelIdx.wordLaw]
      rw [map_sub, map_sum, RelExpr.evalPoly_single]
      dsimp only [aRelPoly, structRelPoly, evalWordLawPoly]
      rw [h2, h3, WordLaw.eval_eq_smul (k := k), PathPoly.comp_sum]
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun word _ ↦ ?_
      rw [map_smul, RelExpr.evalPoly_single, PathPoly.comp_smul]
      congr 1; dsimp only [aRelPoly, structRelPoly]; rw [h1]; exact hstep_cast I.1 word
    | longTest I s =>
      change RelExpr.evalPoly k (lineOnExtraOutExpr k (.longTest I s) w) = 0
      unfold lineOnExtraOutExpr
      dsimp only [LineRelIdx.toARel, LineRelIdx.interval, LineRelIdx.wordLaw]
      rw [map_sub, map_sum, RelExpr.evalPoly_single]
      dsimp only [aRelPoly, testRelPoly, evalWordLawPoly]
      rw [h2, h3, WordLaw.eval_eq_smul (k := k), PathPoly.comp_sum]
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun word _ ↦ ?_
      rw [map_smul, RelExpr.evalPoly_single, PathPoly.comp_smul]
      congr 1; dsimp only [aRelPoly, structRelPoly]; rw [h1]; exact hstep_cast I.1 word
  | shortConstOnInCommon I s base h =>
    change RelExpr.evalPoly k (shortConstOnInCommonExpr k I s base h) = 0
    rcases I with ⟨⟨st, len, hpos, hb⟩, hlen⟩
    dsimp only at hlen; subst hlen
    let I0 : ShortInterval := ⟨⟨st, 2, hpos, hb⟩, rfl⟩
    change RelExpr.evalPoly k (shortConstOnInCommonExpr k I0 s base h) = 0
    unfold shortConstOnInCommonExpr
    rw [map_sub, map_sum, RelExpr.evalPoly_single]
    let a₀ : Fin 12 := st
    let a₁ : Fin 12 := ⟨st.val + 1, by omega⟩
    dsimp only [I0, aRelPoly, structRelPoly, evalWordLawPoly]
    rw [h1, h3, WordLaw.eval_eq_smul (k := k), PathPoly.sum_comp]
    have hRHS : (∑ w : Fin 2 → Tag m₀,
        RelExpr.evalPoly k (if hw : shortLawWord s.1 w ≠ .zero then
          let κ₀ : { y : Tag m₀ // isConstTag y = true } := ⟨w ⟨0, by decide⟩, shortLawWord_const_tags s.2 hw ⟨0, by decide⟩⟩
          let κ₁ : { y : Tag m₀ // isConstTag y = true } := ⟨w ⟨1, by decide⟩, shortLawWord_const_tags s.2 hw ⟨1, by decide⟩⟩
          (shortLawWord s.1 w).toField k •
            (RelExpr.single k (Sum.inl (.constActionEq a₀ base h κ₀))
                (.single (.step a₁ κ₁.1 rfl rfl)) .nil +
             ∑ h₁ : HIdx m₀, constAction k base.label κ₀.1 h₁ h •
                RelExpr.single k (Sum.inl (.constActionEq a₁ base h₁ κ₁)) .nil .nil)
        else 0)) =
        (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k •
          PathPoly.comp (PathPoly.ofPath ((StepInterval.mk st 2 hpos hb).wordPath w))
            (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₀.castSucc)
              (InFamIdx.toKUnit m₀ ⟨base, a₀.castSucc⟩ h)))) -
        ∑ h₂ : HIdx m₀,
          (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k *
            (constAction k base.label (w ⟨1, by decide⟩) *
              constAction k base.label (w ⟨0, by decide⟩)) h₂ h) •
            PathPoly.ofArrow (k := k) (CArrow.kUnit (base.v.level_lt_line a₁.succ)
              (InFamIdx.toKUnit m₀ ⟨base, a₁.succ⟩ h₂)) := by
      have hterm : ∀ w : Fin 2 → Tag m₀,
          RelExpr.evalPoly k (if hw : shortLawWord s.1 w ≠ .zero then
            let κ₀ : { y : Tag m₀ // isConstTag y = true } := ⟨w ⟨0, by decide⟩, shortLawWord_const_tags s.2 hw ⟨0, by decide⟩⟩
            let κ₁ : { y : Tag m₀ // isConstTag y = true } := ⟨w ⟨1, by decide⟩, shortLawWord_const_tags s.2 hw ⟨1, by decide⟩⟩
            (shortLawWord s.1 w).toField k •
              (RelExpr.single k (Sum.inl (.constActionEq a₀ base h κ₀))
                  (.single (.step a₁ κ₁.1 rfl rfl)) .nil +
               ∑ h₁ : HIdx m₀, constAction k base.label κ₀.1 h₁ h •
                  RelExpr.single k (Sum.inl (.constActionEq a₁ base h₁ κ₁)) .nil .nil)
          else 0) =
          (shortLawWord s.1 w).toField k •
            PathPoly.comp (PathPoly.ofPath ((StepInterval.mk st 2 hpos hb).wordPath w))
              (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₀.castSucc)
                (InFamIdx.toKUnit m₀ ⟨base, a₀.castSucc⟩ h))) -
          ∑ h₂ : HIdx m₀,
            ((shortLawWord s.1 w).toField k *
              (constAction k base.label (w ⟨1, by decide⟩) *
                constAction k base.label (w ⟨0, by decide⟩)) h₂ h) •
              PathPoly.ofArrow (k := k) (CArrow.kUnit (base.v.level_lt_line a₁.succ)
                (InFamIdx.toKUnit m₀ ⟨base, a₁.succ⟩ h₂)) := by
        intro w
        split_ifs with hw
        · rw [map_smul, map_add, map_sum, RelExpr.evalPoly_single]
          have hsum1 : (∑ h₁ : HIdx m₀, RelExpr.evalPoly k (constAction k base.label (w ⟨0, by decide⟩) h₁ h •
              RelExpr.single k (Sum.inl (.constActionEq a₁ base h₁
                ⟨w ⟨1, by decide⟩, shortLawWord_const_tags s.2 hw ⟨1, by decide⟩⟩)) .nil .nil)) =
              (∑ h₁ : HIdx m₀, constAction k base.label (w ⟨0, by decide⟩) h₁ h •
                PathPoly.comp (PathPoly.ofArrow (CArrow.step a₁ (w ⟨1, by decide⟩) rfl rfl))
                  (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₁.castSucc)
                    (InFamIdx.toKUnit m₀ ⟨base, a₁.castSucc⟩ h₁)))) -
              ∑ h₂ : HIdx m₀,
                (constAction k base.label (w ⟨1, by decide⟩) *
                  constAction k base.label (w ⟨0, by decide⟩)) h₂ h •
                  PathPoly.ofArrow (k := k) (CArrow.kUnit (base.v.level_lt_line a₁.succ)
                    (InFamIdx.toKUnit m₀ ⟨base, a₁.succ⟩ h₂)) := by
            have hstep : ∀ h₁ : HIdx m₀,
                RelExpr.evalPoly k (constAction k base.label (w ⟨0, by decide⟩) h₁ h •
                  RelExpr.single k (Sum.inl (.constActionEq a₁ base h₁
                    ⟨w ⟨1, by decide⟩, shortLawWord_const_tags s.2 hw ⟨1, by decide⟩⟩)) .nil .nil) =
                constAction k base.label (w ⟨0, by decide⟩) h₁ h •
                  PathPoly.comp (PathPoly.ofArrow (CArrow.step a₁ (w ⟨1, by decide⟩) rfl rfl))
                    (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₁.castSucc)
                      (InFamIdx.toKUnit m₀ ⟨base, a₁.castSucc⟩ h₁))) -
                ∑ h₂ : HIdx m₀,
                  (constAction k base.label (w ⟨0, by decide⟩) h₁ h *
                    constAction k base.label (w ⟨1, by decide⟩) h₂ h₁) •
                    PathPoly.ofArrow (k := k) (CArrow.kUnit (base.v.level_lt_line a₁.succ)
                      (InFamIdx.toKUnit m₀ ⟨base, a₁.succ⟩ h₂)) := fun h₁ ↦ by
              rw [map_smul, RelExpr.evalPoly_single, h1, h2]
              dsimp only [aRelPoly, structRelPoly]
              rw [smul_sub, Finset.smul_sum]
              refine congrArg (_ - ·) (Finset.sum_congr rfl fun h₂ _ ↦ smul_smul _ _ _)
            rw [Finset.sum_congr rfl (fun h₁ _ ↦ hstep h₁), Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_smul]
            refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
            rw [mul_comm]
          rw [hsum1]
          dsimp only [aRelPoly, structRelPoly]
          rw [h2, h3, PathPoly.comp_sub, PathPoly.comp_sum]
          have hsm : (∑ x : HIdx m₀,
              PathPoly.comp (PathPoly.ofArrow (CArrow.step a₁ (w ⟨1, by decide⟩) rfl rfl))
                (constAction k base.label (w ⟨0, by decide⟩) x h •
                  PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₀.succ)
                    (InFamIdx.toKUnit m₀ ⟨base, a₀.succ⟩ x)))) =
              ∑ x : HIdx m₀, constAction k base.label (w ⟨0, by decide⟩) x h •
                PathPoly.comp (PathPoly.ofArrow (CArrow.step a₁ (w ⟨1, by decide⟩) rfl rfl))
                  (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₁.castSucc)
                    (InFamIdx.toKUnit m₀ ⟨base, a₁.castSucc⟩ x))) :=
            Finset.sum_congr rfl fun _ _ ↦ PathPoly.comp_smul _ _ _
          rw [hsm]
          have hwp : PathPoly.ofPath (k := k) ((StepInterval.mk st 2 hpos hb).wordPath w) =
              PathPoly.comp (PathPoly.ofArrow (CArrow.step a₁ (w ⟨1, by decide⟩) rfl rfl))
                (PathPoly.ofArrow (CArrow.step a₀ (w ⟨0, by decide⟩) rfl rfl)) := by
            rw [PathPoly.ofArrow, PathPoly.ofArrow, PathPoly.ofPath_comp]
            rfl
          have hcancel : ∀ (P Q R : PathPoly k m₀ base.v.1 (.line a₁.succ)),
              (P - Q) + (Q - R) = P - R := fun _ _ _ ↦ sub_add_sub_cancel _ _ _
          have hStepL : PathPoly.comp (PathPoly.ofPath (k := k) ((StepInterval.mk st 2 hpos hb).wordPath w))
                (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₀.castSucc)
                  (InFamIdx.toKUnit m₀ ⟨base, a₀.castSucc⟩ h))) =
              PathPoly.comp (PathPoly.ofArrow (CArrow.step a₁ (w ⟨1, by decide⟩) rfl rfl))
                (PathPoly.comp (PathPoly.ofArrow (CArrow.step a₀ (w ⟨0, by decide⟩) rfl rfl))
                  (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₀.castSucc)
                    (InFamIdx.toKUnit m₀ ⟨base, a₀.castSucc⟩ h)))) := by
            rw [hwp]; exact PathPoly.comp_assoc _ _ _
          rw [hStepL, hcancel, smul_sub, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
          rw [smul_smul]
        · push Not at hw
          rw [map_zero, hw]
          simp only [SignedCoeff.toField, zero_mul, zero_smul, Finset.sum_const_zero, sub_zero]
          exact (zero_smul k _).symm
      rw [Finset.sum_congr rfl (fun w _ ↦ hterm w), Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
      rw [Finset.sum_smul]
    have hRHS' : (∑ w : Fin 2 → Tag m₀,
        RelExpr.evalPoly k (if hw : shortLawWord s.1 w ≠ .zero then
          (shortLawWord s.1 w).toField k •
            (RelExpr.single k (Sum.inl (.constActionEq a₀ base h ⟨w ⟨0, by decide⟩, shortLawWord_const_tags s.2 hw ⟨0, by decide⟩⟩))
                (.single (.step a₁ (w ⟨1, by decide⟩) rfl rfl)) .nil +
             ∑ h₁ : HIdx m₀, constAction k base.label (w ⟨0, by decide⟩) h₁ h •
                RelExpr.single k (Sum.inl (.constActionEq a₁ base h₁ ⟨w ⟨1, by decide⟩, shortLawWord_const_tags s.2 hw ⟨1, by decide⟩⟩)) .nil .nil)
        else 0)) =
        (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k •
          PathPoly.comp (PathPoly.ofPath ((StepInterval.mk st 2 hpos hb).wordPath w))
            (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₀.castSucc)
              (InFamIdx.toKUnit m₀ ⟨base, a₀.castSucc⟩ h)))) -
        ∑ h₂ : HIdx m₀,
          (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k *
            (constAction k base.label (w ⟨1, by decide⟩) *
              constAction k base.label (w ⟨0, by decide⟩)) h₂ h) •
            PathPoly.ofArrow (k := k) (CArrow.kUnit (base.v.level_lt_line a₁.succ)
              (InFamIdx.toKUnit m₀ ⟨base, a₁.succ⟩ h₂)) := hRHS
    have hlaw_zero : ∀ h₂ : HIdx m₀,
        (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k *
          (constAction k base.label (w ⟨1, by decide⟩) *
            constAction k base.label (w ⟨0, by decide⟩)) h₂ h) = 0 := fun h₂ ↦ by
      have hM : (shortLawWord s.1).eval (evalWordMonoid (constPosMat k base.label)) = 0 :=
        constPosMat_satisfies_shortLaw k base.label s.1
      have hH : (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k •
          (constAction k base.label (w ⟨1, by decide⟩) *
            constAction k base.label (w ⟨0, by decide⟩))) = 0 := by
        have h0 := congrArg (posMatEquivHMat k m₀) hM
        rw [map_zero, WordLaw.eval_eq_smul (k := k), map_sum] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hsm : posMatEquivHMat k m₀ ((shortLawWord s.1 w).toField k •
            evalWordMonoid (constPosMat k base.label) w) =
            (shortLawWord s.1 w).toField k •
              posMatEquivHMat k m₀ (evalWordMonoid (constPosMat k base.label) w) := by
          ext x y; simp [posMatEquivHMat]
        rw [hsm]
        congr 1
        have hew : evalWordMonoid (constPosMat k base.label) w =
            constPosMat k base.label (w ⟨1, by decide⟩) *
              constPosMat k base.label (w ⟨0, by decide⟩) := by
          simp [evalWordMonoid]
        rw [hew, map_mul]; rfl
      have hval := congrFun (congrFun hH h₂) h
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using hval
    have hsum0 : (∑ h₂ : HIdx m₀,
        (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k *
          (constAction k base.label (w ⟨1, by decide⟩) *
            constAction k base.label (w ⟨0, by decide⟩)) h₂ h) •
          PathPoly.ofArrow (k := k) (CArrow.kUnit (base.v.level_lt_line a₁.succ)
            (InFamIdx.toKUnit m₀ ⟨base, a₁.succ⟩ h₂))) = 0 := by
      apply Finset.sum_eq_zero; intro h₂ _
      rw [hlaw_zero h₂, zero_smul]
    have hRHS'' : _ = (∑ w : Fin 2 → Tag m₀, (shortLawWord s.1 w).toField k •
          PathPoly.comp (PathPoly.ofPath (k := k) ((StepInterval.mk st 2 hpos hb).wordPath w))
            (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a₀.castSucc)
              (InFamIdx.toKUnit m₀ ⟨base, a₀.castSucc⟩ h))) : PathPoly k m₀ base.v.1 (.line a₁.succ)) - 0 :=
      hRHS'.trans (congrArg ((_ : PathPoly k m₀ base.v.1 (.line a₁.succ)) - ·) hsum0)
    have hRHS''' := hRHS''.trans (sub_zero _)
    exact sub_eq_zero.mpr ((Finset.sum_congr rfl fun w _ ↦ PathPoly.smul_comp _ _ _).trans hRHS'''.symm)

/-- Predicate that a raw relation assignment `Φ` respects all generating identities in
`Part1IdentityIdx k`. -/
def RespectsPart1Identities {X Y : CRep k m₀} (Φ : ARelAssign k X Y) : Prop :=
  ∀ ι : Part1IdentityIdx k, RelExpr.evalAssign k Φ (part1IdentityExpr k ι).2.2 = 0

lemma RespectsPart1Identities.sub {X Y : CRep k m₀} {Φ₁ Φ₂ : ARelAssign k X Y}
    (h₁ : RespectsPart1Identities k Φ₁) (h₂ : RespectsPart1Identities k Φ₂) :
    RespectsPart1Identities k (Φ₁ - Φ₂) := fun ι ↦ by
  rw [RelExpr.evalAssign_sub_assign, h₁ ι, h₂ ι, sub_self]

lemma RespectsPart1Identities.varToRelAssign {X Y : ARep k} (η : CVariation k X.toCRep Y.toCRep) :
    RespectsPart1Identities k (varToRelAssign k η) := fun ι ↦
  varToRelAssign_respects_identity k η _ (part1IdentityExpr_evalPoly_eq_zero k ι)

/-- An assignment respects the `lineInternal` basis elements iff it vanishes on EVERY
line-internal formal identity `E ∈ ker(lineEvalPoly k a b)`. -/
lemma respectsLineInternal_iff {X Y : CRep k m₀} (Φ : ARelAssign k X Y) :
    (∀ (a b : Fin 13) (i : Fin (Module.finrank k (lineIdentitySubmodule k a b))),
      RelExpr.evalAssign k Φ (lineRelExprIncl k a b (lineIdentityBasis k a b i).1) = 0) ↔
    (∀ (a b : Fin 13) (E : LineRelExpr k a b), lineEvalPoly k a b E = 0 →
      RelExpr.evalAssign k Φ (lineRelExprIncl k a b E) = 0) := by
  constructor
  · intro h a b E hE
    let eSub : lineIdentitySubmodule k a b := ⟨E, hE⟩
    have hrep := (lineIdentityBasis k a b).sum_repr eSub
    have hE_eq : E = ∑ i, (lineIdentityBasis k a b).repr eSub i • (lineIdentityBasis k a b i).1 := by
      have := congrArg Subtype.val hrep.symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
    rw [hE_eq, map_sum, map_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [map_smul, map_smul, h a b i, smul_zero]
  · intro h a b i
    exact h a b (lineIdentityBasis k a b i).1 (lineIdentityBasis k a b i).2

lemma RespectsPart1Identities.lineInternal_all {X Y : CRep k m₀} {Φ : ARelAssign k X Y}
    (hΦ : RespectsPart1Identities k Φ) {a b : Fin 13} (E : LineRelExpr k a b)
    (hE : lineEvalPoly k a b E = 0) :
    RelExpr.evalAssign k Φ (lineRelExprIncl k a b E) = 0 :=
  (respectsLineInternal_iff k Φ).mp (fun a b i ↦ hΦ (.lineInternal a b i)) a b E hE

end IdentityList

/-! ## Section 3: `HomOp` bimodule and the unpadded cost-≤-12 rewrite engine -/

section HomOpAndRewrite

variable (k : Type u) [Field k]

/-! ### Unpadded free word algebra and canonical slide reduction on `[0, 12]` -/

/-- Free `k`-vector space on unpadded composition-order tag words `List (Tag m₀)`. -/
abbrev FreeWordAlg : Type u := List (Tag m₀) →₀ k

/-- Delete all occurrences of `tagU` from a composition-order tag list. -/
noncomputable def stripU (l : List (Tag m₀)) : List (Tag m₀) :=
  l.filter (fun y ↦ decide (y ≠ tagU))

@[simp]
lemma stripU_nil : stripU [] = [] := rfl

lemma stripU_append (l₁ l₂ : List (Tag m₀)) : stripU (l₁ ++ l₂) = stripU l₁ ++ stripU l₂ :=
  List.filter_append l₁ l₂

lemma stripU_cons (a : Tag m₀) (l : List (Tag m₀)) :
    stripU (a :: l) = if a = tagU then stripU l else a :: stripU l := by
  unfold stripU
  by_cases h : a = tagU <;> simp [h]

lemma stripU_idem (l : List (Tag m₀)) : stripU (stripU l) = stripU l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : a = tagU <;> simp [stripU_cons, h, ih]

lemma stripU_length_le (l : List (Tag m₀)) : (stripU l).length ≤ l.length :=
  List.length_filter_le _ l

/-- Convert a chronological word `w : Fin len → Tag m₀` into a composition-order list
`[w (len - 1), ..., w 0]`. -/
def toCompList {len : ℕ} (w : Fin len → Tag m₀) : List (Tag m₀) :=
  List.ofFn (fun i : Fin len ↦ w ⟨len - 1 - i.val, by omega⟩)

/-- Strip `tagU` from a chronological word `w : Fin len → Tag m₀`. -/
noncomputable def unpadWord {len : ℕ} (w : Fin len → Tag m₀) : List (Tag m₀) :=
  stripU (toCompList w)

lemma unpadWord_length_le {len : ℕ} (w : Fin len → Tag m₀) : (unpadWord w).length ≤ len := by
  have h1 := stripU_length_le (toCompList w)
  simp only [toCompList, List.length_ofFn] at h1
  exact h1

lemma toCompList_padRightWord (len : ℕ) (l : List (Tag m₀)) (hl : l.length ≤ len) :
    toCompList (padRightWord m₀_pos len l) = l ++ List.replicate (len - l.length) tagU := by
  apply List.ext_getElem
  · simp [toCompList]; omega
  · intro i h1 h2
    simp only [toCompList, List.getElem_ofFn, padRightWord]
    have hidx : len - 1 - (len - 1 - i) = i := by
      simp only [toCompList, List.length_ofFn] at h1; omega
    rw [hidx]
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getElem_append_left hi]
    · push Not at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none,
        List.getElem_append_right hi, List.getElem_replicate]; rfl

lemma unpadWord_padRightWord (len : ℕ) (l : List (Tag m₀)) (hl : l.length ≤ len) :
    unpadWord (padRightWord m₀_pos len l) = stripU l := by
  unfold unpadWord
  rw [toCompList_padRightWord len l hl, stripU_append]
  have hrep : ∀ n : ℕ, stripU (List.replicate n tagU) = [] := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, stripU_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ih]
  rw [hrep, List.append_nil]

/-- Basis monomial of a composition-order list (with `tagU` stripped) in `FreeWordAlg k`. -/
noncomputable def FreeWordAlg.word (l : List (Tag m₀)) : FreeWordAlg k :=
  Finsupp.single (stripU l) 1

/-- Wrap a `FreeWordAlg k` element on the left by `wL` and on the right by `wR`. -/
noncomputable def FreeWordAlg.wrap (wL : List (Tag m₀)) (P : FreeWordAlg k) (wR : List (Tag m₀)) :
    FreeWordAlg k :=
  P.sum fun l c ↦ Finsupp.single (stripU (wL ++ l ++ wR)) c

@[simp]
lemma FreeWordAlg.wrap_zero (wL wR : List (Tag m₀)) :
    FreeWordAlg.wrap k wL 0 wR = 0 := by
  simp [FreeWordAlg.wrap]

lemma FreeWordAlg.wrap_add (wL wR : List (Tag m₀)) (P Q : FreeWordAlg k) :
    FreeWordAlg.wrap k wL (P + Q) wR =
      FreeWordAlg.wrap k wL P wR + FreeWordAlg.wrap k wL Q wR := by
  unfold FreeWordAlg.wrap
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [Finsupp.single_add])

lemma FreeWordAlg.wrap_sub (wL wR : List (Tag m₀)) (P Q : FreeWordAlg k) :
    FreeWordAlg.wrap k wL (P - Q) wR =
      FreeWordAlg.wrap k wL P wR - FreeWordAlg.wrap k wL Q wR := by
  have h := FreeWordAlg.wrap_add k wL wR (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma FreeWordAlg.wrap_smul (wL wR : List (Tag m₀)) (c : k) (P : FreeWordAlg k) :
    FreeWordAlg.wrap k wL (c • P) wR = c • FreeWordAlg.wrap k wL P wR := by
  unfold FreeWordAlg.wrap
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [Finsupp.smul_single]

lemma FreeWordAlg.wrap_sum {ι : Type*} (s : Finset ι) (wL wR : List (Tag m₀))
    (f : ι → FreeWordAlg k) :
    FreeWordAlg.wrap k wL (∑ i ∈ s, f i) wR = ∑ i ∈ s, FreeWordAlg.wrap k wL (f i) wR := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, FreeWordAlg.wrap_add, ih, Finset.sum_insert ha]

@[simp]
lemma FreeWordAlg.wrap_word (wL l wR : List (Tag m₀)) :
    FreeWordAlg.wrap k wL (FreeWordAlg.word k l) wR = FreeWordAlg.word k (wL ++ l ++ wR) := by
  unfold FreeWordAlg.wrap FreeWordAlg.word
  rw [Finsupp.sum_single_index (by simp)]
  congr 1
  rw [stripU_append, stripU_append, stripU_idem, ← stripU_append, ← stripU_append]

/-- Unpadded polynomial of a `WordLaw len m₀` in `FreeWordAlg k`. -/
noncomputable def wordLawUnpad {len : ℕ} (L : WordLaw len m₀) : FreeWordAlg k :=
  ∑ w : Fin len → Tag m₀, (L w).toField k • Finsupp.single (unpadWord w) 1

lemma wordLawUnpad_sub {len : ℕ} {w₁ w₂ : Fin len → Tag m₀} (hne : w₁ ≠ w₂) :
    wordLawUnpad k (WordLaw.sub w₁ w₂) =
      Finsupp.single (unpadWord w₁) 1 - Finsupp.single (unpadWord w₂) 1 := by
  unfold wordLawUnpad
  have hsub : ∀ w : Fin len → Tag m₀,
      (WordLaw.sub w₁ w₂ w).toField k • Finsupp.single (unpadWord w) (1 : k) =
        (if w = w₁ then Finsupp.single (unpadWord w₁) (1 : k) else 0) -
        (if w = w₂ then Finsupp.single (unpadWord w₂) (1 : k) else 0) := fun w ↦ by
    unfold WordLaw.sub
    by_cases h1 : w = w₁
    · subst h1; simp [hne, SignedCoeff.toField]
    · by_cases h2 : w = w₂
      · subst h2; simp [h1, SignedCoeff.toField]
      · simp [h1, h2, SignedCoeff.toField]
  simp only [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma wordLawUnpad_singlePos {len : ℕ} (w₀ : Fin len → Tag m₀) :
    wordLawUnpad k (WordLaw.singlePos w₀) = Finsupp.single (unpadWord w₀) 1 := by
  unfold wordLawUnpad
  rw [Finset.sum_eq_single w₀]
  · simp [WordLaw.singlePos, SignedCoeff.toField]
  · intro w _ hw; simp [WordLaw.singlePos, hw, SignedCoeff.toField]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Full line word path on `[0, 12]` with explicit endpoints `.line 0` and `.line 12`. -/
noncomputable def fullLineWordPath (w : Fin 12 → Tag m₀) :
    CPath m₀ (.line ⟨0, by decide⟩) (.line ⟨12, by decide⟩) :=
  StepInterval.wordPathAux 0 12 (by decide) w

/-- Canonical 12-letter chronological word obtained from `w` by sliding all `tagU`s to the bottom. -/
noncomputable def canonWord12 (w : Fin 12 → Tag m₀) : Fin 12 → Tag m₀ :=
  padRightWord m₀_pos 12 (unpadWord w)

/-- Predicate that a `LineRelExpr` on `[0, 12]` is supported solely on slide relations. -/
def IsSlideOnly (E : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩) : Prop :=
  ∀ t ∈ E.support, ∃ (I : ShortInterval) (y : Tag m₀), t.1.1 = Sum.inl (.shortLine I (Sum.inl (.slide y)))

lemma IsSlideOnly.zero : IsSlideOnly k (0 : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩) := by
  intro t ht; simp at ht

lemma IsSlideOnly.add {E₁ E₂ : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩}
    (h₁ : IsSlideOnly k E₁) (h₂ : IsSlideOnly k E₂) : IsSlideOnly k (E₁ + E₂) := by
  intro t ht
  rcases Finset.mem_union.mp (Finsupp.support_add ht) with h | h
  · exact h₁ t h
  · exact h₂ t h

/-- Inversion count of a 12-letter chronological word: pairs `i < j` with `w i ≠ tagU` and `w j = tagU`. -/
noncomputable def invCount12 (w : Fin 12 → Tag m₀) : ℕ :=
  (Finset.univ.filter (fun p : Fin 12 × Fin 12 ↦ p.1 < p.2 ∧ w p.1 ≠ tagU ∧ w p.2 = tagU)).card

/-- Splitting `fullLine.wordPath w` around any subinterval `[s, s + len] ⊆ [0, 12]`. -/
lemma fullLine_wordPath_split (s len : ℕ) (hpos : 0 < len) (hb : s + len ≤ 12)
    (w : Fin 12 → Tag m₀) :
    let J : StepInterval := ⟨⟨s, by omega⟩, len, hpos, hb⟩
    let pR : CPath m₀ (.line ⟨0, by decide⟩) J.src :=
      CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add s)))
        (StepInterval.wordPathAux 0 s (by omega) (fun i ↦ w ⟨i.val, by omega⟩))
    let wMid : Fin len → Tag m₀ := fun i ↦ w ⟨s + i.val, by omega⟩
    let pL : CPath m₀ J.tgt (.line ⟨12, by decide⟩) :=
      CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + len + (12 - (s + len)) = 12 by omega)))
        (StepInterval.wordPathAux (s + len) (12 - (s + len)) (by omega)
          (fun i ↦ w ⟨s + len + i.val, by omega⟩))
    fullLineWordPath w = pL.comp ((J.wordPath wMid).comp pR) := by
  intro J pR wMid pL
  have hcomp : ∀ (a l₁ l₂ : ℕ) (h12 : a + (l₁ + l₂) ≤ 12) (f : Fin (l₁ + l₂) → Tag m₀),
      StepInterval.wordPathAux a (l₁ + l₂) h12 f =
        (CPath.castTgt (congrArg Vertex.line (Fin.ext (show a + l₁ + l₂ = a + (l₁ + l₂) by omega)))
          (StepInterval.wordPathAux (a + l₁) l₂ (by omega)
            (fun i ↦ f ⟨l₁ + i.val, by omega⟩))).comp
          (StepInterval.wordPathAux a l₁ (by omega) (fun i ↦ f ⟨i.val, by omega⟩)) := by
    intro a l₁ l₂
    induction l₂ with
    | zero =>
      intro h12 f
      simp [StepInterval.wordPathAux, CPath.castTgt]
    | succ l₂' ih =>
      intro h12 f
      have hstep : ∀ (m : ℕ) (hm : m = l₁ + l₂') (h1 : a + (m + 1) ≤ 12) (g : Fin (m + 1) → Tag m₀),
          StepInterval.wordPathAux a (m + 1) h1 g =
            (CPath.castTgt (congrArg Vertex.line (Fin.ext (show a + l₁ + (l₂' + 1) = a + (m + 1) by omega)))
              (StepInterval.wordPathAux (a + l₁) (l₂' + 1) (by omega)
                (fun i ↦ g ⟨l₁ + i.val, by omega⟩))).comp
              (StepInterval.wordPathAux a l₁ (by omega) (fun i ↦ g ⟨i.val, by omega⟩)) := by
        rintro _ rfl h1 g
        conv_lhs => rw [StepInterval.wordPathAux]
        rw [ih (by omega)]
        have hcons :
            CPath.castTgt (congrArg Vertex.line (Fin.ext (show a + l₁ + (l₂' + 1) = a + (l₁ + l₂' + 1) by omega)))
              (StepInterval.wordPathAux (a + l₁) (l₂' + 1) (by omega)
                (fun i ↦ g ⟨l₁ + i.val, by omega⟩)) =
            CPath.cons (.step ⟨a + (l₁ + l₂'), by omega⟩ (g ⟨l₁ + l₂', by omega⟩) rfl rfl)
              (CPath.castTgt (congrArg Vertex.line (Fin.ext (show a + l₁ + l₂' = a + (l₁ + l₂') by omega)))
                (StepInterval.wordPathAux (a + l₁) l₂' (by omega)
                  (fun i ↦ g ⟨l₁ + i.val, by omega⟩))) := by
          have hgen : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (ha1 : n₁ < 12) (ha2 : n₂ < 12)
              (p : CPath m₀ (.line ⟨a + l₁, by omega⟩) (.line ⟨n₁, by omega⟩)) (y : Tag m₀),
              CPath.castTgt (congrArg Vertex.line (Fin.ext (show n₁ + 1 = n₂ + 1 by omega)))
                (CPath.cons (.step ⟨n₁, ha1⟩ y rfl rfl) p) =
              CPath.cons (.step ⟨n₂, ha2⟩ y rfl rfl)
                (CPath.castTgt (congrArg Vertex.line (Fin.ext h)) p) := by
            rintro n₁ _ rfl ha1 _ p y; rfl
          exact hgen (a + l₁ + l₂') (a + (l₁ + l₂')) (by omega) (by omega) (by omega) _ _
        rw [hcons, CPath.comp]
        rfl
      exact hstep (l₁ + l₂') rfl h12 f
  have h1 := hcomp 0 (s + len) (12 - (s + len)) (by omega) (fun i ↦ w ⟨i.val, by omega⟩)
  have h2 := hcomp 0 s len (by omega) (fun i ↦ w ⟨i.val, by omega⟩)
  have hcast : ∀ (n : ℕ) (hn : n = 12) (hbn : 0 + n ≤ 12) (f : Fin n → Tag m₀),
      (∀ i : Fin n, f i = w ⟨i.val, by omega⟩) →
      CPath.castTgt (congrArg Vertex.line (Fin.ext (show 0 + n = 12 by omega)))
        (StepInterval.wordPathAux 0 n hbn f) = fullLineWordPath w := by
    rintro _ rfl hbn f hf
    have hfeq : f = w := funext fun i ↦ hf i
    subst hfeq; rfl
  have hL := hcast (s + len + (12 - (s + len))) (by omega) (by omega) (fun i ↦ w ⟨i.val, by omega⟩) (fun _ ↦ rfl)
  rw [← hL, h1]
  have hcast_comp : ∀ {u₁ v₁ w₁ w₂ : Vertex} (hw : w₁ = w₂) (q : CPath m₀ v₁ w₁) (p : CPath m₀ u₁ v₁),
      CPath.castTgt hw (q.comp p) = (CPath.castTgt hw q).comp p := by
    rintro _ _ _ _ rfl _ _; rfl
  rw [hcast_comp, h2]
  have hclean : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha : a₁ = a₂) (hb₁ : b₁ = b₂)
      (ha1 : a₁ < 13) (ha2 : a₂ < 13) (hb1 : b₁ < 13) (hb2 : b₂ < 13)
      (ha_eq1 : a₁ + (12 - (s + len)) = 12) (ha_eq2 : a₂ + (12 - (s + len)) = 12)
      (hb_eq1 : b₁ + len = a₁) (hb_eq2 : b₂ + len = a₂)
      (hL₁ : a₁ + (12 - (s + len)) ≤ 12) (hL₂ : a₂ + (12 - (s + len)) ≤ 12)
      (hM₁ : b₁ + len ≤ 12) (hM₂ : b₂ + len ≤ 12)
      (q : CPath m₀ (.line ⟨0, by decide⟩) (.line ⟨b₁, hb1⟩))
      (fL : Fin (12 - (s + len)) → Tag m₀) (fM : Fin len → Tag m₀),
      (CPath.castTgt (congrArg Vertex.line (Fin.ext (b := (⟨12, by decide⟩ : Fin 13)) ha_eq1))
        (StepInterval.wordPathAux a₁ (12 - (s + len)) hL₁ fL)).comp
        ((CPath.castTgt (congrArg Vertex.line (Fin.ext (b := (⟨a₁, ha1⟩ : Fin 13)) hb_eq1))
          (StepInterval.wordPathAux b₁ len hM₁ fM)).comp q) =
      (CPath.castTgt (congrArg Vertex.line (Fin.ext (b := (⟨12, by decide⟩ : Fin 13)) ha_eq2))
        (StepInterval.wordPathAux a₂ (12 - (s + len)) hL₂ fL)).comp
        ((CPath.castTgt (congrArg Vertex.line (Fin.ext (b := (⟨a₂, ha2⟩ : Fin 13)) hb_eq2))
          (StepInterval.wordPathAux b₂ len hM₂ fM)).comp
          (CPath.castTgt (congrArg Vertex.line (Fin.ext (b := (⟨b₂, hb2⟩ : Fin 13)) hb₁)) q)) := by
    rintro a₁ _ b₁ _ rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ q fL fM; rfl
  have hcc : ∀ {u₁ v₁ w₁ w₂ : Vertex} (h1 : v₁ = w₁) (h2 : w₁ = w₂) (q : CPath m₀ u₁ v₁),
      CPath.castTgt h2 (CPath.castTgt h1 q) = CPath.castTgt (h1.trans h2) q := by
    rintro _ _ _ _ rfl rfl _; rfl
  rw [hcc]
  exact hclean (0 + (s + len)) (s + len) (0 + s) s (Nat.zero_add _) (Nat.zero_add _)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (StepInterval.wordPathAux 0 s (by omega) (fun i ↦ w ⟨i.val, by omega⟩))
    (fun i ↦ w ⟨s + len + i.val, by omega⟩) wMid

/-- Every 12-letter word on `[0, 12]` equals its canonical `tagU`-at-bottom form modulo
slide relations in `LineRelExpr k 0 12`. -/
lemma exists_slide_to_canonical (w : Fin 12 → Tag m₀) :
    ∃ E : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩,
      IsSlideOnly k E ∧
      lineEvalPoly k ⟨0, by decide⟩ ⟨12, by decide⟩ E =
        PathPoly.ofPath (fullLineWordPath w) -
          PathPoly.ofPath (fullLineWordPath (canonWord12 w)) := by
  -- Strong induction on `n = invCount12 w`
  suffices ∀ (n : ℕ) (w : Fin 12 → Tag m₀), invCount12 w ≤ n →
      ∃ E : LineRelExpr k ⟨0, _⟩ ⟨12, _⟩,
        IsSlideOnly k E ∧
        lineEvalPoly k ⟨0, _⟩ ⟨12, _⟩ E =
          PathPoly.ofPath (fullLineWordPath w) -
            PathPoly.ofPath (fullLineWordPath (canonWord12 w)) from
    this (invCount12 w) w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hinv
    have hno : ∀ i j : Fin 12, i < j → w i ≠ tagU → w j ≠ tagU := by
      intro i j hij hi hj
      have hmem : (i, j) ∈ Finset.univ.filter
          (fun p : Fin 12 × Fin 12 ↦ p.1 < p.2 ∧ w p.1 ≠ tagU ∧ w p.2 = tagU) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hi, hj⟩
      have hpos : 0 < invCount12 w := Finset.card_pos.mpr ⟨(i, j), hmem⟩
      omega
    -- All non-tagU entries lie in a top suffix, so `w = canonWord12 w`!
    have hcanon : w = canonWord12 w := by
      -- Prove by showing `toCompList w = unpadWord w ++ replicate (12 - (unpadWord w).length) tagU`
      have hcomp : toCompList w = unpadWord w ++ List.replicate (12 - (unpadWord w).length) tagU := by
        have hlist : ∀ (l : List (Tag m₀)),
            (∀ a b : ℕ, (ha : a < l.length) → (hb : b < l.length) → a < b → l[a] = tagU → l[b] = tagU) →
            l = stripU l ++ List.replicate (l.length - (stripU l).length) tagU := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x rest ih =>
            intro hord
            by_cases hx : x = tagU
            · subst hx
              have hall : ∀ y ∈ rest, y = tagU := by
                intro y hy
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
                exact hord 0 (idx + 1) (by simp) (by simp; omega) (by omega) rfl
              have hrest_eq : rest = List.replicate rest.length tagU :=
                List.eq_replicate_iff.mpr ⟨rfl, hall⟩
              have hstrip_rest : stripU rest = [] := by
                rw [hrest_eq]
                clear hord hall hrest_eq
                induction rest.length with
                | zero => rfl
                | succ m ihm =>
                  rw [List.replicate_succ, stripU_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ihm]
              rw [stripU_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hstrip_rest,
                List.nil_append, List.length_cons, List.length_nil, Nat.sub_zero,
                List.replicate_succ]
              exact congrArg (tagU :: ·) hrest_eq
            · rw [stripU_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
              have hrest : rest = stripU rest ++ List.replicate (rest.length - (stripU rest).length) tagU :=
                ih fun a b ha hb hab hta ↦
                  hord (a + 1) (b + 1) (by simp; omega) (by simp; omega) (by omega) hta
              simp only [List.length_cons, Nat.add_sub_add_right, List.cons_append]
              exact congrArg (x :: ·) hrest
        have hord : ∀ a b : ℕ, (ha : a < (toCompList w).length) → (hb : b < (toCompList w).length) →
            a < b → (toCompList w)[a] = tagU → (toCompList w)[b] = tagU := by
          intro a b ha hb hab hta
          simp only [toCompList, List.length_ofFn] at ha hb
          simp only [toCompList, List.getElem_ofFn] at hta ⊢
          by_contra hnb
          exact hno ⟨11 - b, by omega⟩ ⟨11 - a, by omega⟩ (by show 11 - b < 11 - a; omega) hnb hta
        have h1 := hlist (toCompList w) hord
        have hlen : (toCompList w).length = 12 := by simp [toCompList]
        rw [hlen] at h1
        exact h1
      funext i
      have hi : 11 - i.val < 12 := by omega
      have hget := congrArg (fun l : List (Tag m₀) ↦ l.getD (11 - i.val) tagU) hcomp
      have hL : (toCompList w).getD (11 - i.val) tagU = w i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [toCompList]; omega),
          Option.getD_some]
        simp only [toCompList, List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp only; omega
      have hR : (unpadWord w ++ List.replicate (12 - (unpadWord w).length) tagU).getD (11 - i.val) tagU =
          canonWord12 w i := by
        rw [← toCompList_padRightWord 12 (unpadWord w) (unpadWord_length_le w)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [toCompList]; omega),
          Option.getD_some]
        simp only [toCompList, List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp only; omega
      rw [← hL, ← hR, hget]
    exact ⟨0, IsSlideOnly.zero k, by rw [map_zero, ← hcanon, sub_self]⟩
  | succ n ih =>
    intro w hinv
    by_cases h0 : invCount12 w = 0
    · exact ih w (by omega)
    · -- Find an adjacent inversion: `a : Fin 11` with `w a.castSucc ≠ tagU` and `w a.succ = tagU`
      have hex_adj : ∃ a : Fin 11, w a.castSucc ≠ tagU ∧ w a.succ = tagU := by
        by_contra hno
        push Not at hno
        have hall : ∀ (d : ℕ) (i : Fin 12) (hd : i.val + d < 12),
            w i ≠ tagU → w ⟨i.val + d, hd⟩ ≠ tagU := by
          intro d
          induction d with
          | zero => intro i _ hi; exact hi
          | succ d' ihd =>
            intro i hd hi
            have hprev := ihd i (by omega) hi
            exact hno ⟨i.val + d', by omega⟩ hprev
        have hpos : 0 < invCount12 w := by omega
        obtain ⟨⟨i, j⟩, hmem⟩ := Finset.card_pos.mp hpos
        rcases (Finset.mem_filter.mp hmem).2 with ⟨hij, hi, hj⟩
        have hij_val : i.val < j.val := hij
        have hne := hall (j.val - i.val) i (by omega) hi
        have hjeq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 12) = j := Fin.ext (by dsimp only; omega)
        rw [hjeq] at hne
        exact hne hj
      obtain ⟨a, ha_ne, ha_u⟩ := hex_adj
      -- Swap `a.castSucc` and `a.succ` in `w`
      let w' : Fin 12 → Tag m₀ :=
        fun i ↦ if i = a.castSucc then tagU else if i = a.succ then w a.castSucc else w i
      have hw'_unpad : unpadWord w' = unpadWord w := by
        have hcomp_eq : ∀ (f : Fin 12 → Tag m₀),
            unpadWord f = stripU (List.ofFn (fun i : Fin 12 ↦ f ⟨11 - i.val, by omega⟩)) := fun _ ↦ rfl
        -- Compare lists elementwise except at the two adjacent indices `10 - a` and `11 - a`
        let k0 : ℕ := 10 - a.val
        have hk0 : k0 + 2 ≤ 12 := by omega
        have hsplit : ∀ (f : Fin 12 → Tag m₀),
            toCompList f =
              (toCompList f).take k0 ++ [f a.succ, f a.castSucc] ++ (toCompList f).drop (k0 + 2) := by
          intro f
          apply List.ext_getElem
          · simp [toCompList]; omega
          · intro idx h1 h2
            simp only [toCompList, List.length_ofFn] at h1
            by_cases hlt : idx < k0
            · rw [List.getElem_append_left (by simp [toCompList]; omega),
                List.getElem_append_left (by simp [toCompList]; omega), List.getElem_take]
            · by_cases hlt2 : idx < k0 + 2
              · rw [List.getElem_append_left (by simp [toCompList]; omega),
                  List.getElem_append_right (by simp [toCompList]; omega)]
                have hlen_t : ((toCompList f).take k0).length = k0 := by simp [toCompList]; omega
                by_cases heq0 : idx = k0
                · subst heq0
                  have h0' : k0 - ((toCompList f).take k0).length = 0 := by omega
                  simp only [h0', List.getElem_cons_zero]
                  simp only [toCompList, List.getElem_ofFn]
                  congr 1; apply Fin.ext; show 11 - (10 - a.val) = a.val + 1; omega
                · have h1' : idx - ((toCompList f).take k0).length = 1 := by omega
                  simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]
                  simp only [toCompList, List.getElem_ofFn]
                  congr 1; apply Fin.ext; show 11 - idx = a.val; omega
              · rw [List.getElem_append_right (by simp [toCompList]; omega)]
                have hlen_l : ((toCompList f).take k0 ++ [f a.succ, f a.castSucc]).length = k0 + 2 := by
                  simp [toCompList]; omega
                rw [List.getElem_drop]
                congr 1; omega
        have htake : (toCompList w').take k0 = (toCompList w).take k0 := by
          apply List.ext_getElem
          · simp [toCompList]
          · intro idx h1 h2
            simp only [List.length_take, toCompList, List.length_ofFn, lt_min_iff] at h1
            simp only [List.getElem_take, toCompList, List.getElem_ofFn, w']
            have hne1 : (⟨11 - idx, by omega⟩ : Fin 12) ≠ a.castSucc := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hne2 : (⟨11 - idx, by omega⟩ : Fin 12) ≠ a.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [hne1, hne2]
        have hdrop : (toCompList w').drop (k0 + 2) = (toCompList w).drop (k0 + 2) := by
          apply List.ext_getElem
          · simp [toCompList]
          · intro idx h1 h2
            simp only [List.length_drop, toCompList, List.length_ofFn] at h1
            simp only [List.getElem_drop, toCompList, List.getElem_ofFn, w']
            have hne1 : (⟨11 - (k0 + 2 + idx), by omega⟩ : Fin 12) ≠ a.castSucc := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hne2 : (⟨11 - (k0 + 2 + idx), by omega⟩ : Fin 12) ≠ a.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [hne1, hne2]
        have hw'_mid : [w' a.succ, w' a.castSucc] = [w a.castSucc, tagU] := by
          have hne : a.succ ≠ a.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
          simp [w', hne]
        have hw_mid : [w a.succ, w a.castSucc] = [tagU, w a.castSucc] := by rw [ha_u]
        unfold unpadWord
        rw [hsplit w', hsplit w, htake, hdrop, hw'_mid, hw_mid,
          stripU_append, stripU_append, stripU_append, stripU_append]
        have hmid_strip : stripU [w a.castSucc, tagU] = stripU [tagU, w a.castSucc] := by
          simp [stripU_cons, ha_ne]
        rw [hmid_strip]
      -- Show `invCount12 w' < invCount12 w` via bijection on inversions minus `(a.castSucc, a.succ)`
      have hinv_lt : invCount12 w' < invCount12 w := by
        let S := Finset.univ.filter (fun p : Fin 12 × Fin 12 ↦ p.1 < p.2 ∧ w p.1 ≠ tagU ∧ w p.2 = tagU)
        let S' := Finset.univ.filter (fun p : Fin 12 × Fin 12 ↦ p.1 < p.2 ∧ w' p.1 ≠ tagU ∧ w' p.2 = tagU)
        let swap : Fin 12 → Fin 12 := fun i ↦ if i = a.castSucc then a.succ else if i = a.succ then a.castSucc else i
        have hswap_invol : ∀ i, swap (swap i) = i := fun i ↦ by
          by_cases h1 : i = a.castSucc
          · subst h1; have hne : a.succ ≠ a.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
            simp [swap, hne]
          · by_cases h2 : i = a.succ
            · subst h2; simp [swap]
            · simp [swap, h1, h2]
        have hne_a : a.succ ≠ a.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
        have hw'_swap : ∀ i, w' i = w (swap i) := fun i ↦ by
          by_cases h1 : i = a.castSucc
          · subst h1; simp [w', swap, ha_u]
          · by_cases h2 : i = a.succ
            · subst h2; simp [w', swap, hne_a]
            · simp [w', swap, h1, h2]
        have hmem_pair : (a.castSucc, a.succ) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show a.val < a.val + 1; omega, ha_ne, ha_u⟩
        have hcard_le : S'.card ≤ (S.erase (a.castSucc, a.succ)).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ (swap p.1, swap p.2)) ?_ ?_
          · intro ⟨i, j⟩ hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨hij, hi', hj'⟩
            dsimp only at hij hi' hj'
            rw [hw'_swap] at hi' hj'
            have hne_swap : (swap i, swap j) ≠ (a.castSucc, a.succ) := by
              intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
              have hi_eq : i = a.succ := by rw [← hswap_invol i, h1]; simp [swap]
              have hj_eq : j = a.castSucc := by rw [← hswap_invol j, h2]; simp [swap, hne_a]
              have hlt : a.succ < a.castSucc := hi_eq ▸ hj_eq ▸ hij
              have : a.val + 1 < a.val := hlt; omega
            refine Finset.mem_erase.mpr ⟨hne_swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hi', hj'⟩⟩
            by_cases h1 : i = a.castSucc
            · subst h1; simp only [swap, ↓reduceIte] at hi'; exact absurd ha_u hi'
            · by_cases h2 : j = a.succ
              · subst h2; simp only [swap, hne_a, ↓reduceIte] at hj'; exact absurd hj' ha_ne
              · by_cases h1' : i = a.succ
                · subst h1'
                  have hj_gt : a.val + 1 < j.val := hij
                  have hne_j1 : j ≠ a.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
                  simp only [swap, h1, h2, hne_j1, ↓reduceIte]
                  show a.val < j.val; omega
                · by_cases h2' : j = a.castSucc
                  · subst h2'
                    have hi_lt : i.val < a.val := hij
                    simp only [swap, h1, h1', ↓reduceIte]
                    show i.val < a.val + 1; omega
                  · simp only [swap, h1, h1', h2, h2', ↓reduceIte]; exact hij
          · intro p₁ _ p₂ _ heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact Prod.ext (by rw [← hswap_invol p₁.1, h1, hswap_invol])
              (by rw [← hswap_invol p₁.2, h2, hswap_invol])
        have hlt_erase : (S.erase (a.castSucc, a.succ)).card < S.card :=
          Finset.card_erase_lt_of_mem hmem_pair
        exact lt_of_le_of_lt hcard_le hlt_erase
      -- Build the single slide term relating `w` and `w'`
      let I : ShortInterval := ⟨⟨a.castSucc, 2, by decide, by show a.val + 2 ≤ 12; omega⟩, rfl⟩
      let pR : CPath m₀ (.line ⟨0, by decide⟩) I.1.src :=
        CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add a.val)))
          (StepInterval.wordPathAux 0 a.val (by omega) (fun i ↦ w ⟨i.val, by omega⟩))
      let pL : CPath m₀ I.1.tgt (.line ⟨12, by decide⟩) :=
        CPath.castTgt (congrArg Vertex.line (Fin.ext (show a.val + 2 + (12 - (a.val + 2)) = 12 by omega)))
          (StepInterval.wordPathAux (a.val + 2) (12 - (a.val + 2)) (by omega)
            (fun i ↦ w ⟨a.val + 2 + i.val, by omega⟩))
      let tSlide : LineRelTerm ⟨0, by decide⟩ ⟨12, by decide⟩ :=
        ⟨⟨Sum.inl (.shortLine I (Sum.inl (.slide (w a.castSucc)))), pL, pR⟩, rfl⟩
      let E1 : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩ := Finsupp.single tSlide (-1 : k)
      have hE1_slide : IsSlideOnly k E1 := by
        intro t ht
        have hteq : t = tSlide := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
        subst hteq
        exact ⟨I, w a.castSucc, rfl⟩
      have hE1_poly : lineEvalPoly k ⟨0, _⟩ ⟨12, _⟩ E1 =
          PathPoly.ofPath (fullLineWordPath w) - PathPoly.ofPath (fullLineWordPath w') := by
        have hspl_w := fullLine_wordPath_split a.val 2 (by decide) (by omega) w
        have hspl_w' := fullLine_wordPath_split a.val 2 (by decide) (by omega) w'
        have hpR_eq : CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add a.val)))
            (StepInterval.wordPathAux 0 a.val (by omega) (fun i ↦ w' ⟨i.val, by omega⟩)) = pR := by
          congr 2; funext i
          have hne1 : (⟨i.val, by omega⟩ : Fin 12) ≠ a.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          have hne2 : (⟨i.val, by omega⟩ : Fin 12) ≠ a.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          simp [w', hne1, hne2]
        have hpL_eq : CPath.castTgt (congrArg Vertex.line (Fin.ext (show a.val + 2 + (12 - (a.val + 2)) = 12 by omega)))
            (StepInterval.wordPathAux (a.val + 2) (12 - (a.val + 2)) (by omega)
              (fun i ↦ w' ⟨a.val + 2 + i.val, by omega⟩)) = pL := by
          congr 2; funext i
          have hne1 : (⟨a.val + 2 + i.val, by omega⟩ : Fin 12) ≠ a.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          have hne2 : (⟨a.val + 2 + i.val, by omega⟩ : Fin 12) ≠ a.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          simp [w', hne1, hne2]
        have hmid_w : (fun i : Fin 2 ↦ w ⟨a.val + i.val, by omega⟩) = word2 tagU (w a.castSucc) := by
          funext i; fin_cases i
          · change w ⟨a.val + 0, by omega⟩ = word2 tagU (w a.castSucc) ⟨0, by decide⟩
            rw [word2_apply_0]; congr 1
          · change w ⟨a.val + 1, by omega⟩ = word2 tagU (w a.castSucc) ⟨1, by decide⟩
            rw [word2_apply_1]; exact ha_u
        have hmid_w' : (fun i : Fin 2 ↦ w' ⟨a.val + i.val, by omega⟩) = word2 (w a.castSucc) tagU := by
          funext i; fin_cases i
          · change w' ⟨a.val + 0, by omega⟩ = word2 (w a.castSucc) tagU ⟨0, by decide⟩
            rw [word2_apply_0]
            have heq : (⟨a.val + 0, by omega⟩ : Fin 12) = a.castSucc := Fin.ext (Nat.add_zero _)
            rw [heq]; simp [w']
          · change w' ⟨a.val + 1, by omega⟩ = word2 (w a.castSucc) tagU ⟨1, by decide⟩
            rw [word2_apply_1]
            have heq : (⟨a.val + 1, by omega⟩ : Fin 12) = a.succ := rfl
            have hne : a.succ ≠ a.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
            rw [heq]; simp [w', hne]
        change RelExpr.evalPoly k (lineRelExprIncl k ⟨0, _⟩ ⟨12, _⟩ (Finsupp.single tSlide (-1 : k))) = _
        have hincl : lineRelExprIncl k ⟨0, _⟩ ⟨12, _⟩ (Finsupp.single tSlide (-1 : k)) =
            (-1 : k) • RelExpr.single k (Sum.inl (.shortLine I (Sum.inl (.slide (w a.castSucc))))) pL pR := by
          rw [lineRelExprIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, RelExpr.single,
            Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hincl, map_smul, RelExpr.evalPoly_single]
        dsimp only [aRelPoly, structRelPoly, evalWordLawPoly, shortLawWord, shortLawM2Word]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_ne), WordLaw.eval_sub (word2_ne_of_left ha_ne),
          PathPoly.sub_comp, PathPoly.comp_sub,
          PathPoly.ofPath_comp, PathPoly.ofPath_comp, PathPoly.ofPath_comp, PathPoly.ofPath_comp,
          neg_one_smul, neg_sub]
        have hw_path : fullLineWordPath w = pL.comp ((I.1.wordPath (word2 tagU (w a.castSucc))).comp pR) := by
          rw [hspl_w]
          exact congrArg (pL.comp ·) (congrArg (·.comp pR) (congrArg I.1.wordPath hmid_w))
        have hw'_path : fullLineWordPath w' = pL.comp ((I.1.wordPath (word2 (w a.castSucc) tagU)).comp pR) := by
          rw [hspl_w']
          exact congr (congrArg CPath.comp hpL_eq)
            (congr (congrArg CPath.comp (congrArg I.1.wordPath hmid_w')) hpR_eq)
        rw [hw_path, hw'_path]
      obtain ⟨E2, hE2_slide, hE2_poly⟩ := ih w' (by omega)
      refine ⟨E1 + E2, IsSlideOnly.add k hE1_slide hE2_slide, ?_⟩
      rw [map_add, hE1_poly, hE2_poly]
      have hcan : canonWord12 w' = canonWord12 w := by unfold canonWord12; rw [hw'_unpad]
      rw [hcan]; abel

/-! ### Pre-clean assignments, placement independence, and `HasVal` -/

/-- A relation assignment `Φ` on `(F X, F Y)` is pre-line-clean if it respects all Part 1
identities, vanishes on all short line laws, and has zero extra blocks on all line relations. -/
structure IsPreLineClean (X Y : ARep k)
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep) : Prop where
  respects : RespectsPart1Identities k Φ
  short_zero : ∀ (I : ShortInterval) (s : ShortLawSlot b₀ m₀), Φ (Sum.inl (.shortLine I s)) = 0
  line_no_extra : ∀ (r : LineRelIdx),
    ∃ M : HomOp k X.X Y.X,
      Φ r.toARel = r.toARel_src.symm ▸ r.toARel_tgt.symm ▸
        HomOp.embedLine r.interval.start.castSucc
          ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩ M

/-- Extract the common `HomOp` block of a long law on a given `LongInterval`. -/
noncomputable def longOpAt {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (I : LongInterval) : LongLawSlot b₀ m₀ → HomOp k X.X Y.X
  | Sum.inl s => HomOp.extractLine I.1.start.castSucc
      ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩ (Φ (Sum.inl (.longLineStruct I s)))
  | Sum.inr s => HomOp.extractLine I.1.start.castSucc
      ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩ (Φ (Sum.inr (.longLineTest I s)))

/-- Placement-independent common `HomOp` block of a long law (evaluated at `defaultLongInterval`). -/
noncomputable def longOp {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (s : LongLawSlot b₀ m₀) : HomOp k X.X Y.X :=
  longOpAt k Φ defaultLongInterval s

lemma embedLine_longOpAt {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ) (I : LongInterval) (s : LongLawSlot b₀ m₀) :
    HomOp.embedLine I.1.start.castSucc
      ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩ (longOpAt k Φ I s) =
      match s with
      | Sum.inl s' => Φ (Sum.inl (.longLineStruct I s'))
      | Sum.inr s' => Φ (Sum.inr (.longLineTest I s')) := by
  cases s with
  | inl s' =>
    obtain ⟨M, hM⟩ := hΦ.line_no_extra (.longStruct I s')
    dsimp only [LineRelIdx.toARel, LineRelIdx.interval, longOpAt] at hM ⊢
    rw [hM, HomOp.extractLine_embedLine]
  | inr s' =>
    obtain ⟨M, hM⟩ := hΦ.line_no_extra (.longTest I s')
    dsimp only [LineRelIdx.toARel, LineRelIdx.interval, longOpAt] at hM ⊢
    rw [hM, HomOp.extractLine_embedLine]

/-- Evaluate a composition-order list of tags as an `EndOp k X.X` on `X : CRep k m₀`. -/
noncomputable def evalTagList (X : CRep k m₀) (l : List (Tag m₀)) : EndOp k X.X :=
  (l.map (fun y ↦ X.evalCommonOp (substTagOp k y))).prod

@[simp]
lemma evalTagList_nil (X : CRep k m₀) : evalTagList k X [] = 1 := rfl

@[simp]
lemma evalTagList_cons (X : CRep k m₀) (a : Tag m₀) (l : List (Tag m₀)) :
    evalTagList k X (a :: l) = X.evalCommonOp (substTagOp k a) * evalTagList k X l := rfl

lemma evalTagList_append (X : CRep k m₀) (l₁ l₂ : List (Tag m₀)) :
    evalTagList k X (l₁ ++ l₂) = evalTagList k X l₁ * evalTagList k X l₂ := by
  simp [evalTagList, List.map_append, List.prod_append]

lemma evalTagList_tagU (X : CRep k m₀) :
    X.evalCommonOp (substTagOp k tagU) = 1 := by
  rw [substTagOp_tagU, map_one]

@[simp]
lemma evalTagList_stripU (X : CRep k m₀) (l : List (Tag m₀)) :
    evalTagList k X (stripU l) = evalTagList k X l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : a = tagU
    · subst h; rw [stripU_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ih, evalTagList_cons, evalTagList_tagU, one_mul]
    · rw [stripU_cons, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), evalTagList_cons, evalTagList_cons, ih]

lemma F_obj_evalPath_wordPathAux (X : ARep k) (s len : ℕ) (hb : s + len ≤ 12) (hpos : 0 < len)
    (w : Fin len → Tag m₀) :
    (F_obj k X).toCRep.evalPath (StepInterval.wordPathAux s len hb w) =
      EndOp.embedLine ⟨s, by omega⟩ ⟨s + len, by omega⟩ (evalTagList k X.toCRep (toCompList w)) := by
  change (F'_toCRep k X.toCRep).evalPath (StepInterval.wordPathAux s len hb w) = _
  rw [F'_toCRep_evalPath]
  have h1 : substPath k (StepInterval.wordPathAux s len hb w) =
      embedLineOp k ⟨s, by omega⟩ ⟨s + len, by omega⟩ (evalWordMonoid (substTagOp k) w) :=
    substPath_wordPath k ⟨⟨s, by omega⟩, len, hpos, hb⟩ w
  change X.toCRep.evalMat (substPath k (StepInterval.wordPathAux s len hb w)) = _
  rw [h1, CRep.evalMat_embedLineOp]
  congr 1
  -- Show `X.evalCommonOp (evalWordMonoid (substTagOp k) w) = evalTagList k X.toCRep (toCompList w)`
  clear h1 hpos hb s
  induction len with
  | zero => simp [evalWordMonoid, toCompList]
  | succ len' ih =>
    rw [evalWordMonoid, map_mul, ih]
    have hcomp : toCompList w = w ⟨len', Nat.lt_succ_self _⟩ :: toCompList (fun i : Fin len' ↦ w i.castSucc) := by
      apply List.ext_getElem
      · simp [toCompList]
      · intro i h1 h2
        cases i with
        | zero => simp [toCompList]
        | succ i' =>
          simp only [toCompList, List.getElem_ofFn, List.getElem_cons_succ, Fin.castSucc_mk]
          congr 1; apply Fin.ext; dsimp only; omega
    rw [hcomp, evalTagList_cons]

/-- Key helper: for any `wL, wR : List (Tag m₀)` and any `J : StepInterval` with
`wL.length + J.len + wR.length ≤ 12`, build a `LineRelTerm 0 12` placing a line relation `r`
at interval `J' = [wR.length, wR.length + J.len]` surrounded by `wR`, `wL`, and `tagU` padding! -/
noncomputable def placeLineTerm (r : LineRelIdx) (wL wR : List (Tag m₀))
    (hstart : r.interval.start.val = wR.length)
    (hcost : wL.length + r.interval.len + wR.length ≤ 12) :
    LineRelTerm ⟨0, by decide⟩ ⟨12, by decide⟩ :=
  let s := r.interval.start.val
  let len := r.interval.len
  let pR_word : Fin s → Tag m₀ := padRightWord m₀_pos s wR
  let pR : CPath m₀ (.line ⟨0, by decide⟩) r.toARel.src :=
    r.toARel_src.symm ▸ CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add s)))
      (StepInterval.wordPathAux 0 s (by omega) pR_word)
  let padL := 12 - (s + len)
  let pL_word : Fin padL → Tag m₀ := padRightWord m₀_pos padL wL
  let pL : CPath m₀ r.toARel.tgt (.line ⟨12, by decide⟩) :=
    r.toARel_tgt.symm ▸ CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + len + padL = 12 by omega)))
      (StepInterval.wordPathAux (s + len) padL (by omega) pL_word)
  ⟨⟨r.toARel, pL, pR⟩, by cases r <;> rfl⟩

/-- Canonical polynomial in `PathPoly k m₀ 0 12` corresponding to a `FreeWordAlg k` element
whose support consists of `tagU`-free lists of length `≤ 12`. -/
noncomputable def freeWordToCanonPathPoly (P : FreeWordAlg k) :
    PathPoly k m₀ (.line ⟨0, by decide⟩) (.line ⟨12, by decide⟩) :=
  P.sum fun l c ↦ c • PathPoly.ofPath (fullLineWordPath (padRightWord m₀_pos 12 l))

@[simp]
lemma freeWordToCanonPathPoly_zero : freeWordToCanonPathPoly k 0 = 0 := by
  simp [freeWordToCanonPathPoly]

lemma freeWordToCanonPathPoly_add (P Q : FreeWordAlg k) :
    freeWordToCanonPathPoly k (P + Q) =
      freeWordToCanonPathPoly k P + freeWordToCanonPathPoly k Q := by
  unfold freeWordToCanonPathPoly
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])

lemma freeWordToCanonPathPoly_smul (c : k) (P : FreeWordAlg k) :
    freeWordToCanonPathPoly k (c • P) = c • freeWordToCanonPathPoly k P := by
  unfold freeWordToCanonPathPoly
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ smul_assoc _ _ _

/-- Realizing a single placed line term on `[0, 12]` modulo slides gives the exact wrapped
`FreeWordAlg` canonical polynomial and the exact `HomOp` bimodule action! -/
lemma placeLineTerm_spec {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ)
    (r : LineRelIdx) (wL wR : List (Tag m₀))
    (hstart : r.interval.start.val = wR.length)
    (hcost : wL.length + r.interval.len + wR.length ≤ 12)
    (M : HomOp k X.X Y.X)
    (hM : Φ r.toARel = r.toARel_src.symm ▸ r.toARel_tgt.symm ▸
      HomOp.embedLine r.interval.start.castSucc
        ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩ M) :
    ∃ E : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩,
      lineEvalPoly k ⟨0, by decide⟩ ⟨12, by decide⟩ E =
        freeWordToCanonPathPoly k (FreeWordAlg.wrap k wL (wordLawUnpad k r.wordLaw) wR) ∧
      RelExpr.evalAssign k Φ (lineRelExprIncl k ⟨0, by decide⟩ ⟨12, by decide⟩ E) =
        HomOp.embedLine ⟨0, by decide⟩ ⟨12, by decide⟩
          (HomOp.lmul (evalTagList k Y.toCRep wL) (HomOp.rmul M (evalTagList k X.toCRep wR))) := by
  let t0 := placeLineTerm r wL wR hstart hcost
  let s := r.interval.start.val
  let len := r.interval.len
  let padL := 12 - (s + len)
  -- For each word `w : Fin len → Tag m₀`, assemble the full 12-letter word `fullW w`
  let fullW : (Fin len → Tag m₀) → (Fin 12 → Tag m₀) := fun w i ↦
    if h1 : i.val < s then padRightWord m₀_pos s wR ⟨i.val, h1⟩
    else if h2 : i.val < s + len then w ⟨i.val - s, by omega⟩
    else padRightWord m₀_pos padL wL ⟨i.val - (s + len), by omega⟩
  have hfullW_split : ∀ w : Fin len → Tag m₀,
      let pR : CPath m₀ (.line ⟨0, by decide⟩) r.interval.src :=
        CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add s)))
          (StepInterval.wordPathAux 0 s (by omega) (padRightWord m₀_pos s wR))
      let pL : CPath m₀ r.interval.tgt (.line ⟨12, by decide⟩) :=
        CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + len + padL = 12 by omega)))
          (StepInterval.wordPathAux (s + len) padL (by omega) (padRightWord m₀_pos padL wL))
      fullLineWordPath (fullW w) = pL.comp ((r.interval.wordPath w).comp pR) := by
    intro w pR pL
    have hsp := fullLine_wordPath_split s len r.interval.hpos r.interval.hbound (fullW w)
    rw [hsp]
    have hR : (fun i : Fin s ↦ fullW w ⟨i.val, by omega⟩) = padRightWord m₀_pos s wR := by
      funext i; simp [fullW, i.isLt]
    have hMid : (fun i : Fin len ↦ fullW w ⟨s + i.val, by omega⟩) = w := by
      funext i
      have h1 : ¬ (s + i.val < s) := by omega
      have h2 : s + i.val < s + len := by omega
      simp only [fullW, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have hL : (fun i : Fin padL ↦ fullW w ⟨s + len + i.val, by omega⟩) = padRightWord m₀_pos padL wL := by
      funext i
      have h1 : ¬ (s + len + i.val < s) := by omega
      have h2 : ¬ (s + len + i.val < s + len) := by omega
      simp only [fullW, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hR, hMid, hL]
  have hfullW_unpad : ∀ w : Fin len → Tag m₀,
      unpadWord (fullW w) = stripU (wL ++ unpadWord w ++ wR) := by
    intro w
    have hcomp : toCompList (fullW w) =
        toCompList (padRightWord m₀_pos padL wL) ++ toCompList w ++
          toCompList (padRightWord m₀_pos s wR) := by
      apply List.ext_getElem
      · simp [toCompList, padL]; omega
      · intro idx h1 h2
        simp only [toCompList, List.length_ofFn] at h1
        simp only [toCompList, List.getElem_ofFn]
        by_cases c1 : idx < padL
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn, fullW]
          have ha : ¬ (11 - idx < s) := by omega
          have hb : ¬ (11 - idx < s + len) := by omega
          simp only [ha, hb, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · by_cases c2 : idx < padL + len
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn, fullW]
            have ha : ¬ (11 - idx < s) := by omega
            have hb : 11 - idx < s + len := by omega
            simp only [ha, hb, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_ofFn, List.getElem_ofFn, fullW]
            have ha : 11 - idx < s := by omega
            simp only [ha, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
    unfold unpadWord
    rw [hcomp, stripU_append, stripU_append]
    have huL : stripU (toCompList (padRightWord m₀_pos padL wL)) = stripU wL :=
      unpadWord_padRightWord padL wL (by omega)
    have huR : stripU (toCompList (padRightWord m₀_pos s wR)) = stripU wR :=
      unpadWord_padRightWord s wR (by omega)
    rw [huL, huR, stripU_append, stripU_append, stripU_idem]
  -- Choose slide correction for each word `w`
  have hsl : ∀ w : Fin len → Tag m₀, ∃ Ew : LineRelExpr k ⟨0, _⟩ ⟨12, _⟩,
      IsSlideOnly k Ew ∧
      lineEvalPoly k ⟨0, _⟩ ⟨12, _⟩ Ew =
        PathPoly.ofPath (fullLineWordPath (fullW w)) -
          PathPoly.ofPath (fullLineWordPath (canonWord12 (fullW w))) :=
    fun w ↦ exists_slide_to_canonical k (fullW w)
  choose Ew hEw_slide hEw_poly using hsl
  let E : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩ :=
    Finsupp.single t0 1 - ∑ w : Fin len → Tag m₀, (r.wordLaw w).toField k • Ew w
  refine ⟨E, ?_, ?_⟩
  · -- Polynomial evaluation
    rw [map_sub, map_sum]
    have hE0 : lineEvalPoly k ⟨0, by decide⟩ ⟨12, by decide⟩ (Finsupp.single t0 1) =
        ∑ w : Fin len → Tag m₀, (r.wordLaw w).toField k •
          PathPoly.ofPath (fullLineWordPath (fullW w)) := by
      have hincl : lineRelExprIncl k ⟨0, by decide⟩ ⟨12, by decide⟩ (Finsupp.single t0 1) =
          RelExpr.single k t0.1.1 t0.1.2.1 t0.1.2.2 := by
        simp [lineRelExprIncl, Finsupp.lmapDomain_apply, RelExpr.single]
      change RelExpr.evalPoly k (lineRelExprIncl k _ _ (Finsupp.single t0 1)) = _
      rw [hincl, RelExpr.evalPoly_single]
      have hcast : ∀ {u₁ u₂ w₁ w₂ : Vertex} (hu : u₁ = u₂) (hw : w₁ = w₂)
          (P : PathPoly k m₀ u₂ w₂)
          (pL : CPath m₀ w₂ (.line ⟨12, by decide⟩)) (pR : CPath m₀ (.line ⟨0, by decide⟩) u₂),
          PathPoly.comp (PathPoly.ofPath (hw.symm ▸ pL))
            (PathPoly.comp (hu.symm ▸ hw.symm ▸ P) (PathPoly.ofPath (hu.symm ▸ pR))) =
          PathPoly.comp (PathPoly.ofPath pL) (PathPoly.comp P (PathPoly.ofPath pR)) := by
        rintro _ _ _ _ rfl rfl _ _ _; rfl
      dsimp only [t0, placeLineTerm]
      rw [r.aRelPoly_toARel k, hcast r.toARel_src r.toARel_tgt]
      unfold evalWordLawPoly
      rw [WordLaw.eval_eq_smul (k := k), PathPoly.sum_comp, PathPoly.comp_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [PathPoly.smul_comp, PathPoly.comp_smul, PathPoly.ofPath_comp, PathPoly.ofPath_comp,
        hfullW_split w]
    rw [hE0]
    have hEsub : (∑ w : Fin len → Tag m₀, lineEvalPoly k ⟨0, by decide⟩ ⟨12, by decide⟩
        ((r.wordLaw w).toField k • Ew w)) =
        (∑ w : Fin len → Tag m₀, (r.wordLaw w).toField k •
          PathPoly.ofPath (fullLineWordPath (fullW w))) -
        ∑ w : Fin len → Tag m₀, (r.wordLaw w).toField k •
          PathPoly.ofPath (fullLineWordPath (canonWord12 (fullW w))) := by
      simp_rw [map_smul, hEw_poly, smul_sub, Finset.sum_sub_distrib]
    rw [hEsub, sub_sub_cancel]
    -- Match with `freeWordToCanonPathPoly (wrap wL (wordLawUnpad r.wordLaw) wR)`
    unfold wordLawUnpad
    rw [FreeWordAlg.wrap_sum]
    have hcanon_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → FreeWordAlg k),
        freeWordToCanonPathPoly k (∑ i ∈ S, f i) = ∑ i ∈ S, freeWordToCanonPathPoly k (f i) := by
      intro ι S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, freeWordToCanonPathPoly_add, ih, Finset.sum_insert ha]
    rw [hcanon_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [FreeWordAlg.wrap_smul, freeWordToCanonPathPoly_smul]
    congr 1
    unfold FreeWordAlg.wrap freeWordToCanonPathPoly canonWord12
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul,
      hfullW_unpad w]
  · -- Assignment evaluation: slides vanish, leaving just `t0`!
    rw [map_sub, map_sub, map_sum, map_sum]
    have hslide_zero : ∀ w : Fin len → Tag m₀,
        RelExpr.evalAssign k Φ (lineRelExprIncl k ⟨0, by decide⟩ ⟨12, by decide⟩
          ((r.wordLaw w).toField k • Ew w)) = 0 := fun w ↦ by
      rw [map_smul, map_smul]
      have hEw0 : RelExpr.evalAssign k Φ (lineRelExprIncl k ⟨0, by decide⟩ ⟨12, by decide⟩ (Ew w)) = 0 := by
        rw [← Finsupp.sum_single (Ew w), Finsupp.sum, map_sum, map_sum]
        apply Finset.sum_eq_zero; intro t ht
        obtain ⟨I, y, hty⟩ := hEw_slide w t ht
        have hs : lineRelExprIncl k ⟨0, by decide⟩ ⟨12, by decide⟩ (Finsupp.single t (Ew w t)) =
            Ew w t • RelExpr.single k t.1.1 t.1.2.1 t.1.2.2 := by
          simp [lineRelExprIncl, Finsupp.lmapDomain_apply, RelExpr.single, Finsupp.smul_single]
        rw [hs, map_smul, RelExpr.evalAssign_single]
        have hΦ0 : Φ t.1.1 = 0 := by
          rcases t with ⟨⟨r', pL', pR'⟩, _⟩
          dsimp only at hty; subst hty
          exact hΦ.short_zero I (Sum.inl (.slide y))
        rw [hΦ0, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
      rw [hEw0, smul_zero]
    rw [Finset.sum_eq_zero (fun w _ ↦ hslide_zero w), sub_zero]
    let pR_raw : CPath m₀ (.line ⟨0, by decide⟩) r.interval.src :=
      CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add s)))
        (StepInterval.wordPathAux 0 s (by omega) (padRightWord m₀_pos s wR))
    let pL_raw : CPath m₀ r.interval.tgt (.line ⟨12, by decide⟩) :=
      CPath.castTgt (congrArg Vertex.line (Fin.ext (show s + len + padL = 12 by omega)))
        (StepInterval.wordPathAux (s + len) padL (by omega) (padRightWord m₀_pos padL wL))
    have hincl : lineRelExprIncl k ⟨0, by decide⟩ ⟨12, by decide⟩ (Finsupp.single t0 1) =
        RelExpr.single k r.toARel (r.toARel_tgt.symm ▸ pL_raw) (r.toARel_src.symm ▸ pR_raw) := by
      rw [lineRelExprIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl
    rw [hincl, RelExpr.evalAssign_single, hM]
    have hcast_eval : ∀ {u₁ u₂ w₁ w₂ : Vertex} (hu : u₁ = u₂) (hw : w₁ = w₂)
        (T : (F_obj k X).toCRep.X u₂ →ₗ[k] (F_obj k Y).toCRep.X w₂)
        (pL : CPath m₀ w₂ (.line ⟨12, by decide⟩)) (pR : CPath m₀ (.line ⟨0, by decide⟩) u₂),
        ((F_obj k Y).toCRep.evalPath (hw.symm ▸ pL)).comp
          ((hu.symm ▸ hw.symm ▸ T).comp ((F_obj k X).toCRep.evalPath (hu.symm ▸ pR))) =
        ((F_obj k Y).toCRep.evalPath pL).comp (T.comp ((F_obj k X).toCRep.evalPath pR)) := by
      rintro _ _ _ _ rfl rfl _ _ _; rfl
    trans ((F_obj k Y).toCRep.evalPath pL_raw).comp
        ((HomOp.embedLine r.interval.start.castSucc ⟨s + len, Nat.lt_succ_of_le r.interval.hbound⟩ M).comp
          ((F_obj k X).toCRep.evalPath pR_raw))
    · exact hcast_eval r.toARel_src r.toARel_tgt
        (HomOp.embedLine r.interval.start.castSucc ⟨s + len, Nat.lt_succ_of_le r.interval.hbound⟩ M) pL_raw pR_raw
    -- Evaluate `pR_raw` on `F X` and `pL_raw` on `F Y`
    have hEvalR : (HomOp.embedLine r.interval.start.castSucc
        ⟨s + len, Nat.lt_succ_of_le r.interval.hbound⟩ M).comp
        ((F_obj k X).toCRep.evalPath pR_raw) =
        HomOp.embedLine ⟨0, by decide⟩ ⟨s + len, Nat.lt_succ_of_le r.interval.hbound⟩
          (HomOp.rmul M (evalTagList k X.toCRep wR)) := by
      dsimp only [pR_raw]
      by_cases hs0 : s = 0
      · have hwR_nil : wR = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hwR_nil
        have hstep0 : ∀ (a : Fin 12) (ha : a.val = 0) (hbl : a.val + len ≤ 12) (f : Fin a.val → Tag m₀),
            (HomOp.embedLine a.castSucc ⟨a.val + len, Nat.lt_succ_of_le hbl⟩ M).comp
              ((F_obj k X).toCRep.evalPath
                (CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add a.val)))
                  (StepInterval.wordPathAux 0 a.val (by omega) f))) =
            HomOp.embedLine ⟨0, by decide⟩ ⟨a.val + len, Nat.lt_succ_of_le hbl⟩
              (HomOp.rmul M (evalTagList k X.toCRep [])) := by
          intro a ha hbl f
          have ha0 : a = ⟨0, by decide⟩ := Fin.ext ha
          subst ha0
          have hp0 : CPath.castTgt (congrArg Vertex.line (Fin.ext (Nat.zero_add 0)))
              (StepInterval.wordPathAux 0 0 (by omega) f) = CPath.nil := rfl
          rw [hp0, CRep.evalPath, evalTagList_nil, HomOp.rmul_one]
          exact LinearMap.comp_id _
        exact hstep0 r.interval.start hs0 r.interval.hbound _
      · have hpos_s : 0 < s := by omega
        have hcast_evalR : ∀ (n₁ n₂ : ℕ) (h12 : n₁ = n₂) (hn1 : n₁ < 13) (hn2 : n₂ < 13)
            (p : CPath m₀ (.line ⟨0, by decide⟩) (.line ⟨n₁, hn1⟩)) (S : EndOp k X.X),
            (F_obj k X).toCRep.evalPath p = EndOp.embedLine ⟨0, by decide⟩ ⟨n₁, hn1⟩ S →
            (F_obj k X).toCRep.evalPath (CPath.castTgt (congrArg Vertex.line (Fin.ext h12)) p) =
              EndOp.embedLine ⟨0, by decide⟩ ⟨n₂, hn2⟩ S := by
          rintro n₁ _ rfl _ _ p S hp; exact hp
        have hpR_eval : (F_obj k X).toCRep.evalPath pR_raw =
            EndOp.embedLine ⟨0, by decide⟩ r.interval.start.castSucc
              (evalTagList k X.toCRep (toCompList (padRightWord m₀_pos s wR))) :=
          hcast_evalR (0 + s) s (Nat.zero_add s) (by omega) (by omega) _ _
            (F_obj_evalPath_wordPathAux k X 0 s (by omega) hpos_s _)
        have heqR : evalTagList k X.toCRep (toCompList (padRightWord m₀_pos s wR)) =
            evalTagList k X.toCRep wR := by
          rw [← evalTagList_stripU,
            show stripU (toCompList (padRightWord m₀_pos s wR)) = stripU wR from
              unpadWord_padRightWord s wR (by omega),
            evalTagList_stripU]
        rw [heqR] at hpR_eval
        exact (congrArg (LinearMap.comp (HomOp.embedLine r.interval.start.castSucc
            ⟨s + len, Nat.lt_succ_of_le r.interval.hbound⟩ M)) hpR_eval).trans
          (HomOp.embedLine_comp_right ⟨0, by decide⟩ r.interval.start.castSucc
            ⟨s + len, Nat.lt_succ_of_le r.interval.hbound⟩ M _)
    rw [hEvalR]
    dsimp only [pL_raw]
    by_cases hp0 : padL = 0
    · have hwL_nil : wL = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hwL_nil
      have hcast_nil : ∀ (n : ℕ) (hn : n = 12) (hbn : n < 13) (h0 : 12 - n = 0)
          (f : Fin (12 - n) → Tag m₀)
          (N : HomOp k X.X Y.X),
          ((F_obj k Y).toCRep.evalPath (CPath.castTgt (congrArg Vertex.line (Fin.ext (show n + (12 - n) = 12 by omega)))
            (StepInterval.wordPathAux n (12 - n) (by omega) f))).comp
            (HomOp.embedLine ⟨0, by decide⟩ ⟨n, hbn⟩ N) =
          HomOp.embedLine ⟨0, by decide⟩ ⟨12, by decide⟩ (HomOp.lmul (evalTagList k Y.toCRep []) N) := by
        rintro _ rfl _ _ f N
        have hp0 : CPath.castTgt (congrArg Vertex.line (Fin.ext (show 12 + (12 - 12) = 12 by omega)))
            (StepInterval.wordPathAux 12 (12 - 12) (by omega) f) = CPath.nil := rfl
        rw [hp0, CRep.evalPath, evalTagList_nil, HomOp.one_lmul]
        exact LinearMap.id_comp _
      exact hcast_nil (s + len) (by omega) (Nat.lt_succ_of_le r.interval.hbound) hp0 _ _
    · have hpos_p : 0 < padL := by omega
      have hcast_evalL : ∀ (n₁ n₂ : ℕ) (h12 : n₁ = n₂) (hn1 : n₁ < 13) (hn2 : n₂ < 13)
          (p : CPath m₀ r.interval.tgt (.line ⟨n₁, hn1⟩)) (S : EndOp k Y.X),
          (F_obj k Y).toCRep.evalPath p = EndOp.embedLine ⟨s + len, by omega⟩ ⟨n₁, hn1⟩ S →
          (F_obj k Y).toCRep.evalPath (CPath.castTgt (congrArg Vertex.line (Fin.ext h12)) p) =
            EndOp.embedLine ⟨s + len, by omega⟩ ⟨n₂, hn2⟩ S := by
        rintro n₁ _ rfl _ _ p S hp; exact hp
      rw [hcast_evalL (s + len + padL) 12 (by omega) (by omega) (by decide) _ _
        (F_obj_evalPath_wordPathAux k Y (s + len) padL (by omega) hpos_p _)]
      have heqL : evalTagList k Y.toCRep (toCompList (padRightWord m₀_pos padL wL)) =
          evalTagList k Y.toCRep wL := by
        rw [← evalTagList_stripU,
          show stripU (toCompList (padRightWord m₀_pos padL wL)) = stripU wL from
            unpadWord_padRightWord padL wL (by omega),
          evalTagList_stripU]
      rw [heqL]
      exact HomOp.embedLine_comp_left ⟨0, by decide⟩ ⟨s + len, Nat.lt_succ_of_le r.interval.hbound⟩
        ⟨12, by decide⟩ _ _

/-- **Placement independence of long laws:** for any pre-line-clean `Φ`, the common block
`longOpAt k Φ I s` is independent of the choice of `LongInterval` `I`. -/
theorem longOpAt_eq_longOp {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ) (I : LongInterval) (s : LongLawSlot b₀ m₀) :
    longOpAt k Φ I s = longOp k Φ s := by
  let wR : List (Tag m₀) := List.replicate I.1.start.val tagU
  have hstart : I.1.start.val = wR.length := by simp [wR]
  have hcost : ([] : List (Tag m₀)).length + I.1.len + wR.length ≤ 12 := by
    have := I.1.hbound; simp [wR]; omega
  have hcost0 : ([] : List (Tag m₀)).length + defaultLongInterval.1.len + ([] : List (Tag m₀)).length ≤ 12 := by
    decide
  let rI : LineRelIdx := match s with
    | Sum.inl s' => .longStruct I s'
    | Sum.inr s' => .longTest I s'
  let r0 : LineRelIdx := match s with
    | Sum.inl s' => .longStruct defaultLongInterval s'
    | Sum.inr s' => .longTest defaultLongInterval s'
  have hMI : Φ rI.toARel = rI.toARel_src.symm ▸ rI.toARel_tgt.symm ▸
      HomOp.embedLine rI.interval.start.castSucc
        ⟨rI.interval.start.val + rI.interval.len, Nat.lt_succ_of_le rI.interval.hbound⟩
        (longOpAt k Φ I s) := by
    cases s with
    | inl s' => exact (embedLine_longOpAt k hΦ I (Sum.inl s')).symm
    | inr s' => exact (embedLine_longOpAt k hΦ I (Sum.inr s')).symm
  have hM0 : Φ r0.toARel = r0.toARel_src.symm ▸ r0.toARel_tgt.symm ▸
      HomOp.embedLine r0.interval.start.castSucc
        ⟨r0.interval.start.val + r0.interval.len, Nat.lt_succ_of_le r0.interval.hbound⟩
        (longOp k Φ s) := by
    cases s with
    | inl s' => exact (embedLine_longOpAt k hΦ defaultLongInterval (Sum.inl s')).symm
    | inr s' => exact (embedLine_longOpAt k hΦ defaultLongInterval (Sum.inr s')).symm
  obtain ⟨EI, hEI_poly, hEI_val⟩ := placeLineTerm_spec k hΦ rI [] wR (by cases s <;> exact hstart)
    (by cases s <;> exact hcost) (longOpAt k Φ I s) hMI
  obtain ⟨E0, hE0_poly, hE0_val⟩ := placeLineTerm_spec k hΦ r0 [] [] (by cases s <;> rfl)
    (by cases s <;> exact hcost0) (longOp k Φ s) hM0
  have hstrip_wR : stripU wR = [] := by
    dsimp only [wR]
    induction I.1.start.val with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, stripU_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ih]
  have hpoly_eq : lineEvalPoly k ⟨0, by decide⟩ ⟨12, by decide⟩ (EI - E0) = 0 := by
    rw [map_sub, hEI_poly, hE0_poly, sub_eq_zero]
    congr 1
    have hwrap : ∀ P : FreeWordAlg k, FreeWordAlg.wrap k [] P wR = FreeWordAlg.wrap k [] P [] := by
      intro P; unfold FreeWordAlg.wrap
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only; congr 1
      rw [stripU_append, stripU_append, stripU_append, stripU_append, hstrip_wR, stripU_nil]
    rw [hwrap]
    congr 1
    have hlaw : wordLawUnpad k rI.wordLaw = wordLawUnpad k r0.wordLaw := by
      rcases I with ⟨⟨st, len, hpos, hb⟩, hlen⟩
      dsimp only at hlen; subst hlen
      cases s <;> rfl
    exact hlaw
  have hval0 := hΦ.respects.lineInternal_all k (EI - E0) hpoly_eq
  rw [map_sub, map_sub, hEI_val, hE0_val] at hval0
  have heval_wR : evalTagList k X.toCRep wR = 1 := by
    rw [← evalTagList_stripU, hstrip_wR, evalTagList_nil]
  change HomOp.embedLine ⟨0, _⟩ ⟨12, _⟩
      (HomOp.lmul (evalTagList k Y.toCRep []) (HomOp.rmul (longOpAt k Φ I s) (evalTagList k X.toCRep wR))) -
    HomOp.embedLine ⟨0, _⟩ ⟨12, _⟩
      (HomOp.lmul (evalTagList k Y.toCRep []) (HomOp.rmul (longOp k Φ s) (evalTagList k X.toCRep []))) = 0 at hval0
  rw [heval_wR, evalTagList_nil, evalTagList_nil, HomOp.one_lmul, HomOp.one_lmul,
    HomOp.rmul_one, HomOp.rmul_one, ← HomOp.embedLine_sub] at hval0
  have hsub0 : longOpAt k Φ I s - longOp k Φ s = 0 :=
    HomOp.embedLine_injective ⟨0, by decide⟩ ⟨12, by decide⟩
      (hval0.trans (HomOp.embedLine_zero ⟨0, by decide⟩ ⟨12, by decide⟩).symm)
  exact sub_eq_zero.mp hsub0

/-- Inductive cost-≤-12 unpadded rewriting relation `HasVal k X Y Φ P M`:
`P : FreeWordAlg k` is built from wrapped short and long line laws of total cost `≤ 12`,
with corresponding `HomOp` value `M`. -/
inductive HasVal {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep) :
    FreeWordAlg k → HomOp k X.X Y.X → Prop
  | zero : HasVal Φ 0 0
  | add {P₁ P₂ M₁ M₂} : HasVal Φ P₁ M₁ → HasVal Φ P₂ M₂ → HasVal Φ (P₁ + P₂) (M₁ + M₂)
  | neg {P M} : HasVal Φ P M → HasVal Φ (-P) (-M)
  | smul (c : k) {P M} : HasVal Φ P M → HasVal Φ (c • P) (c • M)
  | ofShort (wL wR : List (Tag m₀)) (s : ShortLawSlot b₀ m₀)
      (hcost : wL.length + 2 + wR.length ≤ 12) :
      HasVal Φ (FreeWordAlg.wrap k wL (wordLawUnpad k (shortLawWord s)) wR) 0
  | ofLong (wL wR : List (Tag m₀)) (s : LongLawSlot b₀ m₀)
      (hcost : wL.length + 6 + wR.length ≤ 12) :
      HasVal Φ (FreeWordAlg.wrap k wL (wordLawUnpad k (longLawWord s)) wR)
        (HomOp.lmul (evalTagList k Y.toCRep wL) (HomOp.rmul (longOp k Φ s) (evalTagList k X.toCRep wR)))

namespace HasVal

variable {k} {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

lemma sub {P₁ P₂ M₁ M₂} (h₁ : HasVal k Φ P₁ M₁) (h₂ : HasVal k Φ P₂ M₂) :
    HasVal k Φ (P₁ - P₂) (M₁ - M₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

lemma trans {P Q R M₁ M₂} (h₁ : HasVal k Φ (P - Q) M₁) (h₂ : HasVal k Φ (Q - R) M₂) :
    HasVal k Φ (P - R) (M₁ + M₂) := by
  have h := h₁.add h₂
  rw [sub_add_sub_cancel] at h
  exact h

lemma sum {ι : Type*} (s : Finset ι) (P : ι → FreeWordAlg k) (M : ι → HomOp k X.X Y.X)
    (h : ∀ i ∈ s, HasVal k Φ (P i) (M i)) :
    HasVal k Φ (∑ i ∈ s, P i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasVal.zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma ofLong_zero (wL wR : List (Tag m₀)) (s : LongLawSlot b₀ m₀)
    (hcost : wL.length + 6 + wR.length ≤ 12) (hs : longOp k Φ s = 0) :
    HasVal k Φ (FreeWordAlg.wrap k wL (wordLawUnpad k (longLawWord s)) wR) 0 := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) wL wR s hcost
  rw [hs, HomOp.zero_rmul, HomOp.lmul_zero] at h
  exact h

/-- **Master unpadded rewrite theorem:** if `Φ` is pre-line-clean and `HasVal k Φ P M`,
there is an explicit `LineRelExpr k 0 12` realizing `(P, M)`. -/
theorem realizes (hΦ : IsPreLineClean k X Y Φ) {P M} (h : HasVal k Φ P M) :
    ∃ E : LineRelExpr k ⟨0, by decide⟩ ⟨12, by decide⟩,
      lineEvalPoly k ⟨0, by decide⟩ ⟨12, by decide⟩ E = freeWordToCanonPathPoly k P ∧
      RelExpr.evalAssign k Φ (lineRelExprIncl k ⟨0, by decide⟩ ⟨12, by decide⟩ E) =
        HomOp.embedLine ⟨0, by decide⟩ ⟨12, by decide⟩ M := by
  induction h with
  | zero => exact ⟨0, by rw [map_zero, freeWordToCanonPathPoly_zero],
      by rw [map_zero, map_zero, HomOp.embedLine_zero]; rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨E₁, hp₁, hv₁⟩ := ih₁
    obtain ⟨E₂, hp₂, hv₂⟩ := ih₂
    exact ⟨E₁ + E₂, by rw [map_add, hp₁, hp₂, freeWordToCanonPathPoly_add],
      by rw [map_add, map_add, hv₁, hv₂, HomOp.embedLine_add]; rfl⟩
  | neg _ ih =>
    obtain ⟨E, hp, hv⟩ := ih
    refine ⟨-E, ?_, ?_⟩
    · rw [map_neg, hp, ← neg_one_smul k (freeWordToCanonPathPoly k _), ← freeWordToCanonPathPoly_smul, neg_one_smul]
    · rw [map_neg, map_neg, hv]
      have hneg : ∀ (M' : HomOp k X.X Y.X),
          -(HomOp.embedLine ⟨0, by decide⟩ ⟨12, by decide⟩ M') =
            HomOp.embedLine ⟨0, by decide⟩ ⟨12, by decide⟩ (-M') := fun M' ↦ by
        rw [← neg_one_smul k (HomOp.embedLine _ _ M'), ← HomOp.embedLine_smul, neg_one_smul]
      exact hneg _
  | smul c _ ih =>
    obtain ⟨E, hp, hv⟩ := ih
    exact ⟨c • E, by rw [map_smul, hp, freeWordToCanonPathPoly_smul],
      by rw [map_smul, map_smul, hv, HomOp.embedLine_smul]; rfl⟩
  | ofShort wL wR s hcost =>
    let I : ShortInterval := ⟨⟨⟨wR.length, by omega⟩, 2, by decide, by show wR.length + 2 ≤ 12; omega⟩, rfl⟩
    have hM : Φ (LineRelIdx.short I s).toARel =
        (LineRelIdx.short I s).toARel_src.symm ▸ (LineRelIdx.short I s).toARel_tgt.symm ▸
        HomOp.embedLine I.1.start.castSucc ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩ 0 := by
      change Φ (Sum.inl (.shortLine I s)) = HomOp.embedLine I.1.start.castSucc _ 0
      rw [hΦ.short_zero I s, HomOp.embedLine_zero]; rfl
    obtain ⟨E, hp, hv⟩ := placeLineTerm_spec k hΦ (.short I s) wL wR rfl hcost 0 hM
    rw [HomOp.zero_rmul, HomOp.lmul_zero] at hv
    exact ⟨E, hp, hv⟩
  | ofLong wL wR s hcost =>
    let I : LongInterval := ⟨⟨⟨wR.length, by omega⟩, 6, by decide, by show wR.length + 6 ≤ 12; omega⟩, rfl⟩
    cases s with
    | inl s' =>
      have hM : Φ (LineRelIdx.longStruct I s').toARel =
          (LineRelIdx.longStruct I s').toARel_src.symm ▸ (LineRelIdx.longStruct I s').toARel_tgt.symm ▸
          HomOp.embedLine I.1.start.castSucc ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
            (longOp k Φ (Sum.inl s')) := by
        rw [← longOpAt_eq_longOp k hΦ I (Sum.inl s')]
        exact (embedLine_longOpAt k hΦ I (Sum.inl s')).symm
      obtain ⟨E, hp, hv⟩ := placeLineTerm_spec k hΦ (.longStruct I s') wL wR rfl hcost
        (longOp k Φ (Sum.inl s')) hM
      exact ⟨E, hp, hv⟩
    | inr s' =>
      have hM : Φ (LineRelIdx.longTest I s').toARel =
          (LineRelIdx.longTest I s').toARel_src.symm ▸ (LineRelIdx.longTest I s').toARel_tgt.symm ▸
          HomOp.embedLine I.1.start.castSucc ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
            (longOp k Φ (Sum.inr s')) := by
        rw [← longOpAt_eq_longOp k hΦ I (Sum.inr s')]
        exact (embedLine_longOpAt k hΦ I (Sum.inr s')).symm
      obtain ⟨E, hp, hv⟩ := placeLineTerm_spec k hΦ (.longTest I s') wL wR rfl hcost
        (longOp k Φ (Sum.inr s')) hM
      exact ⟨E, hp, hv⟩

/-- **Zero-extraction theorem:** if `Φ` is pre-line-clean and `HasVal k Φ 0 M`, then `M = 0`! -/
theorem eq_zero (hΦ : IsPreLineClean k X Y Φ) {M} (h : HasVal k Φ 0 M) : M = 0 := by
  obtain ⟨E, hp, hv⟩ := h.realizes hΦ
  rw [freeWordToCanonPathPoly_zero] at hp
  have hv0 := hΦ.respects.lineInternal_all k E hp
  rw [hv] at hv0
  exact HomOp.embedLine_injective ⟨0, by decide⟩ ⟨12, by decide⟩
    (hv0.trans (HomOp.embedLine_zero ⟨0, by decide⟩ ⟨12, by decide⟩).symm)

theorem eq_of_same_poly (hΦ : IsPreLineClean k X Y Φ) {P M₁ M₂}
    (h₁ : HasVal k Φ P M₁) (h₂ : HasVal k Φ P M₂) : M₁ = M₂ := by
  have h := h₁.sub h₂
  rw [sub_self] at h
  exact sub_eq_zero.mp (h.eq_zero hΦ)

end HasVal

end HomOpAndRewrite

/-! ## Matrix-unit products and variations supported on steps -/

section MatrixUnitVariations

variable (k : Type u) [Field k]

lemma evalPolyDeriv_poly_ofArrow (X Y : CRep k m₀) (ξ : CVariation k X Y) {u v : Vertex}
    (α : CArrow m₀ u v) :
    evalPolyDeriv k X Y ξ (PathPoly.ofArrow α) = ξ α := by
  change evalPolyDeriv k X Y ξ (PathPoly.ofPath (CPath.single α)) = ξ α
  rw [evalPolyDeriv_poly_ofPath]
  simp [CPath.single, evalPathDeriv, CRep.evalPath]

lemma F_obj_arrowMap_kUnit (X : ARep k) {u v : Vertex} (huv : level u < level v) (e : KUnit m₀ u v) :
    (F_obj k X).toCRep.arrowMap (.kUnit huv e) = matrixUnitMap (k := k) (L := X.X) e :=
  X.toCRep.evalMat_kUnitPathMat e

lemma F_obj_arrowMap_step (X : ARep k) (a : Fin 12) (y : Tag m₀) :
    (F_obj k X).toCRep.arrowMap (.step a y rfl rfl) =
      EndOp.embedLine a.castSucc a.succ (X.toCRep.evalCommonOp (substTagOp k y)) := by
  change X.toCRep.evalMat (embedLineOp k a.castSucc a.succ (substTagOp k y)) = _
  exact CRep.evalMat_embedLineOp k X.toCRep a.castSucc a.succ (substTagOp k y)

/-- Step 1: kill all `K`-product relations `StructRel.kComp` using `Ext²_K = 0` (`exists_variation_of_K_assignment`). -/
theorem kill_kComp {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (hΦ : RespectsPart1Identities k Φ) :
    ∃ η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep,
      RespectsPart1Identities k (Φ - varToRelAssign k η) ∧
      ∀ u v w huv hvw e₂ e₁,
        (Φ - varToRelAssign k η) (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0 := by
  let ΦK : KAssignment₂ k m₀ X.X Y.X :=
    fun u v w huv hvw e₂ e₁ ↦ Φ (Sum.inl (.kComp u v w huv hvw e₂ e₁))
  have hassoc : KAssignment₂.RespectsAssoc ΦK := by
    intro u v w z huv hvw hwz e₃ e₂ e₁
    have h0 : RelExpr.evalAssign k Φ (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 :=
      hΦ (.kAssoc u v w z huv hvw hwz e₃ e₂ e₁)
    unfold kAssocExpr at h0
    simp only [map_sub, map_add] at h0
    have h1 : RelExpr.evalAssign k Φ
        (RelExpr.single k (Sum.inl (.kComp u v w huv hvw e₂ e₁)) (.single (.kUnit hwz e₃)) .nil) =
        (matrixUnitMap (k := k) (L := Y.X) e₃).comp (ΦK u v w huv hvw e₂ e₁) := by
      rw [RelExpr.evalAssign_single]
      simp only [CPath.single, CRep.evalPath, LinearMap.comp_id, F_obj_arrowMap_kUnit]
      exact congrArg (·.comp (ΦK u v w huv hvw e₂ e₁))
        (LinearMap.comp_id (matrixUnitMap (k := k) (L := Y.X) e₃))
    have h2 : RelExpr.evalAssign k Φ
        (RelExpr.single k (Sum.inl (.kComp v w z hvw hwz e₃ e₂)) .nil (.single (.kUnit huv e₁))) =
        (ΦK v w z hvw hwz e₃ e₂).comp (matrixUnitMap (k := k) (L := X.X) e₁) := by
      rw [RelExpr.evalAssign_single]
      simp only [CPath.single, CRep.evalPath, LinearMap.id_comp, F_obj_arrowMap_kUnit]
      exact congrArg ((ΦK v w z hvw hwz e₃ e₂).comp ·)
        (LinearMap.comp_id (matrixUnitMap (k := k) (L := X.X) e₁))
    have hL : RelExpr.evalAssign k Φ (match e₃.comp? e₂ with
        | none => 0
        | some e₃₂ => RelExpr.single k (Sum.inl (.kComp u v z huv (lt_trans hvw hwz) e₃₂ e₁)) .nil .nil) =
        KAssignment₂.evalL? ΦK huv (lt_trans hvw hwz) (e₃.comp? e₂) e₁ := by
      cases h32 : e₃.comp? e₂ with
      | none => rw [map_zero]; rfl
      | some e₃₂ =>
        rw [RelExpr.evalAssign_single]; simp [KAssignment₂.evalL?, CRep.evalPath, ΦK]
    have hR : RelExpr.evalAssign k Φ (match e₂.comp? e₁ with
        | none => 0
        | some e₂₁ => RelExpr.single k (Sum.inl (.kComp u w z (lt_trans huv hvw) hwz e₃ e₂₁)) .nil .nil) =
        KAssignment₂.evalR? ΦK (lt_trans huv hvw) hwz e₃ (e₂.comp? e₁) := by
      cases h21 : e₂.comp? e₁ with
      | none => rw [map_zero]; rfl
      | some e₂₁ =>
        rw [RelExpr.evalAssign_single]; simp [KAssignment₂.evalR?, CRep.evalPath, ΦK]
    rw [h1, h2, hL, hR] at h0
    exact h0
  obtain ⟨ηK, hηK⟩ := exists_variation_of_K_assignment m₀_pos ΦK hassoc
  let η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep := fun {u v} α ↦
    match α with
    | .kUnit huv e => ηK u v huv e
    | .step _ _ _ _ => 0
  refine ⟨η, RespectsPart1Identities.sub k hΦ (RespectsPart1Identities.varToRelAssign k η), ?_⟩
  intro u v w huv hvw e₂ e₁
  rw [Pi.sub_apply, sub_eq_zero]
  have hcob : varToRelAssign k η (Sum.inl (.kComp u v w huv hvw e₂ e₁)) =
      KVariation.coboundary ηK u v w huv hvw e₂ e₁ := by
    unfold varToRelAssign
    dsimp only [aRelPoly, structRelPoly]
    have hprod : evalPolyDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep η
        (PathPoly.comp (PathPoly.ofArrow (CArrow.kUnit hvw e₂))
          (PathPoly.ofArrow (CArrow.kUnit huv e₁))) =
        (matrixUnitMap (k := k) (L := Y.X) e₂).comp (ηK u v huv e₁) +
        (ηK v w hvw e₂).comp (matrixUnitMap (k := k) (L := X.X) e₁) := by
      rw [evalPolyDeriv_poly_comp, evalPolyDeriv_poly_ofArrow, evalPolyDeriv_poly_ofArrow,
        CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow, F_obj_arrowMap_kUnit, F_obj_arrowMap_kUnit]
      rfl
    cases hc : e₂.comp? e₁ with
    | none =>
      simp only [KVariation.coboundary, KVariation.eval?, hc, sub_zero]
      exact hprod
    | some e =>
      simp only [KVariation.coboundary, KVariation.eval?, hc]
      rw [evalPolyDeriv_poly_sub, hprod, evalPolyDeriv_poly_ofArrow]; rfl
  rw [hcob, hηK]

/-- Helper: building a `CVariation` supported solely on `CArrow.step a y` (zero on all `CArrow.kUnit`). -/
noncomputable def mkStepVar {X Y : ARep k}
    (δ : ∀ (a : Fin 12) (_ : Tag m₀),
      MatrixSpace m₀ X.X (.line a.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line a.succ)) :
    CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep := fun {_ _} α ↦
  match α with
  | .kUnit _ _ => 0
  | .step a y hv hw => hv ▸ hw ▸ δ a y

lemma varToRelAssign_mkStepVar_kComp {X Y : ARep k}
    (δ : ∀ (a : Fin 12) (_ : Tag m₀),
      MatrixSpace m₀ X.X (.line a.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line a.succ))
    (u v w : Vertex) (huv : level u < level v) (hvw : level v < level w)
    (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) :
    varToRelAssign k (mkStepVar k δ) (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0 := by
  unfold varToRelAssign; dsimp only [aRelPoly, structRelPoly]
  have hp : evalPolyDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkStepVar k δ)
      (PathPoly.comp (PathPoly.ofArrow (CArrow.kUnit hvw e₂))
        (PathPoly.ofArrow (CArrow.kUnit huv e₁))) = 0 := by
    rw [evalPolyDeriv_poly_comp, evalPolyDeriv_poly_ofArrow, evalPolyDeriv_poly_ofArrow]
    simp [mkStepVar]
  cases e₂.comp? e₁ with
  | none => exact hp
  | some e =>
    rw [evalPolyDeriv_poly_sub, hp, evalPolyDeriv_poly_ofArrow]
    simp [mkStepVar]

lemma varToRelAssign_mkStepVar_stepExtraIn {X Y : ARep k}
    (δ : ∀ (a : Fin 12) (_ : Tag m₀),
      MatrixSpace m₀ X.X (.line a.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line a.succ))
    (a : Fin 12) (v : InOutsideVertex) (y : Tag m₀) :
    varToRelAssign k (mkStepVar k δ) (Sum.inl (.stepExtraIn a v y)) =
      (δ a y).comp (matrixUnitMap (k := k) (L := X.X) ((ScalarArrowIdx.extraIn v a.castSucc).toKUnit m₀)) := by
  unfold varToRelAssign; dsimp only [aRelPoly, structRelPoly]
  rw [evalPolyDeriv_poly_comp, evalPolyDeriv_poly_ofArrow, evalPolyDeriv_poly_ofArrow,
    CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow, F_obj_arrowMap_kUnit]
  simp [mkStepVar]; rfl

lemma varToRelAssign_mkStepVar_stepExtraOut {X Y : ARep k}
    (δ : ∀ (a : Fin 12) (_ : Tag m₀),
      MatrixSpace m₀ X.X (.line a.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line a.succ))
    (a : Fin 12) (w : OutOutsideVertex) (y : Tag m₀) :
    varToRelAssign k (mkStepVar k δ) (Sum.inl (.stepExtraOut a w y)) =
      (matrixUnitMap (k := k) (L := Y.X) ((ScalarArrowIdx.extraOut a.succ w).toKUnit m₀)).comp (δ a y) := by
  unfold varToRelAssign; dsimp only [aRelPoly, structRelPoly]
  rw [evalPolyDeriv_poly_comp, evalPolyDeriv_poly_ofArrow, evalPolyDeriv_poly_ofArrow,
    CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow, F_obj_arrowMap_kUnit]
  simp [mkStepVar]; rfl

lemma varToRelAssign_mkStepVar_constActionEq {X Y : ARep k}
    (δ : ∀ (a : Fin 12) (_ : Tag m₀),
      MatrixSpace m₀ X.X (.line a.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line a.succ))
    (a : Fin 12) (base : InFamBase) (h : HIdx m₀) (κ : { y : Tag m₀ // isConstTag y = true }) :
    varToRelAssign k (mkStepVar k δ) (Sum.inl (.constActionEq a base h κ)) =
      (δ a κ.1).comp (matrixUnitMap (k := k) (L := X.X) (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ h)) := by
  unfold varToRelAssign; dsimp only [aRelPoly, structRelPoly]
  rw [evalPolyDeriv_poly_sub, evalPolyDeriv_poly_comp, evalPolyDeriv_poly_ofArrow,
    evalPolyDeriv_poly_ofArrow, CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow,
    F_obj_arrowMap_kUnit, evalPolyDeriv_poly_sum]
  have hsum0 : (∑ h' : HIdx m₀,
      evalPolyDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkStepVar k δ)
        (constAction k base.label κ.1 h' h •
          PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.succ)
            (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h')))) = 0 := by
    apply Finset.sum_eq_zero; intro h' _
    rw [evalPolyDeriv_poly_smul, evalPolyDeriv_poly_ofArrow]
    simp [mkStepVar]
  rw [hsum0, sub_zero]
  simp [mkStepVar]; rfl

end MatrixUnitVariations

end GorensteinSymmetry.Part1
