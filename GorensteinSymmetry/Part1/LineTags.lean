module

public import GorensteinSymmetry.Part1.LinePaths

/-! # The tag registry and the choice of sizes -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! ### Outside coordinates and `m`-independent arrow-family indices -/

/-- The 4 outside vertices `{p, o, q, t}`. -/
abbrev OutsideVertex : Type := { v : Vertex // v.isOutside = true }

/-- Incoming outside vertices `{p, o}`. -/
abbrev InOutsideVertex : Type := { v : Vertex // v = .p ∨ v = .o }

/-- Outgoing outside vertices `{q, t}`. -/
abbrev OutOutsideVertex : Type := { v : Vertex // v = .q ∨ v = .t }

lemma InOutsideVertex.isOutside (v : InOutsideVertex) : v.1.isOutside = true := by
  rcases v.2 with h | h <;> simp [h, Vertex.isOutside, Vertex.isLine]

lemma OutOutsideVertex.isOutside (w : OutOutsideVertex) : w.1.isOutside = true := by
  rcases w.2 with h | h <;> simp [h, Vertex.isOutside, Vertex.isLine]

lemma InOutsideVertex.level_lt_line (v : InOutsideVertex) (a : Fin 13) :
    level v.1 < level (.line a) := by
  rcases v.2 with h | h <;> simp [h, Vertex.level]

lemma OutOutsideVertex.line_lt_level (a : Fin 13) (w : OutOutsideVertex) :
    level (.line a) < level w.1 := by
  rcases w.2 with h | h <;> simp [h, Vertex.level]

/-- For an outside vertex `v`, `CommonIdx m v` is canonically `Unit`, independent of `m`. -/
def outsideCommonEquiv (m : ℕ) {v : Vertex} (hv : v.isOutside = true) : CommonIdx m v ≃ Unit :=
  match v, hv with
  | .p, _ => Equiv.refl Unit
  | .o, _ => Equiv.refl Unit
  | .q, _ => Equiv.refl Unit
  | .t, _ => Equiv.refl Unit

/-- Canonical equivalence `CoordIdx 1 v i ≃ CoordIdx m v i` for any outside vertex `v`. -/
def outsideCoordEquiv (m : ℕ) {v : Vertex} (hv : v.isOutside = true) (i : Vertex) :
    CoordIdx 1 v i ≃ CoordIdx m v i where
  toFun
    | .common h => .common ((outsideCommonEquiv m hv).symm (outsideCommonEquiv 1 hv h))
    | .extra hvi hvp => .extra hvi hvp
  invFun
    | .common h => .common ((outsideCommonEquiv 1 hv).symm (outsideCommonEquiv m hv h))
    | .extra hvi hvp => .extra hvi hvp
  left_inv
    | .common h => by simp
    | .extra _ _ => rfl
  right_inv
    | .common h => by simp
    | .extra _ _ => rfl

/-- Index of all scalar `K`-arrows (`d`, `a°`, `b_a`), independent of `m` and `b`. -/
inductive ScalarArrowIdx : Type
  | outside (v w : OutsideVertex) (hvw : level v.1 < level w.1) (i : Vertex)
      (α : CoordIdx 1 v.1 i) (β : CoordIdx 1 w.1 i)
  | extraIn (v : InOutsideVertex) (a : Fin 13)
  | extraOut (a : Fin 13) (w : OutOutsideVertex)
  deriving DecidableEq

namespace ScalarArrowIdx

@[reducible] def src : ScalarArrowIdx → Vertex
  | .outside v _ _ _ _ _ => v.1
  | .extraIn v _ => v.1
  | .extraOut a _ => .line a

@[reducible] def tgt : ScalarArrowIdx → Vertex
  | .outside _ w _ _ _ _ => w.1
  | .extraIn _ a => .line a
  | .extraOut _ w => w.1

lemma level_lt (s : ScalarArrowIdx) : level s.src < level s.tgt := by
  cases s with
  | outside _ _ hvw _ _ _ => exact hvw
  | extraIn v a => exact v.level_lt_line a
  | extraOut a w => exact w.line_lt_level a

def toKUnit (m : ℕ) : (s : ScalarArrowIdx) → KUnit m s.src s.tgt
  | .outside v w _ i α β =>
      ⟨i, outsideCoordEquiv m v.2 i α, outsideCoordEquiv m w.2 i β⟩
  | .extraIn v a =>
      ⟨.line a, .common ((outsideCommonEquiv m v.isOutside).symm ()),
        .extra rfl (by intro h; cases h)⟩
  | .extraOut a w =>
      ⟨.line a, .extra rfl (by intro h; cases h),
        .common ((outsideCommonEquiv m w.isOutside).symm ())⟩

def equivSum :
    ScalarArrowIdx ≃
      (Σ (v : OutsideVertex) (w : OutsideVertex) (_ : PLift (level v.1 < level w.1)) (i : Vertex),
        CoordIdx 1 v.1 i × CoordIdx 1 w.1 i) ⊕
      (InOutsideVertex × Fin 13) ⊕
      (Fin 13 × OutOutsideVertex) where
  toFun
    | .outside v w hvw i α β => Sum.inl ⟨v, w, ⟨hvw⟩, i, α, β⟩
    | .extraIn v a => Sum.inr (Sum.inl (v, a))
    | .extraOut a w => Sum.inr (Sum.inr (a, w))
  invFun
    | Sum.inl ⟨v, w, ⟨hvw⟩, i, α, β⟩ => .outside v w hvw i α β
    | Sum.inr (Sum.inl (v, a)) => .extraIn v a
    | Sum.inr (Sum.inr (a, w)) => .extraOut a w
  left_inv
    | .outside _ _ _ _ _ _ => rfl
    | .extraIn _ _ => rfl
    | .extraOut _ _ => rfl
  right_inv
    | Sum.inl ⟨_, _, ⟨_⟩, _, _, _⟩ => rfl
    | Sum.inr (Sum.inl (_, _)) => rfl
    | Sum.inr (Sum.inr (_, _)) => rfl

instance : Fintype ScalarArrowIdx := by
  classical
  exact Fintype.ofEquiv _ equivSum.symm

end ScalarArrowIdx

/-- Base parameters of an incoming `H`-family `(v, label, srcCoord)` (independent of line vertex `a`). -/
structure InFamBase : Type where
  v : InOutsideVertex
  label : Vertex
  srcCoord : CoordIdx 1 v.1 label
  deriving DecidableEq

instance : Fintype InFamBase :=
  Fintype.ofEquiv (Σ (v : InOutsideVertex) (i : Vertex), CoordIdx 1 v.1 i)
    { toFun := fun ⟨v, i, α⟩ ↦ ⟨v, i, α⟩
      invFun := fun ⟨v, i, α⟩ ↦ ⟨v, i, α⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Index of an incoming `H`-family `B_a` (row variable). -/
structure InFamIdx : Type where
  base : InFamBase
  a : Fin 13
  deriving DecidableEq

instance : Fintype InFamIdx :=
  Fintype.ofEquiv (InFamBase × Fin 13)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun f ↦ (f.base, f.a)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

def InFamIdx.toKUnit (m : ℕ) (f : InFamIdx) (h : HIdx m) : KUnit m f.base.v.1 (.line f.a) :=
  ⟨f.base.label, outsideCoordEquiv m f.base.v.isOutside f.base.label f.base.srcCoord, .common h⟩

/-- Base parameters of an outgoing `H`-family `(w, label, dstCoord)`. -/
structure OutFamBase : Type where
  w : OutOutsideVertex
  label : Vertex
  dstCoord : CoordIdx 1 w.1 label
  deriving DecidableEq

instance : Fintype OutFamBase :=
  Fintype.ofEquiv (Σ (w : OutOutsideVertex) (i : Vertex), CoordIdx 1 w.1 i)
    { toFun := fun ⟨w, i, β⟩ ↦ ⟨w, i, β⟩
      invFun := fun ⟨w, i, β⟩ ↦ ⟨w, i, β⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Index of an outgoing `H`-family `C_a` (column variable). -/
structure OutFamIdx : Type where
  a : Fin 13
  base : OutFamBase
  deriving DecidableEq

instance : Fintype OutFamIdx :=
  Fintype.ofEquiv (Fin 13 × OutFamBase)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun f ↦ (f.a, f.base)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

def OutFamIdx.toKUnit (m : ℕ) (f : OutFamIdx) (h : HIdx m) : KUnit m (.line f.a) f.base.w.1 :=
  ⟨f.base.label, .common h, outsideCoordEquiv m f.base.w.isOutside f.base.label f.base.dstCoord⟩

/-- All arrow families for the Part 3 paths `q_α`. -/
abbrev QFamIdx : Type := (ScalarArrowIdx ⊕ InFamIdx) ⊕ (OutFamIdx ⊕ Fin 12)

def QFamIdx.srcLabel : QFamIdx → Vertex
  | Sum.inl (Sum.inl s) => s.src
  | Sum.inl (Sum.inr f) => f.base.v.1
  | Sum.inr (Sum.inl f) => .line f.a
  | Sum.inr (Sum.inr a) => .line a.castSucc

/-- All incoming `p → v` families for the Part 3 paths `g_{z, i}`. -/
inductive GFamIdx : Type
  | pOutside (w : { w : Vertex // w = .o ∨ w = .q ∨ w = .t }) (i : Vertex) (β : CoordIdx 1 w.1 i)
  | pExtra (a : Fin 13)
  | pInH (i : Vertex) (a : Fin 13)
  deriving DecidableEq

def GFamIdx.equivSum :
    GFamIdx ≃
      (Σ (w : { w : Vertex // w = .o ∨ w = .q ∨ w = .t }) (i : Vertex), CoordIdx 1 w.1 i) ⊕
      (Fin 13 ⊕ (Vertex × Fin 13)) where
  toFun
    | .pOutside w i β => Sum.inl ⟨w, i, β⟩
    | .pExtra a => Sum.inr (Sum.inl a)
    | .pInH i a => Sum.inr (Sum.inr (i, a))
  invFun
    | Sum.inl ⟨w, i, β⟩ => .pOutside w i β
    | Sum.inr (Sum.inl a) => .pExtra a
    | Sum.inr (Sum.inr (i, a)) => .pInH i a
  left_inv
    | .pOutside _ _ _ => rfl | .pExtra _ => rfl | .pInH _ _ => rfl
  right_inv
    | Sum.inl ⟨_, _, _⟩ => rfl | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr (_, _)) => rfl

instance : Fintype GFamIdx := by
  classical
  exact Fintype.ofEquiv _ GFamIdx.equivSum.symm

/-- Left/right side for the Part 3 paths `l` and `r`. -/
inductive Side : Type
  | L
  | R
  deriving DecidableEq, Repr

instance : Fintype Side :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .L else .R
      invFun := fun s ↦ match s with | .L => true | .R => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Index of all extra-definition letters `Y = Φ` (in strict stage order: Stage 0 → Stage 1 → Stage 2). -/
inductive ExtraDefIdx : Type
  | gaPStar (a : Fin 12)
  | transC (f : OutFamIdx) (step : Fin 26)
  | transG (a : Fin 12) (step : Fin 26)
  | eTerm (a : { a : Vertex // a ≠ .p })
  | eRow
  | qOp (f : QFamIdx)
  | lrScalar (s : Side)
  | lrE (s : Side) (y : Fin 16)
  | lrQ (s : Side) (y : Fin 16) (f : QFamIdx)
  | lrG (s : Side) (y : Fin 16) (f : GFamIdx)
  deriving DecidableEq

def ExtraDefIdx.equivSum :
    ExtraDefIdx ≃
      ((Fin 12 ⊕ (OutFamIdx × Fin 26)) ⊕ ((Fin 12 × Fin 26) ⊕ ({ a : Vertex // a ≠ .p } ⊕ Unit))) ⊕
      ((QFamIdx ⊕ Side) ⊕ ((Side × Fin 16) ⊕ ((Side × Fin 16 × QFamIdx) ⊕ (Side × Fin 16 × GFamIdx)))) where
  toFun
    | .gaPStar a => Sum.inl (Sum.inl (Sum.inl a))
    | .transC f k => Sum.inl (Sum.inl (Sum.inr (f, k)))
    | .transG a k => Sum.inl (Sum.inr (Sum.inl (a, k)))
    | .eTerm a => Sum.inl (Sum.inr (Sum.inr (Sum.inl a)))
    | .eRow => Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))
    | .qOp f => Sum.inr (Sum.inl (Sum.inl f))
    | .lrScalar s => Sum.inr (Sum.inl (Sum.inr s))
    | .lrE s y => Sum.inr (Sum.inr (Sum.inl (s, y)))
    | .lrQ s y f => Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, y, f))))
    | .lrG s y f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, y, f))))
  invFun
    | Sum.inl (Sum.inl (Sum.inl a)) => .gaPStar a
    | Sum.inl (Sum.inl (Sum.inr (f, k))) => .transC f k
    | Sum.inl (Sum.inr (Sum.inl (a, k))) => .transG a k
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl a))) => .eTerm a
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))) => .eRow
    | Sum.inr (Sum.inl (Sum.inl f)) => .qOp f
    | Sum.inr (Sum.inl (Sum.inr s)) => .lrScalar s
    | Sum.inr (Sum.inr (Sum.inl (s, y))) => .lrE s y
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, y, f)))) => .lrQ s y f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, y, f)))) => .lrG s y f
  left_inv
    | .gaPStar _ => rfl | .transC _ _ => rfl | .transG _ _ => rfl | .eTerm _ => rfl
    | .eRow => rfl | .qOp _ => rfl | .lrScalar _ => rfl | .lrE _ _ => rfl
    | .lrQ _ _ _ => rfl | .lrG _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl (Sum.inl _)) => rfl
    | Sum.inl (Sum.inl (Sum.inr _)) => rfl
    | Sum.inl (Sum.inr (Sum.inl _)) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))) => rfl
    | Sum.inr (Sum.inl (Sum.inl _)) => rfl
    | Sum.inr (Sum.inl (Sum.inr _)) => rfl
    | Sum.inr (Sum.inr (Sum.inl _)) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => rfl

instance : Fintype ExtraDefIdx := Fintype.ofEquiv _ ExtraDefIdx.equivSum.symm

/-! ### Named tags and cardinality bound -/

/-- Position unit kinds at a single position `p : Fin 26` with a single name for `E_{0,0}`. -/
inductive PosUnitKind (m : ℕ) : Type
  | d (i : Fin m)
  | x (i : { i : Fin m // i.val ≠ 0 })
  | f (i : { i : Fin m // i.val ≠ 0 })
  deriving DecidableEq

def PosUnitKind.equivSum (m : ℕ) :
    PosUnitKind m ≃ Fin m ⊕ ({ i : Fin m // i.val ≠ 0 } ⊕ { i : Fin m // i.val ≠ 0 }) where
  toFun
    | .d i => Sum.inl i
    | .x i => Sum.inr (Sum.inl i)
    | .f i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl i => .d i
    | Sum.inr (Sum.inl i) => .x i
    | Sum.inr (Sum.inr i) => .f i
  left_inv | .d _ => rfl | .x _ => rfl | .f _ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl

instance instFintypePosUnitKind (m : ℕ) : Fintype (PosUnitKind m) :=
  Fintype.ofEquiv _ (PosUnitKind.equivSum m).symm

lemma card_posUnitKind_le (m : ℕ) : Fintype.card (PosUnitKind m) ≤ 3 * m := by
  rw [Fintype.card_congr (PosUnitKind.equivSum m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin]
  have hsub : Fintype.card { i : Fin m // i.val ≠ 0 } ≤ m := by
    calc Fintype.card { i : Fin m // i.val ≠ 0 } ≤ Fintype.card (Fin m) := Fintype.card_subtype_le _
      _ = m := Fintype.card_fin m
  omega

/-- Named composite projections (`P_a`, `Π`, `Q_1..Q_{11}`, `P★`). -/
inductive ProjTag : Type
  | slot (a : Fin 12)
  | aux
  | slotPrefix (k : Fin 11)
  | star
  deriving DecidableEq

def ProjTag.equivSum : ProjTag ≃ (Fin 12 ⊕ Unit) ⊕ (Fin 11 ⊕ Unit) where
  toFun
    | .slot a => Sum.inl (Sum.inl a)
    | .aux => Sum.inl (Sum.inr ())
    | .slotPrefix k => Sum.inr (Sum.inl k)
    | .star => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (Sum.inl a) => .slot a
    | Sum.inl (Sum.inr ()) => .aux
    | Sum.inr (Sum.inl k) => .slotPrefix k
    | Sum.inr (Sum.inr ()) => .star
  left_inv | .slot _ => rfl | .aux => rfl | .slotPrefix _ => rfl | .star => rfl
  right_inv
    | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr ()) => rfl
    | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr ()) => rfl

instance : Fintype ProjTag := Fintype.ofEquiv _ ProjTag.equivSum.symm

/-- Position support of each named composite projection. -/
def ProjTag.support : ProjTag → Finset (Fin 26)
  | .slot a => {slotPos1 a, slotPos2 a}
  | .aux => {auxPos1, auxPos2}
  | .slotPrefix k => Finset.univ.filter (fun p : Fin 26 ↦ p.val < 2 * (k.val + 2))
  | .star => Finset.univ

/-- All 51 projections: individual first diagonal units `d_{p,0}` plus the 25 `ProjTag`s. -/
abbrev AllProjTag : Type := Fin 26 ⊕ ProjTag

def AllProjTag.support : AllProjTag → Finset (Fin 26)
  | Sum.inl p => {p}
  | Sum.inr P => P.support

/-- The 9 operator kinds per block `(I, r)`. -/
inductive BlockKind : Type
  | maskZ (s : Bool)
  | zr (s : Bool)
  | lzr (s : Bool)
  | ulzr (s : Bool)
  | blockQ
  deriving DecidableEq

def BlockKind.equivSum : BlockKind ≃ (Bool ⊕ Bool) ⊕ ((Bool ⊕ Bool) ⊕ Unit) where
  toFun
    | .maskZ s => Sum.inl (Sum.inl s)
    | .zr s => Sum.inl (Sum.inr s)
    | .lzr s => Sum.inr (Sum.inl (Sum.inl s))
    | .ulzr s => Sum.inr (Sum.inl (Sum.inr s))
    | .blockQ => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (Sum.inl s) => .maskZ s
    | Sum.inl (Sum.inr s) => .zr s
    | Sum.inr (Sum.inl (Sum.inl s)) => .lzr s
    | Sum.inr (Sum.inl (Sum.inr s)) => .ulzr s
    | Sum.inr (Sum.inr ()) => .blockQ
  left_inv | .maskZ _ => rfl | .zr _ => rfl | .lzr _ => rfl | .ulzr _ => rfl | .blockQ => rfl
  right_inv
    | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl (Sum.inl _)) => rfl | Sum.inr (Sum.inl (Sum.inr _)) => rfl
    | Sum.inr (Sum.inr ()) => rfl

instance : Fintype BlockKind := Fintype.ofEquiv _ BlockKind.equivSum.symm

/-- The 7 operator kinds per minor-inverse stack entry `(J, I ⊆ J, r)`. -/
inductive MinorKind : Type
  | P | M | C0 | PQ | RM | MC | MQ
  deriving DecidableEq

def MinorKind.equivFin : MinorKind ≃ Fin 7 where
  toFun
    | .P => ⟨0, by decide⟩ | .M => ⟨1, by decide⟩ | .C0 => ⟨2, by decide⟩
    | .PQ => ⟨3, by decide⟩ | .RM => ⟨4, by decide⟩ | .MC => ⟨5, by decide⟩
    | .MQ => ⟨6, by decide⟩
  invFun
    | ⟨0, _⟩ => .P | ⟨1, _⟩ => .M | ⟨2, _⟩ => .C0 | ⟨3, _⟩ => .PQ
    | ⟨4, _⟩ => .RM | ⟨5, _⟩ => .MC | ⟨6, _⟩ => .MQ
  left_inv
    | .P => rfl | .M => rfl | .C0 => rfl | .PQ => rfl | .RM => rfl | .MC => rfl | .MQ => rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype MinorKind := Fintype.ofEquiv _ MinorKind.equivFin.symm

/-- Subintervals `I ⊆ J` of length 2 or 6 for a multi-step interval `J`. -/
abbrev StackSub (J : MultiInterval) : Type :=
  { I : LineInterval // I.1.isSubinterval J.1 = true }

/-- All `(b, m)`-independent named tags. -/
inductive NamedTagConst0 : Type
  | u
  | proj (p : ProjTag)
  | moveOpPre (idx : Fin 22) (step : Fin 5)
  | labelProj (v : Vertex)
  | opL (j : Fin 24)
  | opR (c : Fin 2)
  | opRFull
  | opU (a : Fin 12) (c : Fin 2)
  | opUSlot (a : Fin 12)
  | opLPrefix (I : LineInterval) (k : Fin (2 * I.1.len))
  | minorR0 (J : MultiInterval)
  | minorN (J : MultiInterval)
  | scalarVar (s : ScalarArrowIdx)
  | rowVar (f : InFamIdx)
  | colVar (f : OutFamIdx)
  | stepVar (J : StepInterval)
  | extraDef (e : ExtraDefIdx)
  deriving DecidableEq

def NamedTagConst0.equivSum :
    NamedTagConst0 ≃
      (((Unit ⊕ ProjTag) ⊕ ((Fin 22 × Fin 5) ⊕ Vertex)) ⊕
       ((Fin 24 ⊕ Fin 2) ⊕ (Unit ⊕ (Fin 12 × Fin 2)))) ⊕
      (((Fin 12 ⊕ (Σ I : LineInterval, Fin (2 * I.1.len))) ⊕ (MultiInterval ⊕ MultiInterval)) ⊕
       ((ScalarArrowIdx ⊕ InFamIdx) ⊕ (OutFamIdx ⊕ (StepInterval ⊕ ExtraDefIdx)))) where
  toFun
    | .u => Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))
    | .proj p => Sum.inl (Sum.inl (Sum.inl (Sum.inr p)))
    | .moveOpPre idx k => Sum.inl (Sum.inl (Sum.inr (Sum.inl (idx, k))))
    | .labelProj v => Sum.inl (Sum.inl (Sum.inr (Sum.inr v)))
    | .opL j => Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))
    | .opR c => Sum.inl (Sum.inr (Sum.inl (Sum.inr c)))
    | .opRFull => Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))
    | .opU a c => Sum.inl (Sum.inr (Sum.inr (Sum.inr (a, c))))
    | .opUSlot a => Sum.inr (Sum.inl (Sum.inl (Sum.inl a)))
    | .opLPrefix I k => Sum.inr (Sum.inl (Sum.inl (Sum.inr ⟨I, k⟩)))
    | .minorR0 J => Sum.inr (Sum.inl (Sum.inr (Sum.inl J)))
    | .minorN J => Sum.inr (Sum.inl (Sum.inr (Sum.inr J)))
    | .scalarVar s => Sum.inr (Sum.inr (Sum.inl (Sum.inl s)))
    | .rowVar f => Sum.inr (Sum.inr (Sum.inl (Sum.inr f)))
    | .colVar f => Sum.inr (Sum.inr (Sum.inr (Sum.inl f)))
    | .stepVar J => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl J))))
    | .extraDef e => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))) => .u
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr p))) => .proj p
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (idx, k)))) => .moveOpPre idx k
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr v))) => .labelProj v
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl j))) => .opL j
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr c))) => .opR c
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) => .opRFull
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (a, c)))) => .opU a c
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl a))) => .opUSlot a
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr ⟨I, k⟩))) => .opLPrefix I k
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl J))) => .minorR0 J
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr J))) => .minorN J
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl s))) => .scalarVar s
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr f))) => .rowVar f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl f))) => .colVar f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl J)))) => .stepVar J
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) => .extraDef e
  left_inv
    | .u => rfl | .proj _ => rfl | .moveOpPre _ _ => rfl | .labelProj _ => rfl
    | .opL _ => rfl | .opR _ => rfl | .opRFull => rfl | .opU _ _ => rfl | .opUSlot _ => rfl
    | .opLPrefix _ _ => rfl | .minorR0 _ => rfl | .minorN _ => rfl
    | .scalarVar _ => rfl | .rowVar _ => rfl | .colVar _ => rfl | .stepVar _ => rfl
    | .extraDef _ => rfl
  right_inv
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))) => rfl
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr _))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl _))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr _))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl _))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr _))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl _))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr _))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr _))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => rfl

instance : Fintype NamedTagConst0 := Fintype.ofEquiv _ NamedTagConst0.equivSum.symm

/-- Position-indexed named tags (`Fin 26 × PosUnitKind m`). -/
abbrev NamedTagPos (m : ℕ) : Type := Fin 26 × PosUnitKind m

/-- `b`-indexed named tags (`Q_{I,r}` blocks and minor-inverse stack blocks). -/
abbrev NamedTagBlock (b : ℕ) : Type :=
  Fin b × ((LineInterval × BlockKind) ⊕ (Σ J : MultiInterval, StackSub J × MinorKind))

/-- Complete finite registry of all named tags before allocating unused tags. -/
abbrev NamedTag (b m : ℕ) : Type :=
  NamedTagConst0 ⊕ (NamedTagPos m ⊕ NamedTagBlock b)

/-- Constant `c₀` in the tag-count bound `card (NamedTag b m) ≤ c₀ + c₁ * b + 78 * m`. -/
def tagBoundC0 : ℕ := Fintype.card NamedTagConst0

/-- Constant `c₁` in the tag-count bound `card (NamedTag b m) ≤ c₀ + c₁ * b + 78 * m`. -/
def tagBoundC1 : ℕ :=
  Fintype.card ((LineInterval × BlockKind) ⊕ (Σ J : MultiInterval, StackSub J × MinorKind))

lemma card_namedTag_le (b m : ℕ) :
    Fintype.card (NamedTag b m) ≤ tagBoundC0 + tagBoundC1 * b + 78 * m := by
  have hcard : Fintype.card (NamedTag b m) =
      tagBoundC0 + 26 * Fintype.card (PosUnitKind m) + b * tagBoundC1 := by
    simp only [NamedTag, NamedTagPos, NamedTagBlock, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, tagBoundC0, tagBoundC1]
    ring
  rw [hcard]
  have hp : 26 * Fintype.card (PosUnitKind m) ≤ 78 * m := by
    have := card_posUnitKind_le m; omega
  have hcomm : b * tagBoundC1 = tagBoundC1 * b := Nat.mul_comm _ _
  omega

def NamedTagConst0.isConstant : NamedTagConst0 → Bool
  | .scalarVar _ => false
  | .rowVar _ => false
  | .colVar _ => false
  | .stepVar _ => false
  | .extraDef _ => false
  | _ => true

def NamedTagConst0.isUniformConst : NamedTagConst0 → Bool
  | .labelProj _ => false
  | c => c.isConstant

def NamedTag.isConstant {b m : ℕ} : NamedTag b m → Bool
  | Sum.inl c => c.isConstant
  | Sum.inr _ => true

def NamedTag.isUniformConst {b m : ℕ} : NamedTag b m → Bool
  | Sum.inl c => c.isUniformConst
  | Sum.inr _ => true

/-! ### Short-law and long-law slot indices and `n m² + n_b (m + 1)` bounds -/

/-- Quadratic-in-`m` short-law slots (`b`-independent coefficient). -/
inductive ShortLawM2 (m : ℕ) : Type
  | slide (y : Tag m)
  | unusedZero (y : Tag m)
  | samePosProd (p : Fin 26) (u₁ u₂ : PosUnitKind m)
  | diffPosComm (p : { p : Fin 26 × Fin 26 // p.1 < p.2 }) (u₁ u₂ : PosUnitKind m)
  | labelProjComm (v : Vertex) (y : Tag m)
  deriving DecidableEq

def ShortLawM2.equivSum (m : ℕ) :
    ShortLawM2 m ≃
      (Tag m ⊕ Tag m) ⊕
      ((Fin 26 × PosUnitKind m × PosUnitKind m) ⊕
       (({ p : Fin 26 × Fin 26 // p.1 < p.2 } × PosUnitKind m × PosUnitKind m) ⊕
        (Vertex × Tag m))) where
  toFun
    | .slide y => Sum.inl (Sum.inl y)
    | .unusedZero y => Sum.inl (Sum.inr y)
    | .samePosProd p u₁ u₂ => Sum.inr (Sum.inl (p, u₁, u₂))
    | .diffPosComm p u₁ u₂ => Sum.inr (Sum.inr (Sum.inl (p, u₁, u₂)))
    | .labelProjComm v y => Sum.inr (Sum.inr (Sum.inr (v, y)))
  invFun
    | Sum.inl (Sum.inl y) => .slide y
    | Sum.inl (Sum.inr y) => .unusedZero y
    | Sum.inr (Sum.inl (p, u₁, u₂)) => .samePosProd p u₁ u₂
    | Sum.inr (Sum.inr (Sum.inl (p, u₁, u₂))) => .diffPosComm p u₁ u₂
    | Sum.inr (Sum.inr (Sum.inr (v, y))) => .labelProjComm v y
  left_inv
    | .slide _ => rfl | .unusedZero _ => rfl | .samePosProd _ _ _ => rfl
    | .diffPosComm _ _ _ => rfl | .labelProjComm _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl (_, _, _)) => rfl
    | Sum.inr (Sum.inr (Sum.inl (_, _, _))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (_, _))) => rfl

instance instFintypeShortLawM2 (m : ℕ) : Fintype (ShortLawM2 m) :=
  Fintype.ofEquiv _ (ShortLawM2.equivSum m).symm

/-- Linear-in-`m` short-law slots (`≤ C_b * m`). -/
inductive ShortLawLinM (b m : ℕ) : Type
  | projCommUnit (P : ProjTag) (p : Fin 26) (u : PosUnitKind m)
  | opLCommUnit (j : Fin 24) (p : Fin 26) (u : PosUnitKind m)
  | opRCommUnit (c : Fin 2) (p : Fin 26) (u : PosUnitKind m)
  | opRFullCommUnit (p : Fin 26) (u : PosUnitKind m)
  | opUCommUnit (a : Fin 12) (c : Fin 2) (p : Fin 26) (u : PosUnitKind m)
  | opUSlotCommUnit (a : Fin 12) (p : Fin 26) (u : PosUnitKind m)
  | opLPrefixCommUnit (I : LineInterval) (k : Fin (2 * I.1.len)) (p : Fin 26) (u : PosUnitKind m)
  | opLMulD (j : Fin 24) (i : Fin m)
  | posFMulU (a : Fin 12) (c : Fin 2) (i : Fin m)
  | posFMulR (c : Fin 2) (i : Fin m)
  | maskZCommD (I : LineInterval) (r : Fin b) (s : Bool) (p : Fin 26) (i : Fin m)
  | maskZCommOff (I : LineInterval) (r : Fin b) (s : Bool) (p : Fin 26) (u : PosUnitKind m)
  | blockQCommOff (I : LineInterval) (r : Fin b) (p : Fin 26) (u : PosUnitKind m)
  | minorR0CommD (J : MultiInterval) (p : Fin 26) (i : Fin m)
  | minorPCommD (J : MultiInterval) (sub : StackSub J) (r : Fin b) (p : Fin 26) (i : Fin m)
  deriving DecidableEq

/-- `m`-independent base type for `ShortLawLinM` (each element pairs with `PosUnitKind m`). -/
abbrev ShortLawLinUnitBase (b : ℕ) : Type :=
  ((ProjTag ⊕ Fin 24) ⊕ (Fin 2 ⊕ Unit)) ⊕
  (((Fin 12 × Fin 2) ⊕ Fin 12) ⊕
    ((Σ I : LineInterval, Fin (2 * I.1.len)) ⊕ ((LineInterval × Fin b × Bool) ⊕ (LineInterval × Fin b))))

/-- `m`-independent base type for `ShortLawLinM` (each element pairs with `Fin m`). -/
abbrev ShortLawLinFinBase (b : ℕ) : Type :=
  (Fin 24 ⊕ ((Fin 12 × Fin 2) ⊕ Fin 2)) ⊕
  ((LineInterval × Fin b × Bool × Fin 26) ⊕
    ((MultiInterval × Fin 26) ⊕ ((Σ J : MultiInterval, StackSub J) × Fin b × Fin 26)))

def ShortLawLinM.equivSum (b m : ℕ) :
    ShortLawLinM b m ≃ (ShortLawLinUnitBase b × Fin 26 × PosUnitKind m) ⊕ (ShortLawLinFinBase b × Fin m) where
  toFun
    | .projCommUnit P p u => Sum.inl (Sum.inl (Sum.inl (Sum.inl P)), p, u)
    | .opLCommUnit j p u => Sum.inl (Sum.inl (Sum.inl (Sum.inr j)), p, u)
    | .opRCommUnit c p u => Sum.inl (Sum.inl (Sum.inr (Sum.inl c)), p, u)
    | .opRFullCommUnit p u => Sum.inl (Sum.inl (Sum.inr (Sum.inr ())), p, u)
    | .opUCommUnit a c p u => Sum.inl (Sum.inr (Sum.inl (Sum.inl (a, c))), p, u)
    | .opUSlotCommUnit a p u => Sum.inl (Sum.inr (Sum.inl (Sum.inr a)), p, u)
    | .opLPrefixCommUnit I k p u => Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨I, k⟩)), p, u)
    | .maskZCommOff I r s p u => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (I, r, s)))), p, u)
    | .blockQCommOff I r p u => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (I, r)))), p, u)
    | .opLMulD j i => Sum.inr (Sum.inl (Sum.inl j), i)
    | .posFMulU a c i => Sum.inr (Sum.inl (Sum.inr (Sum.inl (a, c))), i)
    | .posFMulR c i => Sum.inr (Sum.inl (Sum.inr (Sum.inr c)), i)
    | .maskZCommD I r s p i => Sum.inr (Sum.inr (Sum.inl (I, r, s, p)), i)
    | .minorR0CommD J p i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (J, p))), i)
    | .minorPCommD J sub r p i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨J, sub⟩, r, p))), i)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl P)), p, u) => .projCommUnit P p u
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr j)), p, u) => .opLCommUnit j p u
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl c)), p, u) => .opRCommUnit c p u
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr ())), p, u) => .opRFullCommUnit p u
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (a, c))), p, u) => .opUCommUnit a c p u
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr a)), p, u) => .opUSlotCommUnit a p u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨I, k⟩)), p, u) => .opLPrefixCommUnit I k p u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (I, r, s)))), p, u) => .maskZCommOff I r s p u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (I, r)))), p, u) => .blockQCommOff I r p u
    | Sum.inr (Sum.inl (Sum.inl j), i) => .opLMulD j i
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (a, c))), i) => .posFMulU a c i
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr c)), i) => .posFMulR c i
    | Sum.inr (Sum.inr (Sum.inl (I, r, s, p)), i) => .maskZCommD I r s p i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (J, p))), i) => .minorR0CommD J p i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨J, sub⟩, r, p))), i) => .minorPCommD J sub r p i
  left_inv
    | .projCommUnit _ _ _ => rfl | .opLCommUnit _ _ _ => rfl | .opRCommUnit _ _ _ => rfl
    | .opRFullCommUnit _ _ => rfl | .opUCommUnit _ _ _ _ => rfl | .opUSlotCommUnit _ _ _ => rfl
    | .opLPrefixCommUnit _ _ _ _ => rfl | .opLMulD _ _ => rfl | .posFMulU _ _ _ => rfl
    | .posFMulR _ _ => rfl | .maskZCommD _ _ _ _ _ => rfl | .maskZCommOff _ _ _ _ _ => rfl
    | .blockQCommOff _ _ _ _ => rfl | .minorR0CommD _ _ _ => rfl | .minorPCommD _ _ _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl _)), _, _) => rfl
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr _)), _, _) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl _)), _, _) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr ())), _, _) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (_, _))), _, _) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr _)), _, _) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨_, _⟩)), _, _) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _, _)))), _, _) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _)))), _, _) => rfl
    | Sum.inr (Sum.inl (Sum.inl _), _) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (_, _))), _) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr _)), _) => rfl
    | Sum.inr (Sum.inr (Sum.inl (_, _, _, _)), _) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _))), _) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨_, _⟩, _, _))), _) => rfl

instance instFintypeShortLawLinM (b m : ℕ) : Fintype (ShortLawLinM b m) :=
  Fintype.ofEquiv _ (ShortLawLinM.equivSum b m).symm

/-- `m`-independent short-law slots (function of `b` only). -/
inductive ShortLawConst (b : ℕ) : Type
  | diagSum (p : Fin 26)
  | projDef (P : ProjTag)
  | projIdem (P : AllProjTag)
  | projComm (P₁ P₂ : AllProjTag)
  | projAbsorbL (P₁ P₂ : AllProjTag)
  | projAbsorbR (P₁ P₂ : AllProjTag)
  | moveOpDef (idx : Fin 22) (k : Fin 5)
  | labelProjMul (v w : Vertex)
  | labelProjSum
  | opLDef (j : Fin 24)
  | opRDef (c : Fin 2)
  | opRFullDef
  | opUDef (a : Fin 12) (c : Fin 2)
  | opUSlotDef (a : Fin 12)
  | opLPrefixDef (I : LineInterval) (k : Fin (2 * I.1.len))
  | posDZeroMulL (I : LineInterval) (k : Fin (2 * I.1.len))
  | maskZIdem (I : LineInterval) (r : Fin b) (s : Bool)
  | zrDef (I : LineInterval) (r : Fin b) (s : Bool)
  | lzrDef (I : LineInterval) (r : Fin b) (s : Bool)
  | ulzrDef (I : LineInterval) (r : Fin b) (s : Bool)
  | blockQDef (I : LineInterval) (r : Fin b)
  | projAuxMulQ (I : LineInterval) (r : Fin b)
  | qMulProjAux (I : LineInterval) (r : Fin b)
  | minorR0Idem (J : MultiInterval)
  | minorPIdem (J : MultiInterval) (sub : StackSub J) (r : Fin b)
  | minorBlkDef (J : MultiInterval) (sub : StackSub J) (r : Fin b) (k : Fin 6)
  | minorSumMC (J : MultiInterval)
  | minorNDef (J : MultiInterval)
  | minorQN (J : MultiInterval) (sub : StackSub J) (r : Fin b)
  | minorC0M (J : MultiInterval) (sub₁ : StackSub J) (r₁ : Fin b) (sub₂ : StackSub J) (r₂ : Fin b)
  deriving DecidableEq

/-- Left half of `ShortLawConst` (15 constructors) for balanced `Fintype` synthesis. -/
abbrev ShortLawConstL : Type :=
  (((Fin 26 ⊕ ProjTag) ⊕ (AllProjTag ⊕ (AllProjTag × AllProjTag))) ⊕
   (((AllProjTag × AllProjTag) ⊕ (AllProjTag × AllProjTag)) ⊕ ((Fin 22 × Fin 5) ⊕ (Vertex × Vertex)))) ⊕
  (((Unit ⊕ Fin 24) ⊕ (Fin 2 ⊕ Unit)) ⊕
   (((Fin 12 × Fin 2) ⊕ Fin 12) ⊕ (Σ I : LineInterval, Fin (2 * I.1.len))))

/-- Right half of `ShortLawConst` (15 constructors) for balanced `Fintype` synthesis. -/
abbrev ShortLawConstR (b : ℕ) : Type :=
  ((((Σ I : LineInterval, Fin (2 * I.1.len)) ⊕ (LineInterval × Fin b × Bool)) ⊕
    ((LineInterval × Fin b × Bool) ⊕ (LineInterval × Fin b × Bool))) ⊕
   (((LineInterval × Fin b × Bool) ⊕ (LineInterval × Fin b)) ⊕
    ((LineInterval × Fin b) ⊕ (LineInterval × Fin b)))) ⊕
  (((MultiInterval ⊕ ((Σ J : MultiInterval, StackSub J) × Fin b)) ⊕
    (((Σ J : MultiInterval, StackSub J) × Fin b × Fin 6) ⊕ MultiInterval)) ⊕
   ((MultiInterval ⊕ ((Σ J : MultiInterval, StackSub J) × Fin b)) ⊕
    (Σ J : MultiInterval, (StackSub J × Fin b) × (StackSub J × Fin b))))

def ShortLawConst.equivSum (b : ℕ) : ShortLawConst b ≃ ShortLawConstL ⊕ ShortLawConstR b where
  toFun
    | .diagSum p => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl p))))
    | .projDef P => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr P))))
    | .projIdem P => Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl P))))
    | .projComm P₁ P₂ => Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (P₁, P₂)))))
    | .projAbsorbL P₁ P₂ => Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (P₁, P₂)))))
    | .projAbsorbR P₁ P₂ => Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (P₁, P₂)))))
    | .moveOpDef idx k => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (idx, k)))))
    | .labelProjMul v w => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (v, w)))))
    | .labelProjSum => Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))
    | .opLDef j => Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr j))))
    | .opRDef c => Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl c))))
    | .opRFullDef => Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))
    | .opUDef a c => Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (a, c)))))
    | .opUSlotDef a => Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr a))))
    | .opLPrefixDef I k => Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨I, k⟩)))
    | .posDZeroMulL I k => Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨I, k⟩))))
    | .maskZIdem I r s => Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (I, r, s)))))
    | .zrDef I r s => Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (I, r, s)))))
    | .lzrDef I r s => Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (I, r, s)))))
    | .ulzrDef I r s => Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (I, r, s)))))
    | .blockQDef I r => Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (I, r)))))
    | .projAuxMulQ I r => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (I, r)))))
    | .qMulProjAux I r => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (I, r)))))
    | .minorR0Idem J => Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl J))))
    | .minorPIdem J sub r => Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (⟨J, sub⟩, r)))))
    | .minorBlkDef J sub r k => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (⟨J, sub⟩, r, k)))))
    | .minorSumMC J => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr J))))
    | .minorNDef J => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl J))))
    | .minorQN J sub r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (⟨J, sub⟩, r)))))
    | .minorC0M J sub₁ r₁ sub₂ r₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨J, (sub₁, r₁), (sub₂, r₂)⟩)))
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) => .diagSum p
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr P)))) => .projDef P
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl P)))) => .projIdem P
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (P₁, P₂))))) => .projComm P₁ P₂
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (P₁, P₂))))) => .projAbsorbL P₁ P₂
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (P₁, P₂))))) => .projAbsorbR P₁ P₂
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (idx, k))))) => .moveOpDef idx k
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (v, w))))) => .labelProjMul v w
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))) => .labelProjSum
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))) => .opLDef j
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl c)))) => .opRDef c
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))) => .opRFullDef
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (a, c))))) => .opUDef a c
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr a)))) => .opUSlotDef a
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨I, k⟩))) => .opLPrefixDef I k
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨I, k⟩)))) => .posDZeroMulL I k
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (I, r, s))))) => .maskZIdem I r s
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (I, r, s))))) => .zrDef I r s
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (I, r, s))))) => .lzrDef I r s
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (I, r, s))))) => .ulzrDef I r s
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (I, r))))) => .blockQDef I r
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (I, r))))) => .projAuxMulQ I r
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (I, r))))) => .qMulProjAux I r
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl J)))) => .minorR0Idem J
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (⟨J, sub⟩, r))))) => .minorPIdem J sub r
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (⟨J, sub⟩, r, k))))) => .minorBlkDef J sub r k
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr J)))) => .minorSumMC J
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl J)))) => .minorNDef J
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (⟨J, sub⟩, r))))) => .minorQN J sub r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨J, (sub₁, r₁), (sub₂, r₂)⟩))) => .minorC0M J sub₁ r₁ sub₂ r₂
  left_inv
    | .diagSum _ => rfl | .projDef _ => rfl | .projIdem _ => rfl | .projComm _ _ => rfl
    | .projAbsorbL _ _ => rfl | .projAbsorbR _ _ => rfl | .moveOpDef _ _ => rfl
    | .labelProjMul _ _ => rfl | .labelProjSum => rfl | .opLDef _ => rfl | .opRDef _ => rfl
    | .opRFullDef => rfl | .opUDef _ _ => rfl | .opUSlotDef _ => rfl | .opLPrefixDef _ _ => rfl
    | .posDZeroMulL _ _ => rfl | .maskZIdem _ _ _ => rfl | .zrDef _ _ _ => rfl
    | .lzrDef _ _ _ => rfl | .ulzrDef _ _ _ => rfl | .blockQDef _ _ => rfl
    | .projAuxMulQ _ _ => rfl | .qMulProjAux _ _ => rfl | .minorR0Idem _ => rfl
    | .minorPIdem _ _ _ => rfl | .minorBlkDef _ _ _ _ => rfl | .minorSumMC _ => rfl
    | .minorNDef _ => rfl | .minorQN _ _ _ => rfl | .minorC0M _ _ _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl _)))) => rfl
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr _)))) => rfl
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl _)))) => rfl
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (_, _))))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (_, _))))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (_, _))))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (_, _))))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (_, _))))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr _)))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl _)))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (_, _))))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr _)))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨_, _⟩))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨_, _⟩)))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (_, _, _))))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (_, _, _))))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (_, _, _))))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (_, _, _))))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (_, _))))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (_, _))))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (_, _))))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (⟨_, _⟩, _))))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (⟨_, _⟩, _, _))))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (⟨_, _⟩, _))))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, (_, _), (_, _)⟩))) => rfl

instance instFintypeShortLawConstL : Fintype ShortLawConstL := inferInstance

instance instFintypeShortLawConstR (b : ℕ) : Fintype (ShortLawConstR b) := by
  refine @instFintypeSum _ _ ?_ ?_
  · refine @instFintypeSum _ _ inferInstance inferInstance
  · refine @instFintypeSum _ _ inferInstance inferInstance

instance instFintypeShortLawConst (b : ℕ) : Fintype (ShortLawConst b) :=
  Fintype.ofEquiv _ (ShortLawConst.equivSum b).symm

/-- Complete slot type for short laws (length 2). -/
abbrev ShortLawSlot (b m : ℕ) : Type :=
  ShortLawM2 m ⊕ (ShortLawLinM b m ⊕ ShortLawConst b)

/-- Quadratic-in-`m` coefficient for short laws (completely independent of `b`). -/
def nShortM2 : ℕ :=
  1 + 1 + 26 * 9 + Fintype.card { p : Fin 26 × Fin 26 // p.1 < p.2 } * 9 + 17

/-- Linear-in-`m` + constant bound `n_{short, b}` for short laws. -/
def nShortLin (b : ℕ) : ℕ :=
  Fintype.card (ShortLawLinUnitBase b) * 78 + Fintype.card (ShortLawLinFinBase b) +
  Fintype.card (ShortLawConst b)

lemma card_shortLawSlot_le (b m : ℕ) :
    Fintype.card (ShortLawSlot b m) ≤ nShortM2 * m ^ 2 + nShortLin b * (m + 1) := by
  have hp := card_posUnitKind_le m
  have hp2 : Fintype.card (PosUnitKind m) * Fintype.card (PosUnitKind m) ≤ 9 * m ^ 2 := by
    calc Fintype.card (PosUnitKind m) * Fintype.card (PosUnitKind m)
      ≤ (3 * m) * (3 * m) := Nat.mul_le_mul hp hp
      _ = 9 * m ^ 2 := by ring
  have hM2 : Fintype.card (ShortLawM2 m) ≤ nShortM2 * m ^ 2 := by
    rw [Fintype.card_congr (ShortLawM2.equivSum m)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Vertex.card_vertex]
    set P := Fintype.card { p : Fin 26 × Fin 26 // p.1 < p.2 }
    have hm2 : m * m = m ^ 2 := (pow_two m).symm
    have h2 : 26 * (Fintype.card (PosUnitKind m) * Fintype.card (PosUnitKind m)) ≤ 26 * (9 * m ^ 2) :=
      Nat.mul_le_mul_left 26 hp2
    have h3 : P * (Fintype.card (PosUnitKind m) * Fintype.card (PosUnitKind m)) ≤ P * (9 * m ^ 2) :=
      Nat.mul_le_mul_left P hp2
    have hrhs : nShortM2 * m ^ 2 =
        m ^ 2 + m ^ 2 + 26 * (9 * m ^ 2) + P * (9 * m ^ 2) + 17 * m ^ 2 := by
      simp only [nShortM2, P]; ring
    omega
  have hLin : Fintype.card (ShortLawLinM b m) ≤
      (Fintype.card (ShortLawLinUnitBase b) * 78 + Fintype.card (ShortLawLinFinBase b)) * m := by
    rw [Fintype.card_congr (ShortLawLinM.equivSum b m), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h1 : 26 * Fintype.card (PosUnitKind m) ≤ 78 * m := by omega
    have h2 : Fintype.card (ShortLawLinUnitBase b) * (26 * Fintype.card (PosUnitKind m)) ≤
        Fintype.card (ShortLawLinUnitBase b) * (78 * m) := Nat.mul_le_mul_left _ h1
    calc Fintype.card (ShortLawLinUnitBase b) * (26 * Fintype.card (PosUnitKind m)) +
          Fintype.card (ShortLawLinFinBase b) * m
        ≤ Fintype.card (ShortLawLinUnitBase b) * (78 * m) + Fintype.card (ShortLawLinFinBase b) * m := by
            omega
      _ = (Fintype.card (ShortLawLinUnitBase b) * 78 + Fintype.card (ShortLawLinFinBase b)) * m := by ring
  have hConst : Fintype.card (ShortLawLinM b m) + Fintype.card (ShortLawConst b) ≤
      nShortLin b * (m + 1) := by
    set A := Fintype.card (ShortLawLinUnitBase b) * 78 + Fintype.card (ShortLawLinFinBase b)
    set C := Fintype.card (ShortLawConst b)
    have hrhs : nShortLin b * (m + 1) = A * m + A + C * m + C := by
      simp only [nShortLin, A, C]; ring
    omega
  simp only [ShortLawSlot, Fintype.card_sum]
  omega

/-- Index of all `K`-product tests (test (1), `m`-independent and `b`-independent). -/
inductive TestKIdx : Type
  | dd (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src)
  | b_d (f : InFamIdx) (s : ScalarArrowIdx) (h : s.tgt = f.base.v.1)
  | d_c (s : ScalarArrowIdx) (f : OutFamIdx) (h : f.base.w.1 = s.src)
  | c_b (c : OutFamIdx) (b : InFamIdx) (h : b.a = c.a)
  | c_exIn (c : OutFamIdx) (v : InOutsideVertex) (a : Fin 13) (h : a = c.a)
  | exOut_b (a : Fin 13) (w : OutOutsideVertex) (b : InFamIdx) (h : b.a = a)
  deriving DecidableEq

def TestKIdx.equivSum :
    TestKIdx ≃
      ({ p : ScalarArrowIdx × ScalarArrowIdx // p.2.tgt = p.1.src } ⊕
       ({ p : InFamIdx × ScalarArrowIdx // p.2.tgt = p.1.base.v.1 } ⊕
        { p : ScalarArrowIdx × OutFamIdx // p.2.base.w.1 = p.1.src })) ⊕
      ({ p : OutFamIdx × InFamIdx // p.2.a = p.1.a } ⊕
       ({ p : OutFamIdx × InOutsideVertex × Fin 13 // p.2.2 = p.1.a } ⊕
        { p : Fin 13 × OutOutsideVertex × InFamIdx // p.2.2.a = p.1 })) where
  toFun
    | .dd s₂ s₁ h => Sum.inl (Sum.inl ⟨(s₂, s₁), h⟩)
    | .b_d f s h => Sum.inl (Sum.inr (Sum.inl ⟨(f, s), h⟩))
    | .d_c s f h => Sum.inl (Sum.inr (Sum.inr ⟨(s, f), h⟩))
    | .c_b c b h => Sum.inr (Sum.inl ⟨(c, b), h⟩)
    | .c_exIn c v a h => Sum.inr (Sum.inr (Sum.inl ⟨(c, v, a), h⟩))
    | .exOut_b a w b h => Sum.inr (Sum.inr (Sum.inr ⟨(a, w, b), h⟩))
  invFun
    | Sum.inl (Sum.inl ⟨(s₂, s₁), h⟩) => .dd s₂ s₁ h
    | Sum.inl (Sum.inr (Sum.inl ⟨(f, s), h⟩)) => .b_d f s h
    | Sum.inl (Sum.inr (Sum.inr ⟨(s, f), h⟩)) => .d_c s f h
    | Sum.inr (Sum.inl ⟨(c, b), h⟩) => .c_b c b h
    | Sum.inr (Sum.inr (Sum.inl ⟨(c, v, a), h⟩)) => .c_exIn c v a h
    | Sum.inr (Sum.inr (Sum.inr ⟨(a, w, b), h⟩)) => .exOut_b a w b h
  left_inv
    | .dd _ _ _ => rfl | .b_d _ _ _ => rfl | .d_c _ _ _ => rfl
    | .c_b _ _ _ => rfl | .c_exIn _ _ _ _ => rfl | .exOut_b _ _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl ⟨(_, _), _⟩) => rfl
    | Sum.inl (Sum.inr (Sum.inl ⟨(_, _), _⟩)) => rfl
    | Sum.inl (Sum.inr (Sum.inr ⟨(_, _), _⟩)) => rfl
    | Sum.inr (Sum.inl ⟨(_, _), _⟩) => rfl
    | Sum.inr (Sum.inr (Sum.inl ⟨(_, _, _), _⟩)) => rfl
    | Sum.inr (Sum.inr (Sum.inr ⟨(_, _, _), _⟩)) => rfl

instance : Fintype TestKIdx := Fintype.ofEquiv _ TestKIdx.equivSum.symm

/-- Quadratic-in-`m` long-law slots: tests (2) `g_a(κ) B_{a-1} = B_a κ` (`b`-independent!). -/
abbrev LongLawM2 (m : ℕ) : Type := Fin 12 × InFamBase × Tag m

/-- Linear-in-`m` long-law slots (structural commutations with position units). -/
abbrev LongLawLinM (m : ℕ) : Type :=
  (ScalarArrowIdx ⊕ StepInterval) × Fin 26 × PosUnitKind m

/-- `m`-independent structural long-law slots. -/
inductive LongStructConst (b : ℕ) : Type
  | scalarSupport (s : ScalarArrowIdx)
  | scalarCommConst0 (s : ScalarArrowIdx) (c : NamedTagConst0)
  | scalarCommBlock (s : ScalarArrowIdx) (blk : NamedTagBlock b)
  | rowSupport (f : InFamIdx)
  | colSupport (f : OutFamIdx)
  | stepSingSupport (a : Fin 12)
  | stepSplit (J : MultiInterval) (k : Fin (J.1.len - 1))
  | stepMultiEnd (J : MultiInterval)
  | stepMultiInput (J : MultiInterval) (a : Fin 12)
  | stepCommProj (J : StepInterval) (P : ProjTag)
  | stepCommAuxR (J : StepInterval) (c : Option (Fin 2))
  | stepCommDisjL (J : StepInterval) (j : Fin 24)
  | stepCommDisjU (J : StepInterval) (a : Fin 12) (c : Option (Fin 2))
  | stepCommDisjLPre (J : StepInterval) (I : LineInterval) (k : Fin (2 * I.1.len))
  | stepCommDisjBlk (J : StepInterval) (I : LineInterval) (r : Fin b) (k : BlockKind)
  | extraDefLaw (e : ExtraDefIdx)
  | shortMaskLaw4 (I : ShortInterval) (r : Fin b) (s : Bool)
  deriving DecidableEq

def LongStructConst.equivSum (b : ℕ) :
    LongStructConst b ≃
      (((ScalarArrowIdx ⊕ (ScalarArrowIdx × NamedTagConst0)) ⊕
        ((ScalarArrowIdx × NamedTagBlock b) ⊕ InFamIdx)) ⊕
       ((OutFamIdx ⊕ Fin 12) ⊕ ((Σ J : MultiInterval, Fin (J.1.len - 1)) ⊕ MultiInterval))) ⊕
      ((((MultiInterval × Fin 12) ⊕ (StepInterval × ProjTag)) ⊕
        ((StepInterval × Option (Fin 2)) ⊕ (StepInterval × Fin 24))) ⊕
       (((StepInterval × Fin 12 × Option (Fin 2)) ⊕ (StepInterval × (Σ I : LineInterval, Fin (2 * I.1.len)))) ⊕
        ((StepInterval × LineInterval × Fin b × BlockKind) ⊕ (ExtraDefIdx ⊕ (ShortInterval × Fin b × Bool))))) where
  toFun
    | .scalarSupport s => Sum.inl (Sum.inl (Sum.inl (Sum.inl s)))
    | .scalarCommConst0 s c => Sum.inl (Sum.inl (Sum.inl (Sum.inr (s, c))))
    | .scalarCommBlock s blk => Sum.inl (Sum.inl (Sum.inr (Sum.inl (s, blk))))
    | .rowSupport f => Sum.inl (Sum.inl (Sum.inr (Sum.inr f)))
    | .colSupport f => Sum.inl (Sum.inr (Sum.inl (Sum.inl f)))
    | .stepSingSupport a => Sum.inl (Sum.inr (Sum.inl (Sum.inr a)))
    | .stepSplit J k => Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨J, k⟩)))
    | .stepMultiEnd J => Sum.inl (Sum.inr (Sum.inr (Sum.inr J)))
    | .stepMultiInput J a => Sum.inr (Sum.inl (Sum.inl (Sum.inl (J, a))))
    | .stepCommProj J P => Sum.inr (Sum.inl (Sum.inl (Sum.inr (J, P))))
    | .stepCommAuxR J c => Sum.inr (Sum.inl (Sum.inr (Sum.inl (J, c))))
    | .stepCommDisjL J j => Sum.inr (Sum.inl (Sum.inr (Sum.inr (J, j))))
    | .stepCommDisjU J a c => Sum.inr (Sum.inr (Sum.inl (Sum.inl (J, a, c))))
    | .stepCommDisjLPre J I k => Sum.inr (Sum.inr (Sum.inl (Sum.inr (J, ⟨I, k⟩))))
    | .stepCommDisjBlk J I r k => Sum.inr (Sum.inr (Sum.inr (Sum.inl (J, I, r, k))))
    | .extraDefLaw e => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))
    | .shortMaskLaw4 I r s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (I, r, s)))))
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl s))) => .scalarSupport s
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (s, c)))) => .scalarCommConst0 s c
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (s, blk)))) => .scalarCommBlock s blk
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr f))) => .rowSupport f
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl f))) => .colSupport f
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr a))) => .stepSingSupport a
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨J, k⟩))) => .stepSplit J k
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr J))) => .stepMultiEnd J
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (J, a)))) => .stepMultiInput J a
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (J, P)))) => .stepCommProj J P
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (J, c)))) => .stepCommAuxR J c
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (J, j)))) => .stepCommDisjL J j
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (J, a, c)))) => .stepCommDisjU J a c
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (J, ⟨I, k⟩)))) => .stepCommDisjLPre J I k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (J, I, r, k)))) => .stepCommDisjBlk J I r k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) => .extraDefLaw e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (I, r, s))))) => .shortMaskLaw4 I r s
  left_inv
    | .scalarSupport _ => rfl | .scalarCommConst0 _ _ => rfl | .scalarCommBlock _ _ => rfl
    | .rowSupport _ => rfl | .colSupport _ => rfl | .stepSingSupport _ => rfl
    | .stepSplit _ _ => rfl | .stepMultiEnd _ => rfl | .stepMultiInput _ _ => rfl
    | .stepCommProj _ _ => rfl | .stepCommAuxR _ _ => rfl | .stepCommDisjL _ _ => rfl
    | .stepCommDisjU _ _ _ => rfl | .stepCommDisjLPre _ _ _ => rfl
    | .stepCommDisjBlk _ _ _ _ => rfl | .extraDefLaw _ => rfl | .shortMaskLaw4 _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl _))) => rfl
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (_, _)))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (_, _)))) => rfl
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr _))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl _))) => rfl
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr _))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨_, _⟩))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (_, _)))) => rfl
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (_, _)))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (_, _)))) => rfl
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (_, _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (_, _, _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (_, ⟨_, _⟩)))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _, _, _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _, _))))) => rfl

instance instFintypeLongStructConst (b : ℕ) : Fintype (LongStructConst b) :=
  Fintype.ofEquiv _ (LongStructConst.equivSum b).symm

/-- `m`-independent test long-law slots (tests (1), extra tests in (2), tests (3)). -/
inductive LongTestConst (b : ℕ) : Type
  | testK (t : TestKIdx)
  | testStepExtraIn (a : Fin 12) (v : InOutsideVertex)
  | testStepExtraOut (a : Fin 12) (w : OutOutsideVertex)
  | testLineBlock (I : LineInterval) (r : Fin b)
  deriving DecidableEq

def LongTestConst.equivSum (b : ℕ) :
    LongTestConst b ≃ (TestKIdx ⊕ (Fin 12 × InOutsideVertex)) ⊕ ((Fin 12 × OutOutsideVertex) ⊕ (LineInterval × Fin b)) where
  toFun
    | .testK t => Sum.inl (Sum.inl t)
    | .testStepExtraIn a v => Sum.inl (Sum.inr (a, v))
    | .testStepExtraOut a w => Sum.inr (Sum.inl (a, w))
    | .testLineBlock I r => Sum.inr (Sum.inr (I, r))
  invFun
    | Sum.inl (Sum.inl t) => .testK t
    | Sum.inl (Sum.inr (a, v)) => .testStepExtraIn a v
    | Sum.inr (Sum.inl (a, w)) => .testStepExtraOut a w
    | Sum.inr (Sum.inr (I, r)) => .testLineBlock I r
  left_inv | .testK _ => rfl | .testStepExtraIn _ _ => rfl | .testStepExtraOut _ _ => rfl | .testLineBlock _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr (_, _)) => rfl
    | Sum.inr (Sum.inl (_, _)) => rfl | Sum.inr (Sum.inr (_, _)) => rfl

instance instFintypeLongTestConst (b : ℕ) : Fintype (LongTestConst b) :=
  Fintype.ofEquiv _ (LongTestConst.equivSum b).symm

/-- Structural long-law slots. -/
abbrev LongStructSlot (b m : ℕ) : Type := LongLawLinM m ⊕ LongStructConst b

/-- Test long-law slots. -/
abbrev LongTestSlot (b m : ℕ) : Type := LongLawM2 m ⊕ LongTestConst b

/-- Complete slot type for long laws (structural + tests, length 6). -/
abbrev LongLawSlot (b m : ℕ) : Type := LongStructSlot b m ⊕ LongTestSlot b m

/-- Quadratic-in-`m` coefficient for long laws (completely independent of `b`). -/
def nLongM2 : ℕ := 12 * Fintype.card InFamBase

/-- Linear-in-`m` + constant bound `n_{long, b}` for long laws. -/
def nLongLin (b : ℕ) : ℕ :=
  (Fintype.card ScalarArrowIdx + Fintype.card StepInterval) * 78 +
  Fintype.card (LongStructConst b) + Fintype.card (LongTestConst b)

lemma card_longLawSlot_le (b m : ℕ) :
    Fintype.card (LongLawSlot b m) ≤ nLongM2 * m ^ 2 + nLongLin b * (m + 1) := by
  have hp := card_posUnitKind_le m
  have hM2 : Fintype.card (LongLawM2 m) ≤ nLongM2 * m ^ 2 := by
    have hcard : Fintype.card (LongLawM2 m) = 12 * (Fintype.card InFamBase * Fintype.card (Tag m)) := by
      simp only [LongLawM2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard, card_tag]
    simp only [nLongM2]
    exact le_of_eq (by ring)
  have hLin : Fintype.card (LongLawLinM m) ≤
      (Fintype.card ScalarArrowIdx + Fintype.card StepInterval) * 78 * m := by
    simp only [LongLawLinM, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : 26 * Fintype.card (PosUnitKind m) ≤ 78 * m := by omega
    calc (Fintype.card ScalarArrowIdx + Fintype.card StepInterval) * (26 * Fintype.card (PosUnitKind m))
        ≤ (Fintype.card ScalarArrowIdx + Fintype.card StepInterval) * (78 * m) := Nat.mul_le_mul_left _ h1
      _ = (Fintype.card ScalarArrowIdx + Fintype.card StepInterval) * 78 * m := by ring
  have hAll : Fintype.card (LongLawSlot b m) =
      Fintype.card (LongLawLinM m) + Fintype.card (LongStructConst b) +
      Fintype.card (LongLawM2 m) + Fintype.card (LongTestConst b) := by
    simp only [LongLawSlot, LongStructSlot, LongTestSlot, Fintype.card_sum]; ring
  rw [hAll]
  set A := (Fintype.card ScalarArrowIdx + Fintype.card StepInterval) * 78
  set C := Fintype.card (LongStructConst b) + Fintype.card (LongTestConst b)
  have hrhs : nLongLin b * (m + 1) = A * m + A + C * m + C := by
    simp only [nLongLin, A, C]; ring
  omega

/-! ### Fixing the concrete parameters `(b₀, m₀)` and tag/row embeddings -/

/-- Choose the row multiplicity first. The spare copy of `m²` absorbs both linear
remainders once `m` is large. Keep the estimates symbolic so checking this arithmetic
never requires evaluating the cardinalities of the finite indexing types. -/
private theorem chooseSizes (a c : ℕ) (tags short long : ℕ → ℕ) :
    ∃ b m : ℕ, 2 ≤ m ∧ tags b + 78 * m ≤ m ^ 2 ∧
      a * m ^ 2 + short b * (m + 1) ≤ b * m ^ 2 ∧
      c * m ^ 2 + long b * (m + 1) ≤ b * m ^ 2 := by
  let b := max a c + 1
  let m := max (tags b + 78) (2 * max (short b) (long b))
  have ht : tags b + 78 ≤ m := le_max_left _ _
  have hl : 2 * max (short b) (long b) ≤ m := le_max_right _ _
  have rows (q r : ℕ) (hq : q ≤ max a c) (hr : r ≤ max (short b) (long b)) :
      q * m ^ 2 + r * (m + 1) ≤ b * m ^ 2 := by
    unfold b
    rw [Nat.succ_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ hq) ?_
    calc
      r * (m + 1) ≤ r * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * r * m := by rw [← Nat.mul_assoc, Nat.mul_comm r]
      _ ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨b, m, by omega, ?_, rows _ _ (le_max_left _ _) (le_max_left _ _),
    rows _ _ (le_max_right _ _) (le_max_right _ _)⟩
  calc
    tags b + 78 * m ≤ tags b * m + 78 * m :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
    _ ≤ m ^ 2 := by rw [← Nat.add_mul, sq]; exact Nat.mul_le_mul_right _ ht

/-- Existence of finite parameters `(b, m)` with `2 ≤ m` such that all named tags fit in `Tag m`
and all short and long laws fit in `b * m ^ 2` rows. -/
theorem exists_params :
    ∃ (b m : ℕ), 2 ≤ m ∧
      Fintype.card (NamedTag b m) ≤ Fintype.card (Tag m) ∧
      Fintype.card (ShortLawSlot b m) ≤ Fintype.card (Fin b × Tag m) ∧
      Fintype.card (LongLawSlot b m) ≤ Fintype.card (Fin b × Tag m) := by
  obtain ⟨b, m, h, ht, hs, hl⟩ := chooseSizes nShortM2 nLongM2
    (fun b ↦ tagBoundC0 + tagBoundC1 * b) nShortLin nLongLin
  refine ⟨b, m, h, ?_⟩
  rw [card_tag, Fintype.card_prod, Fintype.card_fin, card_tag]
  exact ⟨(card_namedTag_le b m).trans ht, (card_shortLawSlot_le b m).trans hs,
    (card_longLawSlot_le b m).trans hl⟩

/-- Fixed block count `b₀` (opaque to kernel reduction). -/
noncomputable def b₀ : ℕ := Classical.choose exists_params

/-- Fixed tensor-factor dimension `m₀` (opaque to kernel reduction). -/
noncomputable def m₀ : ℕ := Classical.choose (Classical.choose_spec exists_params)

lemma params_spec :
    2 ≤ m₀ ∧
    Fintype.card (NamedTag b₀ m₀) ≤ Fintype.card (Tag m₀) ∧
    Fintype.card (ShortLawSlot b₀ m₀) ≤ Fintype.card (Fin b₀ × Tag m₀) ∧
    Fintype.card (LongLawSlot b₀ m₀) ≤ Fintype.card (Fin b₀ × Tag m₀) :=
  Classical.choose_spec (Classical.choose_spec exists_params)

lemma two_le_m₀ : 2 ≤ m₀ := params_spec.1

lemma m₀_pos : 0 < m₀ := by have := two_le_m₀; omega

lemma card_hIdx_m₀_ge : 24 ≤ m₀ ^ 26 := by
  have h2 : 2 ≤ m₀ := two_le_m₀
  calc
    24 ≤ 2 ^ 5 := by decide
    _ ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 26)
    _ ≤ m₀ ^ 26 := Nat.pow_le_pow_left h2 26

lemma card_namedTag_m₀_le : Fintype.card (NamedTag b₀ m₀) ≤ Fintype.card (Tag m₀) :=
  params_spec.2.1

lemma card_shortLawSlot_m₀_le :
    Fintype.card (ShortLawSlot b₀ m₀) ≤ Fintype.card (Fin b₀ × Tag m₀) :=
  params_spec.2.2.1

lemma card_longLawSlot_m₀_le :
    Fintype.card (LongLawSlot b₀ m₀) ≤ Fintype.card (Fin b₀ × Tag m₀) :=
  params_spec.2.2.2

/-- Helper: build an injection `α ↪ β` sending `a₀ ↦ b₀` whenever `card α ≤ card β`. -/
noncomputable def exists_embedding_pointed {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (h : Fintype.card α ≤ Fintype.card β) :
    { e : α ↪ β // e a₀ = b₀ } := by
  have hsub : Fintype.card { a : α // a ≠ a₀ } ≤ Fintype.card { b : β // b ≠ b₀ } := by
    have ha : Fintype.card { a : α // a ≠ a₀ } + 1 = Fintype.card α := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
      omega
    have hb : Fintype.card { b : β // b ≠ b₀ } + 1 = Fintype.card β := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨b₀⟩
      omega
    omega
  let e' : { a : α // a ≠ a₀ } ↪ { b : β // b ≠ b₀ } :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hsub)
  have hinj : Function.Injective (fun a ↦ if ha : a = a₀ then b₀ else (e' ⟨a, ha⟩).1) := by
    intro x y hxy
    by_cases hx : x = a₀ <;> by_cases hy : y = a₀
    · rw [hx, hy]
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact absurd hxy.symm (e' ⟨y, hy⟩).2
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact absurd hxy (e' ⟨x, hx⟩).2
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (e'.injective (Subtype.ext hxy))
  exact ⟨⟨_, hinj⟩, by simp⟩

/-- Fixed injection `namedTagEmb : NamedTag b₀ m₀ ↪ Tag m₀` sending `u ↦ tagZero m₀_pos`. -/
noncomputable def namedTagEmb : NamedTag b₀ m₀ ↪ Tag m₀ := by
  classical
  exact (exists_embedding_pointed (Sum.inl NamedTagConst0.u) (tagZero m₀_pos) card_namedTag_m₀_le).1

@[simp]
lemma namedTagEmb_u : namedTagEmb (Sum.inl NamedTagConst0.u) = tagZero m₀_pos := by
  classical
  unfold namedTagEmb
  exact (exists_embedding_pointed (Sum.inl NamedTagConst0.u) (tagZero m₀_pos) card_namedTag_m₀_le).2

/-- Decode a tag `y : Tag m₀` into `Option (NamedTag b₀ m₀)` (returning `none` for unused tags). -/
noncomputable def decodeTag (y : Tag m₀) : Option (NamedTag b₀ m₀) := by
  classical
  exact if h : ∃ t : NamedTag b₀ m₀, namedTagEmb t = y then some (Classical.choose h) else none

@[simp]
lemma decodeTag_namedTagEmb (t : NamedTag b₀ m₀) : decodeTag (namedTagEmb t) = some t := by
  classical
  unfold decodeTag
  split_ifs with hex
  · exact congrArg some (namedTagEmb.injective (Classical.choose_spec hex))
  · exact absurd ⟨t, rfl⟩ hex

lemma decodeTag_eq_some_iff {y : Tag m₀} {t : NamedTag b₀ m₀} :
    decodeTag y = some t ↔ namedTagEmb t = y := by
  constructor
  · intro h
    classical
    unfold decodeTag at h
    split_ifs at h with hex
    · have ht := Option.some.inj h
      rw [← ht]
      exact Classical.choose_spec hex
  · rintro rfl; exact decodeTag_namedTagEmb t

lemma decodeTag_eq_none_iff {y : Tag m₀} :
    decodeTag y = none ↔ ∀ t : NamedTag b₀ m₀, namedTagEmb t ≠ y := by
  classical
  unfold decodeTag
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]; exact hex
  · simp only [true_iff]; intro t ht; exact hex ⟨t, ht⟩

/-- Whether a tag `y : Tag m₀` is unused (not in the image of `namedTagEmb`). -/
noncomputable def isUnusedTag (y : Tag m₀) : Bool := (decodeTag y).isNone

/-- Whether a tag `y : Tag m₀` is a constant tag (including `u`, `Z_v`, named constants, and unused tags). -/
noncomputable def isConstTag (y : Tag m₀) : Bool :=
  match decodeTag y with
  | none => true
  | some t => t.isConstant

/-- Whether a tag `y : Tag m₀` is a uniform constant tag (every constant tag except `Z_v`). -/
noncomputable def isUniformConstTag (y : Tag m₀) : Bool :=
  match decodeTag y with
  | none => true
  | some t => t.isUniformConst

/-- Convenience tag constructors for `m₀`. -/
noncomputable def tagU : Tag m₀ := tagZero m₀_pos
noncomputable def tagD (p : Fin 26) (i : Fin m₀) : Tag m₀ := namedTagEmb (Sum.inr (Sum.inl (p, .d i)))
noncomputable def tagX (p : Fin 26) (i : Fin m₀) : Tag m₀ :=
  if h : i.val = 0 then tagD p ⟨0, m₀_pos⟩ else namedTagEmb (Sum.inr (Sum.inl (p, .x ⟨i, h⟩)))
noncomputable def tagF (p : Fin 26) (i : Fin m₀) : Tag m₀ :=
  if h : i.val = 0 then tagD p ⟨0, m₀_pos⟩ else namedTagEmb (Sum.inr (Sum.inl (p, .f ⟨i, h⟩)))
noncomputable def tagPosUnit (p : Fin 26) (u : PosUnitKind m₀) : Tag m₀ :=
  namedTagEmb (Sum.inr (Sum.inl (p, u)))
noncomputable def tagProj (P : ProjTag) : Tag m₀ := namedTagEmb (Sum.inl (.proj P))
noncomputable def tagAllProj : AllProjTag → Tag m₀
  | Sum.inl p => tagD p ⟨0, m₀_pos⟩
  | Sum.inr P => tagProj P
noncomputable def tagMoveOpPre (idx : Fin 22) (k : Fin 5) : Tag m₀ :=
  namedTagEmb (Sum.inl (.moveOpPre idx k))
noncomputable def tagMoveOp (idx : Fin 22) : Tag m₀ := tagMoveOpPre idx ⟨4, by decide⟩
noncomputable def tagLabelProj (v : Vertex) : Tag m₀ := namedTagEmb (Sum.inl (.labelProj v))
noncomputable def tagOpL (j : Fin 24) : Tag m₀ := namedTagEmb (Sum.inl (.opL j))
noncomputable def tagOpR (c : Fin 2) : Tag m₀ := namedTagEmb (Sum.inl (.opR c))
noncomputable def tagOpRFull : Tag m₀ := namedTagEmb (Sum.inl .opRFull)
noncomputable def tagOpU (a : Fin 12) (c : Fin 2) : Tag m₀ := namedTagEmb (Sum.inl (.opU a c))
noncomputable def tagOpUSlot (a : Fin 12) : Tag m₀ := namedTagEmb (Sum.inl (.opUSlot a))
noncomputable def tagOpLPrefix (I : LineInterval) (k : Fin (2 * I.1.len)) : Tag m₀ :=
  namedTagEmb (Sum.inl (.opLPrefix I k))
noncomputable def tagOpLInterval (I : LineInterval) : Tag m₀ :=
  tagOpLPrefix I ⟨2 * I.1.len - 1, by have := I.1.hpos; omega⟩
noncomputable def tagBlock (I : LineInterval) (r : Fin b₀) (k : BlockKind) : Tag m₀ :=
  namedTagEmb (Sum.inr (Sum.inr (r, Sum.inl (I, k))))
noncomputable def tagMaskZ (I : LineInterval) (r : Fin b₀) (s : Bool) : Tag m₀ :=
  tagBlock I r (.maskZ s)
noncomputable def tagBlockQ (I : LineInterval) (r : Fin b₀) : Tag m₀ :=
  tagBlock I r .blockQ
noncomputable def tagMinorR0 (J : MultiInterval) : Tag m₀ := namedTagEmb (Sum.inl (.minorR0 J))
noncomputable def tagMinorN (J : MultiInterval) : Tag m₀ := namedTagEmb (Sum.inl (.minorN J))
noncomputable def tagMinor (J : MultiInterval) (sub : StackSub J) (r : Fin b₀) (k : MinorKind) :
    Tag m₀ :=
  namedTagEmb (Sum.inr (Sum.inr (r, Sum.inr ⟨J, sub, k⟩)))
noncomputable def tagScalar (s : ScalarArrowIdx) : Tag m₀ := namedTagEmb (Sum.inl (.scalarVar s))
noncomputable def tagRow (f : InFamIdx) : Tag m₀ := namedTagEmb (Sum.inl (.rowVar f))
noncomputable def tagCol (f : OutFamIdx) : Tag m₀ := namedTagEmb (Sum.inl (.colVar f))
noncomputable def tagStep (J : StepInterval) : Tag m₀ := namedTagEmb (Sum.inl (.stepVar J))
noncomputable def tagExtra (e : ExtraDefIdx) : Tag m₀ := namedTagEmb (Sum.inl (.extraDef e))

lemma tagX_injective (p : Fin 26) : Function.Injective (tagX p) := by
  intro i j hij
  unfold tagX at hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (by omega)
  · simp only [hi, hj, ↓reduceDIte, tagD] at hij
    have := namedTagEmb.injective hij; cases this
  · simp only [hi, hj, ↓reduceDIte, tagD] at hij
    have := namedTagEmb.injective hij; cases this
  · simp only [hi, hj, ↓reduceDIte] at hij
    have := namedTagEmb.injective hij
    cases this; rfl

lemma tagF_injective (p : Fin 26) : Function.Injective (tagF p) := by
  intro i j hij
  unfold tagF at hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (by omega)
  · simp only [hi, hj, ↓reduceDIte, tagD] at hij
    have := namedTagEmb.injective hij; cases this
  · simp only [hi, hj, ↓reduceDIte, tagD] at hij
    have := namedTagEmb.injective hij; cases this
  · simp only [hi, hj, ↓reduceDIte] at hij
    have := namedTagEmb.injective hij
    cases this; rfl

lemma tagD_injective (p : Fin 26) : Function.Injective (tagD p) := fun _ _ h ↦ by
  have := namedTagEmb.injective h; cases this; rfl

lemma tagX_ne_tagU (p : Fin 26) (i : Fin m₀) : tagX p i ≠ tagU := by
  rw [tagU, ← namedTagEmb_u]
  unfold tagX
  split_ifs <;> intro h <;> exact absurd (namedTagEmb.injective h) (by simp)

lemma tagF_ne_tagU (p : Fin 26) (i : Fin m₀) : tagF p i ≠ tagU := by
  rw [tagU, ← namedTagEmb_u]
  unfold tagF
  split_ifs <;> intro h <;> exact absurd (namedTagEmb.injective h) (by simp)

lemma tagD_ne_tagU (p : Fin 26) (i : Fin m₀) : tagD p i ≠ tagU := by
  rw [tagU, ← namedTagEmb_u]; intro h
  exact absurd (namedTagEmb.injective h) (by simp)

/-- Fixed row embedding `shortLawEmb : ShortLawSlot b₀ m₀ ↪ Fin b₀ × Tag m₀`. -/
noncomputable def shortLawEmb : ShortLawSlot b₀ m₀ ↪ Fin b₀ × Tag m₀ :=
  Classical.choice (Function.Embedding.nonempty_of_card_le card_shortLawSlot_m₀_le)

/-- Fixed row embedding `longLawEmb : LongLawSlot b₀ m₀ ↪ Fin b₀ × Tag m₀`. -/
noncomputable def longLawEmb : LongLawSlot b₀ m₀ ↪ Fin b₀ × Tag m₀ :=
  Classical.choice (Function.Embedding.nonempty_of_card_le card_longLawSlot_m₀_le)

/-- Decode `(r, y)` in the short-law table into `Option (ShortLawSlot b₀ m₀)`. -/
noncomputable def decodeShortRow (r : Fin b₀) (y : Tag m₀) : Option (ShortLawSlot b₀ m₀) := by
  classical
  exact if h : ∃ s : ShortLawSlot b₀ m₀, shortLawEmb s = (r, y) then some (Classical.choose h) else none

@[simp]
lemma decodeShortRow_shortLawEmb (s : ShortLawSlot b₀ m₀) :
    decodeShortRow (shortLawEmb s).1 (shortLawEmb s).2 = some s := by
  classical
  unfold decodeShortRow
  split_ifs with hex
  · exact congrArg some (shortLawEmb.injective (Classical.choose_spec hex))
  · exact absurd ⟨s, rfl⟩ hex

/-- Decode `(r, y)` in the long-law table into `Option (LongLawSlot b₀ m₀)`. -/
noncomputable def decodeLongRow (r : Fin b₀) (y : Tag m₀) : Option (LongLawSlot b₀ m₀) := by
  classical
  exact if h : ∃ s : LongLawSlot b₀ m₀, longLawEmb s = (r, y) then some (Classical.choose h) else none

@[simp]
lemma decodeLongRow_longLawEmb (s : LongLawSlot b₀ m₀) :
    decodeLongRow (longLawEmb s).1 (longLawEmb s).2 = some s := by
  classical
  unfold decodeLongRow
  split_ifs with hex
  · exact congrArg some (longLawEmb.injective (Classical.choose_spec hex))
  · exact absurd ⟨s, rfl⟩ hex

end GorensteinSymmetry.Part1
