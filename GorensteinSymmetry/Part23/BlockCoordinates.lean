module

public import GorensteinSymmetry.Part23.ProjectiveSubstitution

/-! # Common and extra coordinates of a substituted vertex
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

/-- The 22 distinguished common coordinates at `c = line 1`:
`0 ↦ exchCoord`, `1 ↦ xCoord`, `2 ↦ sLCoord`, `3 ↦ sRCoord`, `4 ↦ bLCoord`, `5 ↦ bRCoord`,
`6..21 ↦ D`. -/
structure SpecialCoords (m : ℕ) where
  cCoord : Fin 22 → CommonIdx m cVtx
  cCoord_inj : Function.Injective cCoord

namespace SpecialCoords

variable {m : ℕ} (C : SpecialCoords m)

def exchCoord : CommonIdx m cVtx := C.cCoord ⟨0, by decide⟩
def xCoord : CommonIdx m cVtx := C.cCoord ⟨1, by decide⟩
def sLCoord : CommonIdx m cVtx := C.cCoord ⟨2, by decide⟩
def sRCoord : CommonIdx m cVtx := C.cCoord ⟨3, by decide⟩
def bLCoord : CommonIdx m cVtx := C.cCoord ⟨4, by decide⟩
def bRCoord : CommonIdx m cVtx := C.cCoord ⟨5, by decide⟩
def dCoord (i : Fin 16) : CommonIdx m cVtx := C.cCoord ⟨i.val + 6, by omega⟩

/-- The original `t`-coordinate in `CoordIndex m`. -/
def tIdx : CoordIndex m := ⟨⟨Vertex.t, t_ne_p⟩, ()⟩

/-- The exchanged index in `CoordIndex m` (at `c` on label `p`, and at `a` on label `a ≠ p`). -/
def exchIdx : CoordIndex m := ⟨⟨cVtx, cVtx_ne_p⟩, C.exchCoord⟩

def xIdx : CoordIndex m := ⟨⟨cVtx, cVtx_ne_p⟩, C.xCoord⟩
def sLIdx : CoordIndex m := ⟨⟨cVtx, cVtx_ne_p⟩, C.sLCoord⟩
def sRIdx : CoordIndex m := ⟨⟨cVtx, cVtx_ne_p⟩, C.sRCoord⟩
def bLIdx : CoordIndex m := ⟨⟨cVtx, cVtx_ne_p⟩, C.bLCoord⟩
def bRIdx : CoordIndex m := ⟨⟨cVtx, cVtx_ne_p⟩, C.bRCoord⟩
def dIdx (i : Fin 16) : CoordIndex m := ⟨⟨cVtx, cVtx_ne_p⟩, C.dCoord i⟩

/-- Physical coordinate `FullCoord m` of common index `y : CoordIndex m` on old label `a`,
after exchanging `exchIdx` with the original extra coordinate at label `a ≠ p`. -/
def physPos (a : Vertex) (y : CoordIndex m) : FullCoord m :=
  if h : a ≠ Vertex.p ∧ y = C.exchIdx then
    ⟨a, a, .extra rfl h.1⟩
  else
    ⟨y.1.1, a, .common y.2⟩

/-- Physical coordinate `FullCoord m` of the new extra coordinate on old label `a ≠ p`,
always located at vertex `c = line 1` with coordinate `.common exchCoord`. -/
def extraPos (a : Vertex) (_ha : a ≠ Vertex.p) : FullCoord m :=
  ⟨cVtx, a, .common C.exchCoord⟩

lemma physPos_fst_ne_p (a : Vertex) (y : CoordIndex m) : (C.physPos a y).1 ≠ Vertex.p := by
  unfold physPos
  split_ifs with h
  · exact h.1
  · exact y.1.2

lemma physPos_label (a : Vertex) (y : CoordIndex m) : (C.physPos a y).2.1 = a := by
  unfold physPos
  by_cases h : a ≠ Vertex.p ∧ y = C.exchIdx
  · rw [dite_eq_left_of_eq_true (eq_true h)]
  · rw [dite_eq_right_of_eq_false (eq_false h)]

lemma extraPos_fst_ne_p (a : Vertex) (ha : a ≠ Vertex.p) : (C.extraPos a ha).1 ≠ Vertex.p :=
  cVtx_ne_p

lemma physPos_ne_extraPos (a b : Vertex) (hb : b ≠ Vertex.p) (y : CoordIndex m) :
    C.physPos a y ≠ C.extraPos b hb := by
  intro heq
  have hab : a = b := by
    have := congrArg (fun x : FullCoord m ↦ x.2.1) heq
    simpa [physPos_label, extraPos] using this
  subst hab
  unfold physPos extraPos at heq
  split_ifs at heq with h
  · have h1 : a = cVtx := congrArg Sigma.fst heq
    subst h1
    have h3 : (CoordIdx.extra rfl h.1 : CoordIdx m cVtx cVtx) = .common C.exchCoord :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).2
    cases h3
  · have hv : y.1.1 = cVtx := congrArg Sigma.fst heq
    rcases y with ⟨⟨v, hv_ne⟩, coord⟩
    dsimp only at hv heq
    subst hv
    have hc : (CoordIdx.common coord : CoordIdx m cVtx a) = .common C.exchCoord :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).2
    cases hc
    exact h ⟨hb, rfl⟩

lemma physPos_inj {a₁ a₂ : Vertex} {y₁ y₂ : CoordIndex m}
    (h : C.physPos a₁ y₁ = C.physPos a₂ y₂) : a₁ = a₂ ∧ y₁ = y₂ := by
  have ha : a₁ = a₂ := by
    have := congrArg (fun x : FullCoord m ↦ x.2.1) h
    simpa [physPos_label] using this
  subst ha
  refine ⟨rfl, ?_⟩
  unfold physPos at h
  split_ifs at h with h1 h2 h2
  · exact h1.2.trans h2.2.symm
  · have hv : a₁ = y₂.1.1 := congrArg Sigma.fst h
    rcases y₂ with ⟨⟨v₂, hv₂⟩, c₂⟩
    dsimp only at hv h
    subst hv
    have hc : (CoordIdx.extra rfl h1.1 : CoordIdx m a₁ a₁) = .common c₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
    cases hc
  · have hv : y₁.1.1 = a₁ := congrArg Sigma.fst h
    rcases y₁ with ⟨⟨v₁, hv₁⟩, c₁⟩
    dsimp only at hv h
    subst hv
    have hc : (CoordIdx.common c₁ : CoordIdx m v₁ v₁) = .extra rfl h2.1 :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
    cases hc
  · rcases y₁ with ⟨⟨v₁, hv₁⟩, c₁⟩
    rcases y₂ with ⟨⟨v₂, hv₂⟩, c₂⟩
    have hv : v₁ = v₂ := congrArg Sigma.fst h
    subst hv
    have hc : (CoordIdx.common c₁ : CoordIdx m v₁ a₁) = .common c₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
    cases hc
    rfl

/-- Every `FullCoord m` at a vertex `v ≠ p` is either `physPos a y` for a unique `y : CoordIndex m`
or (when `a ≠ p`) `extraPos a ha`. -/
def classifyNonP (a : Vertex) :
    (Σ v : NonP, CoordIdx m v.1 a) ≃ CoordIndex m ⊕ { _u : Unit // a ≠ Vertex.p } where
  toFun := fun ⟨v, α⟩ ↦
    match α with
    | .common h =>
      if hcond : a ≠ Vertex.p ∧ (⟨v, h⟩ : CoordIndex m) = C.exchIdx then
        .inr ⟨(), hcond.1⟩
      else
        .inl ⟨v, h⟩
    | .extra _ _ => .inl C.exchIdx
  invFun := fun
    | .inl y =>
      if h : a ≠ Vertex.p ∧ y = C.exchIdx then
        ⟨⟨a, h.1⟩, .extra rfl h.1⟩
      else
        ⟨y.1, .common y.2⟩
    | .inr ⟨(), _⟩ => ⟨⟨cVtx, cVtx_ne_p⟩, .common C.exchCoord⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, α⟩
    cases α with
    | common h =>
      dsimp only
      split_ifs with hcond
      · rcases hcond with ⟨_, heq⟩
        have hv' : v = cVtx := congrArg (fun y : CoordIndex m ↦ y.1.1) heq
        subst hv'
        have hh : h = C.exchCoord := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        subst hh; rfl
      · dsimp only
        rw [dite_eq_right (fun h' ↦ absurd h' hcond)]
    | extra hva hvp =>
      dsimp only at hva hvp ⊢
      cases hva
      rw [dite_eq_left_of_eq_true (eq_true ⟨hvp, rfl⟩)]
  right_inv := by
    rintro (y | ⟨⟨⟩, ha⟩)
    · dsimp only
      by_cases h : a ≠ Vertex.p ∧ y = C.exchIdx
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        exact congrArg Sum.inl h.2.symm
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        exact dite_eq_right_of_eq_false (eq_false h)
    · dsimp only
      exact dite_eq_left_of_eq_true (eq_true ⟨ha, rfl⟩)

/-- The 7 set-aside indices of `I`: `tIdx, exchIdx, xIdx, sLIdx, sRIdx, bLIdx, bRIdx`. -/
def setAside : Fin 7 → CoordIndex m
  | ⟨0, _⟩ => tIdx
  | ⟨1, _⟩ => C.exchIdx
  | ⟨2, _⟩ => C.xIdx
  | ⟨3, _⟩ => C.sLIdx
  | ⟨4, _⟩ => C.sRIdx
  | ⟨5, _⟩ => C.bLIdx
  | ⟨6, _⟩ => C.bRIdx

lemma setAside_ne_dIdx (i : Fin 7) (j : Fin 16) : C.setAside i ≠ C.dIdx j := by
  fin_cases i
  · intro h
    have := congrArg (fun y : CoordIndex m ↦ y.1.1) h
    exact cVtx_ne_t this.symm
  all_goals
    intro h
    have hc : C.cCoord _ = C.cCoord ⟨j.val + 6, by omega⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hfin := C.cCoord_inj hc
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega

lemma setAside_inj : Function.Injective C.setAside := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso; have := congrArg (fun y : CoordIndex m ↦ y.1.1) hij; exact cVtx_ne_t this.symm)
    | (exfalso; have := congrArg (fun y : CoordIndex m ↦ y.1.1) hij; exact cVtx_ne_t this)
    | (exfalso
       have hc : C.cCoord _ = C.cCoord _ := eq_of_heq (Sigma.mk.inj_iff.mp hij).2
       have hval := congrArg Fin.val (C.cCoord_inj hc)
       simp at hval)

lemma dIdx_inj : Function.Injective C.dIdx := by
  intro i j hij
  have hc : C.cCoord ⟨i.val + 6, by omega⟩ = C.cCoord ⟨j.val + 6, by omega⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp hij).2
  have hval := congrArg Fin.val (C.cCoord_inj hc)
  dsimp at hval
  ext; omega

/-- The remaining common indices `I' = I \ (setAside ∪ D)`. -/
def IPrime : Type :=
  { y : CoordIndex m // (∀ i : Fin 7, y ≠ C.setAside i) ∧ (∀ j : Fin 16, y ≠ C.dIdx j) }

instance : DecidableEq C.IPrime := inferInstanceAs (DecidableEq (Subtype _))
instance : Fintype C.IPrime := inferInstanceAs (Fintype (Subtype _))

/-- `I'` is always nonempty: vertex `o` (`≠ p, c, t`) provides an element. -/
def oIPrime : C.IPrime :=
  ⟨⟨⟨Vertex.o, o_ne_p⟩, ()⟩,
    fun i h ↦ by
      have hv := congrArg (fun y : CoordIndex m ↦ y.1.1) h
      fin_cases i <;> simp [setAside, tIdx, exchIdx, xIdx, sLIdx, sRIdx, bLIdx, bRIdx, cVtx] at hv,
    fun j h ↦ by
      have hv := congrArg (fun y : CoordIndex m ↦ y.1.1) h
      simp [dIdx, cVtx] at hv⟩

lemma card_IPrime_pos : 0 < Fintype.card C.IPrime :=
  Fintype.card_pos_iff.mpr ⟨C.oIPrime⟩

/-- When `2 ≤ m`, there exists a `SpecialCoords m` (22 distinct basis vectors of `HIdx m`). -/
def ofTwoLe {m : ℕ} (hm : 2 ≤ m) : SpecialCoords m where
  cCoord n :=
    (fun k : Fin 12 ↦
      if k.val < 5 then
        (⟨(n.val / 2 ^ k.val) % 2, lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hm⟩,
         ⟨0, by omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩),
     (⟨0, by omega⟩, ⟨0, by omega⟩))
  cCoord_inj i j hij := by
    have hbit : ∀ k : Fin 5, (i.val / 2 ^ k.val) % 2 = (j.val / 2 ^ k.val) % 2 := by
      intro k
      have h1 := congrFun (congrArg Prod.fst hij) ⟨k.val, by omega⟩
      have hk : k.val < 5 := k.isLt
      simp only [hk, ↓reduceIte] at h1
      exact congrArg Fin.val (congrArg Prod.fst h1)
    have h0 := hbit ⟨0, by decide⟩
    have h1 := hbit ⟨1, by decide⟩
    have h2 := hbit ⟨2, by decide⟩
    have h3 := hbit ⟨3, by decide⟩
    have h4 := hbit ⟨4, by decide⟩
    dsimp at h0 h1 h2 h3 h4
    ext
    omega

end SpecialCoords

/-- Matrix `f[y]` placing the old path `f ∈ e_p * A` at output coordinate `y : CoordIndex m`
on each old label `i`, with input `pPos p`. -/
def placeAt {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) {m : ℕ} (C : SpecialCoords m)
    (f : A) (y : CoordIndex m) : Matrix (FullCoord m) (FullCoord m) A :=
  fun c₁ c₂ ↦
    if c₁ = pPos m Vertex.p ∧ c₂ = C.physPos c₂.2.1 y then f * E.e c₂.2.1 else 0

lemma placeAt_zero {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) {m : ℕ} (C : SpecialCoords m) (y : CoordIndex m) :
    placeAt E C 0 y = 0 := by
  ext c₁ c₂; simp [placeAt]

lemma placeAt_add {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) {m : ℕ} (C : SpecialCoords m) (f₁ f₂ : A) (y : CoordIndex m) :
    placeAt E C (f₁ + f₂) y = placeAt E C f₁ y + placeAt E C f₂ y := by
  ext c₁ c₂; simp only [placeAt, Matrix.add_apply]; split_ifs <;> simp [_root_.add_mul]

lemma placeAt_smul {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) {m : ℕ} (C : SpecialCoords m) (c : k) (f : A) (y : CoordIndex m) :
    placeAt E C (c • f) y = c • placeAt E C f y := by
  ext c₁ c₂; simp only [placeAt, Matrix.smul_apply]; split_ifs <;> simp

end GorensteinSymmetry.Part23
