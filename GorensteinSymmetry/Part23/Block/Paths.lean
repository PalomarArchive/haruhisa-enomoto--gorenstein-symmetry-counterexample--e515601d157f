module

public import GorensteinSymmetry.Part23.BlockInput

/-! # Extra summands and the scalar units of the path construction
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

/-- Specification of `B` copies of `W₊ = ⨁_{i ≠ p} [p, i]`. -/
@[reducible] def WPlusSpec (B : ℕ) : ProjSpec where
  Idx := Fin B × NonP
  src _ := Vertex.p
  tgt x := x.2.1

/-- Specification of `B` copies of `H₊ = ⨁_{j ≠ p} [j, p]`. -/
@[reducible] def HPlusSpec (B : ℕ) : ProjSpec where
  Idx := Fin B × NonP
  src x := x.2.1
  tgt _ := Vertex.p

/-- Specification of the common positions of `Γ(W₊(B))` and `Γ(H₊(B))`:
`(copy, a, b, y)` representing `[a, b]` at copy `u ∈ Fin B` and common index `y ∈ I`. -/
@[reducible] def CommonSpec (m B : ℕ) : ProjSpec where
  Idx := Fin B × Vertex × Vertex × CoordIndex m
  src x := x.2.1
  tgt x := x.2.2.1

/-- Specification of the isolated extra-to-extra positions of `Γ(W₊(B))` and `Γ(H₊(B))`:
`(copy, a ≠ p, b ≠ p)` representing `[a, b]`. -/
@[reducible] def ExtraExtraSpec (B : ℕ) : ProjSpec where
  Idx := Fin B × NonP × NonP
  src x := x.2.1.1
  tgt x := x.2.2.1

/-- Coordinate choice for `i → t` (identity when `i = t`, scalar unit `unitToT` when `i ≠ t`). -/
inductive LChoice (m : ℕ) : Vertex → Type
  | idT : LChoice m Vertex.t
  | toT {i : Vertex} (hi : i ≠ Vertex.t) (l : Vertex) (α : CoordIdx m i l) : LChoice m i
  deriving DecidableEq

/-- Coordinate choice for `p → j` (identity when `j = p`, scalar unit `unitFromP` when `j ≠ p`). -/
inductive RChoice (m : ℕ) : Vertex → Type
  | idP : RChoice m Vertex.p
  | fromP {j : Vertex} (hj : j ≠ Vertex.p) (l : Vertex) (β : CoordIdx m j l) : RChoice m j
  deriving DecidableEq

instance instFintypeLChoice (m : ℕ) (i : Vertex) : Fintype (LChoice m i) := by
  by_cases h : i = Vertex.t
  · subst h
    exact Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .idT
        invFun := fun _ ↦ ()
        left_inv := fun () ↦ rfl
        right_inv := fun x ↦ by cases x with | idT => rfl | toT hi _ _ => exact absurd rfl hi }
  · exact Fintype.ofEquiv (Σ l : Vertex, CoordIdx m i l)
      { toFun := fun p ↦ .toT h p.1 p.2
        invFun := fun x ↦ by
          cases x with
          | idT => exact absurd rfl h
          | toT _ l α => exact ⟨l, α⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          cases x with
          | idT => exact absurd rfl h
          | toT _ _ _ => rfl }

instance instFintypeRChoice (m : ℕ) (j : Vertex) : Fintype (RChoice m j) := by
  by_cases h : j = Vertex.p
  · subst h
    exact Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .idP
        invFun := fun _ ↦ ()
        left_inv := fun () ↦ rfl
        right_inv := fun x ↦ by cases x with | idP => rfl | fromP hj _ _ => exact absurd rfl hj }
  · exact Fintype.ofEquiv (Σ l : Vertex, CoordIdx m j l)
      { toFun := fun p ↦ .fromP h p.1 p.2
        invFun := fun x ↦ by
          cases x with
          | idP => exact absurd rfl h
          | fromP _ l β => exact ⟨l, β⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          cases x with
          | idP => exact absurd rfl h
          | fromP _ _ _ => rfl }

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Individual common scalar unit `g_{y, a} : p → (physPos a y).1` for `y ∈ I`, label `a`. -/
def gElem (y : CoordIndex I.m) (a : Vertex) : I.A :=
  if h : a ≠ Vertex.p ∧ y = I.coords.exchIdx then
    I.unitFromP a h.1 a (.extra rfl h.1)
  else
    I.unitFromP y.1.1 y.1.2 a (.common y.2)

/-- Common scalar-unit tuple `g_y = ∑_a g_{y, a} ∈ e_p * A * (1 - e_p)`. -/
def gPath (y : CoordIndex I.m) : I.A :=
  ∑ a : Vertex, I.gElem y a

/-- New-extra scalar-unit path `E : p → c`. -/
def ePath : I.A :=
  ∑ i : NonP, I.unitFromP cVtx cVtx_ne_p i.1 (.common I.coords.exchCoord)

/-- The `k`-linear span of `{g_{y, a}} ∪ {q_α} ∪ {E}` allowed in the `l, r` prescriptions. -/
def allowedSpan : Submodule k I.A :=
  Submodule.span k
    (Set.range (fun p : CoordIndex I.m × Vertex ↦ I.gElem p.1 p.2) ∪
     Set.range I.qArrow ∪ {I.ePath})

lemma gElem_mem_allowedSpan (y : CoordIndex I.m) (a : Vertex) : I.gElem y a ∈ I.allowedSpan :=
  Submodule.subset_span (Or.inl (Or.inl ⟨(y, a), rfl⟩))

lemma gPath_mem_allowedSpan (y : CoordIndex I.m) : I.gPath y ∈ I.allowedSpan :=
  Submodule.sum_mem _ fun a _ ↦ I.gElem_mem_allowedSpan y a

lemma qArrow_mem_allowedSpan (α : I.ArrowIdx) : I.qArrow α ∈ I.allowedSpan :=
  Submodule.subset_span (Or.inl (Or.inr ⟨α, rfl⟩))

lemma ePath_mem_allowedSpan : I.ePath ∈ I.allowedSpan :=
  Submodule.subset_span (Or.inr rfl)

private lemma unitFromP_corner_left (v : Vertex) (hv : v ≠ Vertex.p) (i : Vertex)
    (α : CoordIdx I.m v i) :
    I.idemp.e Vertex.p * I.unitFromP v hv i α = I.unitFromP v hv i α := by
  have h := I.unitFromP_corner v hv i α
  calc
    I.idemp.e Vertex.p * I.unitFromP v hv i α
        = I.idemp.e Vertex.p * (I.idemp.e Vertex.p * I.unitFromP v hv i α * I.idemp.e v) := by
            rw [h]
    _ = (I.idemp.e Vertex.p * I.idemp.e Vertex.p) * I.unitFromP v hv i α * I.idemp.e v := by
            simp only [_root_.mul_assoc]
    _ = I.unitFromP v hv i α := by rw [I.idemp.e_mul_self, h]

private lemma unitFromP_mul_ep (v : Vertex) (hv : v ≠ Vertex.p) (i : Vertex)
    (α : CoordIdx I.m v i) :
    I.unitFromP v hv i α * I.idemp.e Vertex.p = 0 := by
  have h := I.unitFromP_corner v hv i α
  calc
    I.unitFromP v hv i α * I.idemp.e Vertex.p
        = (I.idemp.e Vertex.p * I.unitFromP v hv i α * I.idemp.e v) * I.idemp.e Vertex.p := by
            rw [h]
    _ = I.idemp.e Vertex.p * I.unitFromP v hv i α * (I.idemp.e v * I.idemp.e Vertex.p) := by
            simp only [_root_.mul_assoc]
    _ = 0 := by rw [I.idemp.e_mul_of_ne hv, mul_zero]

lemma gElem_corner_left (y : CoordIndex I.m) (a : Vertex) :
    I.idemp.e Vertex.p * I.gElem y a = I.gElem y a := by
  unfold gElem
  by_cases h : a ≠ Vertex.p ∧ y = I.coords.exchIdx
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact I.unitFromP_corner_left a h.1 a (.extra rfl h.1)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact I.unitFromP_corner_left y.1.1 y.1.2 a (.common y.2)

lemma gElem_mul_ep (y : CoordIndex I.m) (a : Vertex) :
    I.gElem y a * I.idemp.e Vertex.p = 0 := by
  unfold gElem
  by_cases h : a ≠ Vertex.p ∧ y = I.coords.exchIdx
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact I.unitFromP_mul_ep a h.1 a (.extra rfl h.1)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact I.unitFromP_mul_ep y.1.1 y.1.2 a (.common y.2)

lemma F_gElem (y : CoordIndex I.m) (a : Vertex) :
    I.subst.F (I.gElem y a) = Matrix.single (pPos I.m a) (I.coords.physPos a y) (I.idemp.e a) := by
  unfold gElem SpecialCoords.physPos
  by_cases h : a ≠ Vertex.p ∧ y = I.coords.exchIdx
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    exact I.F_unitFromP a h.1 a (.extra rfl h.1)
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    exact I.F_unitFromP y.1.1 y.1.2 a (.common y.2)

lemma F_gElem_apply (y : CoordIndex I.m) (a : Vertex) (c₁ c₂ : FullCoord I.m) :
    I.subst.F (I.gElem y a) c₁ c₂ =
      if c₁ = pPos I.m a ∧ c₂ = I.coords.physPos a y then I.idemp.e a else 0 := by
  rw [I.F_gElem, Matrix.single_apply]
  by_cases h : c₁ = pPos I.m a ∧ c₂ = I.coords.physPos a y
  · have h' : pPos I.m a = c₁ ∧ I.coords.physPos a y = c₂ := ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · have h' : ¬(pPos I.m a = c₁ ∧ I.coords.physPos a y = c₂) :=
      fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

lemma gPath_corner_left (y : CoordIndex I.m) : I.idemp.e Vertex.p * I.gPath y = I.gPath y := by
  unfold gPath
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ I.gElem_corner_left y a

lemma gPath_mul_ep (y : CoordIndex I.m) : I.gPath y * I.idemp.e Vertex.p = 0 := by
  unfold gPath
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun a _ ↦ I.gElem_mul_ep y a

lemma F_gPath_physPos (y : CoordIndex I.m) (a c : Vertex) (z : CoordIndex I.m) :
    I.subst.F (I.gPath y) (pPos I.m a) (I.coords.physPos c z) =
      if a = c ∧ y = z then I.idemp.e a else 0 := by
  unfold gPath
  rw [map_sum, Matrix.sum_apply]
  by_cases h : a = c ∧ y = z
  · rcases h with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp [I.F_gElem_apply]
    · intro b _ hb
      rw [I.F_gElem_apply]
      have hne : pPos I.m a ≠ pPos I.m b := fun heq ↦ by
        have := congrArg (fun x : FullCoord I.m ↦ x.2.1) heq
        exact hb this.symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  · rw [ite_eq_right (fun h' ↦ absurd h' h)]
    apply Finset.sum_eq_zero
    intro b _
    rw [I.F_gElem_apply]
    split_ifs with hb
    · exfalso
      have ha : a = b := congrArg (fun x : FullCoord I.m ↦ x.2.1) hb.1
      have hcy := I.coords.physPos_inj hb.2
      exact h ⟨ha.trans hcy.1.symm, hcy.2.symm⟩
    · rfl

lemma F_gPath_extraPos (y : CoordIndex I.m) (a c : Vertex) (hc : c ≠ Vertex.p) :
    I.subst.F (I.gPath y) (pPos I.m a) (I.coords.extraPos c hc) = 0 := by
  unfold gPath
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro b _
  rw [I.F_gElem_apply]
  have hne : I.coords.extraPos c hc ≠ I.coords.physPos b y :=
    (I.coords.physPos_ne_extraPos b c hc y).symm
  simp [hne]

lemma ePath_corner : I.idemp.e Vertex.p * I.ePath * I.idemp.e cVtx = I.ePath := by
  unfold ePath
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ I.unitFromP_corner cVtx cVtx_ne_p i.1 (.common I.coords.exchCoord)

lemma ePath_corner_left : I.idemp.e Vertex.p * I.ePath = I.ePath := by
  calc
    I.idemp.e Vertex.p * I.ePath
        = I.idemp.e Vertex.p * (I.idemp.e Vertex.p * I.ePath * I.idemp.e cVtx) := by
            rw [I.ePath_corner]
    _ = (I.idemp.e Vertex.p * I.idemp.e Vertex.p) * I.ePath * I.idemp.e cVtx := by
            simp only [_root_.mul_assoc]
    _ = I.ePath := by rw [I.idemp.e_mul_self, I.ePath_corner]

lemma ePath_mul_ep : I.ePath * I.idemp.e Vertex.p = 0 := by
  calc
    I.ePath * I.idemp.e Vertex.p
        = (I.idemp.e Vertex.p * I.ePath * I.idemp.e cVtx) * I.idemp.e Vertex.p := by
            rw [I.ePath_corner]
    _ = I.idemp.e Vertex.p * I.ePath * (I.idemp.e cVtx * I.idemp.e Vertex.p) := by
            simp only [_root_.mul_assoc]
    _ = 0 := by rw [I.idemp.e_mul_of_ne cVtx_ne_p, mul_zero]

lemma F_ePath_extraPos (a c : Vertex) (hc : c ≠ Vertex.p) :
    I.subst.F I.ePath (pPos I.m a) (I.coords.extraPos c hc) =
      if a = c then I.idemp.e a else 0 := by
  unfold ePath
  rw [map_sum, Matrix.sum_apply]
  by_cases hac : a = c
  · subst hac
    rw [Finset.sum_eq_single ⟨a, hc⟩]
    · rw [I.F_unitFromP, Matrix.single_apply]
      simp [SpecialCoords.extraPos]
    · intro i _ hi
      rw [I.F_unitFromP, Matrix.single_apply]
      have hne : pPos I.m i.1 ≠ pPos I.m a := fun heq ↦ by
        have := congrArg (fun x : FullCoord I.m ↦ x.2.1) heq
        exact hi (Subtype.ext this)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right (fun h ↦ absurd h hac)]
    apply Finset.sum_eq_zero
    intro i _
    rw [I.F_unitFromP, Matrix.single_apply]
    have hnot : ¬(pPos I.m i.1 = pPos I.m a ∧
        (⟨cVtx, i.1, .common I.coords.exchCoord⟩ : FullCoord I.m) = I.coords.extraPos c hc) := by
      rintro ⟨h1, h2⟩
      have hi1 : i.1 = a := congrArg (fun x : FullCoord I.m ↦ x.2.1) h1
      have hi2 : i.1 = c := congrArg (fun x : FullCoord I.m ↦ x.2.1) h2
      exact hac (hi1.symm.trans hi2)
    simp [hnot]

lemma F_ePath_physPos (a c : Vertex) (y : CoordIndex I.m) :
    I.subst.F I.ePath (pPos I.m a) (I.coords.physPos c y) = 0 := by
  unfold ePath
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [I.F_unitFromP, Matrix.single_apply]
  have hne : (⟨cVtx, i.1, .common I.coords.exchCoord⟩ : FullCoord I.m) ≠ I.coords.physPos c y :=
    (I.coords.physPos_ne_extraPos c i.1 i.2 y).symm
  simp [hne]

lemma qArrow_corner_left (α : I.ArrowIdx) : I.idemp.e Vertex.p * I.qArrow α = I.qArrow α := by
  calc
    I.idemp.e Vertex.p * I.qArrow α
        = I.idemp.e Vertex.p * (I.idemp.e Vertex.p * I.qArrow α * I.idemp.e cVtx) := by
            rw [I.qArrow_corner]
    _ = (I.idemp.e Vertex.p * I.idemp.e Vertex.p) * I.qArrow α * I.idemp.e cVtx := by
            simp only [_root_.mul_assoc]
    _ = I.qArrow α := by rw [I.idemp.e_mul_self, I.qArrow_corner]

lemma qArrow_mul_ep (α : I.ArrowIdx) : I.qArrow α * I.idemp.e Vertex.p = 0 := by
  calc
    I.qArrow α * I.idemp.e Vertex.p
        = (I.idemp.e Vertex.p * I.qArrow α * I.idemp.e cVtx) * I.idemp.e Vertex.p := by
            rw [I.qArrow_corner]
    _ = I.idemp.e Vertex.p * I.qArrow α * (I.idemp.e cVtx * I.idemp.e Vertex.p) := by
            simp only [_root_.mul_assoc]
    _ = 0 := by rw [I.idemp.e_mul_of_ne cVtx_ne_p, mul_zero]

lemma allowedSpan_corner {f : I.A} (hf : f ∈ I.allowedSpan) :
    I.idemp.e Vertex.p * f = f ∧ f * I.idemp.e Vertex.p = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro x ((⟨⟨y, a⟩, rfl⟩ | ⟨α, rfl⟩) | rfl)
    · exact ⟨I.gElem_corner_left y a, I.gElem_mul_ep y a⟩
    · exact ⟨I.qArrow_corner_left α, I.qArrow_mul_ep α⟩
    · exact ⟨I.ePath_corner_left, I.ePath_mul_ep⟩
  · simp
  · rintro x y _ _ ⟨hl1, hr1⟩ ⟨hl2, hr2⟩
    exact ⟨by rw [_root_.mul_add, hl1, hl2], by rw [_root_.add_mul, hr1, hr2, add_zero]⟩
  · rintro c x _ ⟨hl, hr⟩
    exact ⟨by rw [Algebra.mul_smul_comm, hl], by rw [Algebra.smul_mul_assoc, hr, smul_zero]⟩


/-- A matrix between the added summands with one pure tensor per pair of copies.
The two factors may depend on both copies. -/
def tensorBlock (B : ℕ) (γ δ : Fin B → Fin B → I.A)
    (hγ : ∀ u v, I.idemp.e Vertex.p * γ u v = γ u v)
    (hδ : ∀ u v, I.idemp.e Vertex.p * δ u v = δ u v) :
    ProjMat I.idemp (WPlusSpec B) (HPlusSpec B) where
  entry x y := (γ x.1 y.1 * I.idemp.e y.2.1) ⊗ₜ[k] MulOpposite.op (δ x.1 y.1 * I.idemp.e x.2.1)
  corner x y := by
    simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    change (I.idemp.e Vertex.p * (_ * I.idemp.e y.2.1) * I.idemp.e y.2.1) ⊗ₜ[k]
      MulOpposite.op (I.idemp.e Vertex.p * (_ * I.idemp.e x.2.1 * I.idemp.e x.2.1)) = _
    simp only [_root_.mul_assoc, I.idemp.e_mul_self]
    simp only [← _root_.mul_assoc, hγ, hδ]

private lemma F_at_right_idempotent (a : I.A) (c d : FullCoord I.m) :
    I.subst.F (a * I.idemp.e d.1) c d = I.subst.F a c d := by
  rw [I.subst.F_mul_e, ite_eq_left rfl]
  have h := I.subst.F_corner a c d
  conv_lhs => lhs; rw [← h]
  rw [_root_.mul_assoc _ (I.idemp.e d.2.1), I.idemp.e_mul_self, h]

lemma gamma_tensorBlock (B : ℕ) (γ δ : Fin B → Fin B → I.A)
    (hγ : ∀ u v, I.idemp.e Vertex.p * γ u v = γ u v)
    (hδ : ∀ u v, I.idemp.e Vertex.p * δ u v = δ u v)
    (x : ((WPlusSpec B).gamma I.m).Idx) (y : ((HPlusSpec B).gamma I.m).Idx) :
    (I.subst.gammaMat (I.tensorBlock B γ δ hγ hδ)).entry x y =
      I.subst.F (γ x.1.1 y.1.1) (MatrixSubst.gammaCoord x).1 (MatrixSubst.gammaCoord y).1 ⊗ₜ[k]
        MulOpposite.op (I.subst.F (δ x.1.1 y.1.1) (MatrixSubst.gammaCoord y).2
          (MatrixSubst.gammaCoord x).2) := by
  simp only [MatrixSubst.gammaMat, tensorBlock]
  rw [I.subst.gammaEnv_tmul]
  exact congrArg₂ (fun a b : I.A ↦ a ⊗ₜ[k] MulOpposite.op b)
    (I.F_at_right_idempotent _ (MatrixSubst.gammaCoord x).1 (MatrixSubst.gammaCoord y).1)
    (I.F_at_right_idempotent _ (MatrixSubst.gammaCoord y).2 (MatrixSubst.gammaCoord x).2)

/-- Rank-1 matrix `γ ⊗ δ` at copy pair `(u₀, v₀)` in `ProjMat I.idemp (WPlusSpec B) (HPlusSpec B)`.
At `((u, i), (v, j))` it puts `(γ * e_j) ⊗ op(δ * e_i)` when `u = u₀ ∧ v = v₀` and `0` otherwise. -/
def rankOneAt (B : ℕ) (u₀ v₀ : Fin B) (γ δ : I.A)
    (hγ : I.idemp.e Vertex.p * γ = γ) (hδ : I.idemp.e Vertex.p * δ = δ) :
    ProjMat I.idemp (WPlusSpec B) (HPlusSpec B) :=
  I.tensorBlock B (fun u _ ↦ if u = u₀ then γ else 0) (fun _ v ↦ if v = v₀ then δ else 0)
    (by intros; split <;> simp [hγ]) (by intros; split <;> simp [hδ])

/-- Master evaluation formula for `Γ(rankOneAt B u₀ v₀ γ δ)` at any indices of `Γ(W₊)` and `Γ(H₊)`. -/
lemma gammaMat_rankOneAt (B : ℕ) (u₀ v₀ : Fin B) (γ δ : I.A)
    (hγ : I.idemp.e Vertex.p * γ = γ) (hδ : I.idemp.e Vertex.p * δ = δ)
    (x : ((WPlusSpec B).gamma I.m).Idx) (y : ((HPlusSpec B).gamma I.m).Idx) :
    (I.subst.gammaMat (I.rankOneAt B u₀ v₀ γ δ hγ hδ)).entry x y =
      if x.1.1 = u₀ ∧ y.1.1 = v₀ then
        I.subst.F γ (MatrixSubst.gammaCoord x).1 (MatrixSubst.gammaCoord y).1 ⊗ₜ[k]
          MulOpposite.op (I.subst.F δ (MatrixSubst.gammaCoord y).2 (MatrixSubst.gammaCoord x).2)
      else 0 := by
  rw [rankOneAt, I.gamma_tensorBlock]
  by_cases hu : x.1.1 = u₀ <;> by_cases hv : y.1.1 = v₀ <;> simp [hu,hv]

end BlockElimInput

end GorensteinSymmetry.Part23
