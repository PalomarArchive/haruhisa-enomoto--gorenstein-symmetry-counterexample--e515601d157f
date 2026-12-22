module

public import GorensteinSymmetry.Part23.Block.Splitting

/-! # Constructing the split maps A₀ and B₀
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Path `i → t` attached to `lc : LChoice I.m i`. -/
def leftUnit : ∀ {i : Vertex}, LChoice I.m i → I.A
  | _, .idT => I.idemp.e Vertex.t
  | _, .toT hi l α => I.unitToT _ hi l α

/-- Path `p → j` attached to `rc : RChoice I.m j`. -/
def rightUnit : ∀ {j : Vertex}, RChoice I.m j → I.A
  | _, .idP => I.idemp.e Vertex.p
  | _, .fromP hj l β => I.unitFromP _ hj l β

lemma leftUnit_corner {i : Vertex} (lc : LChoice I.m i) :
    I.idemp.e i * I.leftUnit lc * I.idemp.e Vertex.t = I.leftUnit lc := by
  cases lc with
  | idT => simp [leftUnit]
  | toT hi l α => exact I.unitToT_corner _ hi l α

lemma rightUnit_corner {j : Vertex} (rc : RChoice I.m j) :
    I.idemp.e Vertex.p * I.rightUnit rc * I.idemp.e j = I.rightUnit rc := by
  cases rc with
  | idP => simp [rightUnit]
  | fromP hj l β => exact I.unitFromP_corner _ hj l β

/-- Map a coordinate `τ : CoordIdx I.m Vertex.t a` at `t` to its common index in `{tIdx, exchIdx}`. -/
def tCoordToIndex (a : Vertex) : CoordIdx I.m Vertex.t a → CoordIndex I.m
  | .common () => SpecialCoords.tIdx
  | .extra _ _ => I.coords.exchIdx

lemma physPos_tCoordToIndex (a : Vertex) (τ : CoordIdx I.m Vertex.t a) :
    I.coords.physPos a (I.tCoordToIndex a τ) = ⟨Vertex.t, a, τ⟩ := by
  cases τ with
  | common u =>
    cases u
    dsimp only [tCoordToIndex, SpecialCoords.physPos]
    have hne : SpecialCoords.tIdx (m := I.m) ≠ I.coords.exchIdx := fun h ↦ by
      have := congrArg (fun y : CoordIndex I.m ↦ y.1.1) h
      exact cVtx_ne_t this.symm
    have hnot : ¬(a ≠ Vertex.p ∧ SpecialCoords.tIdx (m := I.m) = I.coords.exchIdx) :=
      fun h ↦ hne h.2
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    rfl
  | extra hta ht =>
    cases hta
    dsimp only [tCoordToIndex, SpecialCoords.physPos]
    rw [dite_eq_left_of_eq_true (eq_true ⟨t_ne_p, rfl⟩)]

lemma tCoordToIndex_mem (a : Vertex) (τ : CoordIdx I.m Vertex.t a) :
    I.tCoordToIndex a τ = SpecialCoords.tIdx ∨ I.tCoordToIndex a τ = I.coords.exchIdx := by
  cases τ with
  | common _ => exact Or.inl rfl
  | extra _ _ => exact Or.inr rfl

/-- Canonical `LChoice` selecting `(i', α : CoordIdx I.m i i')`. -/
def mkLChoice (i i' : Vertex) (α : CoordIdx I.m i i') : LChoice I.m i :=
  if h : i = Vertex.t then h ▸ .idT else .toT h i' α

/-- Canonical `RChoice` selecting `(j', β : CoordIdx I.m j j')`. -/
def mkRChoice (j j' : Vertex) (β : CoordIdx I.m j j') : RChoice I.m j :=
  if h : j = Vertex.p then h ▸ .idP else .fromP h j' β

/-- Target `t`-coordinate for `(i', α : CoordIdx I.m i i')` under `leftUnit`. -/
def targetTCoord (i i' : Vertex) (α : CoordIdx I.m i i') : CoordIdx I.m Vertex.t i' :=
  if h : i = Vertex.t then h ▸ α else .common ()

lemma F_leftUnit_apply {i : Vertex} (i' : Vertex) (α : CoordIdx I.m i i')
    (lc : LChoice I.m i) (fc : FullCoord I.m) :
    I.subst.F (I.leftUnit lc) ⟨i, i', α⟩ fc =
      if lc = I.mkLChoice i i' α ∧ fc = I.coords.physPos i' (I.tCoordToIndex i' (I.targetTCoord i i' α))
      then I.idemp.e i' else 0 := by
  rw [I.physPos_tCoordToIndex]
  cases lc with
  | idT =>
    simp only [leftUnit, I.subst.F_e, diagE, mkLChoice, targetTCoord, ↓reduceDIte, true_and]
    by_cases hfc : fc = ⟨Vertex.t, i', α⟩
    · subst hfc; simp
    · have hfc' : (⟨Vertex.t, i', α⟩ : FullCoord I.m) ≠ fc := Ne.symm hfc
      simp [hfc, hfc']
  | toT hi l α₀ =>
    simp only [leftUnit, I.F_unitToT, Matrix.single_apply, mkLChoice, targetTCoord, hi, ↓reduceDIte]
    by_cases hcond : LChoice.toT hi l α₀ = LChoice.toT hi i' α ∧ fc = ⟨Vertex.t, i', .common ()⟩
    · have hl : l = i' := by cases hcond.1; rfl
      subst hl
      have hα : α₀ = α := by cases hcond.1; rfl
      subst hα
      rw [hcond.2]
      simp
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hcond)]
      apply ite_eq_right_iff.mpr
      intro hs
      exfalso
      have hl : l = i' := congrArg (fun x : FullCoord I.m ↦ x.2.1) hs.1
      subst hl
      have hα : α₀ = α :=
        eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hs.1).2)).2
      subst hα
      exact hcond ⟨rfl, hs.2.symm⟩

lemma F_rightUnit_apply {j : Vertex} (j' d : Vertex) (β : CoordIdx I.m j j')
    (rc : RChoice I.m j) :
    I.subst.F (I.rightUnit rc) (pPos I.m d) ⟨j, j', β⟩ =
      if rc = I.mkRChoice j j' β ∧ d = j' then I.idemp.e j' else 0 := by
  cases rc with
  | idP =>
    have hβ : β = .common () := coordIdx_p_eq β
    subst hβ
    simp only [rightUnit, I.subst.F_e, diagE, pPos, mkRChoice, ↓reduceDIte, true_and]
    by_cases hdj : d = j'
    · subst hdj; simp
    · have hne : (⟨Vertex.p, d, .common ()⟩ : FullCoord I.m) ≠ ⟨Vertex.p, j', .common ()⟩ :=
        fun heq ↦ hdj (congrArg (fun x : FullCoord I.m ↦ x.2.1) heq)
      simp [hdj, hne]
  | fromP hj l β₀ =>
    simp only [rightUnit, I.F_unitFromP, Matrix.single_apply, mkRChoice, hj, ↓reduceDIte]
    by_cases hcond : RChoice.fromP hj l β₀ = RChoice.fromP hj j' β ∧ d = j'
    · have hl : l = j' := by cases hcond.1; rfl
      subst hl
      have hβ : β₀ = β := by cases hcond.1; rfl
      subst hβ
      rw [hcond.2]
      simp
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hcond)]
      apply ite_eq_right_iff.mpr
      intro hs
      exfalso
      have hd : l = d := congrArg (fun x : FullCoord I.m ↦ x.2.1) hs.1
      have hl : l = j' := congrArg (fun x : FullCoord I.m ↦ x.2.1) hs.2
      subst hl
      have hβ : β₀ = β :=
        eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hs.2).2)).2
      subst hβ
      exact hcond ⟨rfl, hd.symm⟩

private lemma coord_eq_of_mkLChoice_and_target {i a : Vertex} {α₁ α₂ : CoordIdx I.m i a}
    (h1 : I.mkLChoice i a α₁ = I.mkLChoice i a α₂)
    (h2 : I.tCoordToIndex a (I.targetTCoord i a α₁) = I.tCoordToIndex a (I.targetTCoord i a α₂)) :
    α₁ = α₂ := by
  by_cases ht : i = Vertex.t
  · subst ht
    have hphys := congrArg (I.coords.physPos a) h2
    rw [I.physPos_tCoordToIndex, I.physPos_tCoordToIndex] at hphys
    have htarg : I.targetTCoord Vertex.t a α₁ = I.targetTCoord Vertex.t a α₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hphys).2)).2
    simpa [targetTCoord] using htarg
  · unfold mkLChoice at h1
    rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht)] at h1
    cases h1; rfl

private lemma coord_eq_of_mkRChoice {j b : Vertex} {β₁ β₂ : CoordIdx I.m j b}
    (h : I.mkRChoice j b β₁ = I.mkRChoice j b β₂) : β₁ = β₂ := by
  by_cases hp : j = Vertex.p
  · subst hp; exact (coordIdx_p_eq β₁).trans (coordIdx_p_eq β₂).symm
  · unfold mkRChoice at h
    rw [dite_eq_right_of_eq_false (eq_false hp), dite_eq_right_of_eq_false (eq_false hp)] at h
    cases h; rfl

/-- Copy index type for `A₀`: one copy of `[t, p]` per `(s ∈ W₀, lc, rc)`. -/
abbrev ACopyIdx : Type :=
  Σ s : I.W₀.Idx, LChoice I.m (I.W₀.src s) × RChoice I.m (I.W₀.tgt s)

/-- Number of copies reserved for `A₀`. -/
def nA : ℕ := Fintype.card I.ACopyIdx

/-- Fixed numbering `ACopyIdx ≃ Fin nA`. -/
def eA : I.ACopyIdx ≃ Fin I.nA := Fintype.equivFin I.ACopyIdx

/-- Target specification `H₀ ⊕ S_J` for `B₀_pre`. -/
@[reducible] def STarg : ProjSpec := I.H₀.sum I.S_J

/-- Copy index type for `B₀_pre`: one copy of `[p, t]` per `(z ∈ H₀ ⊕ S_J, rc, lc)`. -/
abbrev BCopyIdx : Type :=
  Σ z : I.STarg.Idx, RChoice I.m (I.STarg.src z) × LChoice I.m (I.STarg.tgt z)

/-- Number of copies reserved for `B₀_pre`. -/
def nB : ℕ := Fintype.card I.BCopyIdx

/-- Fixed numbering `BCopyIdx ≃ Fin nB`. -/
def eB : I.BCopyIdx ≃ Fin I.nB := Fintype.equivFin I.BCopyIdx

/-- The map `A₀ : W₀ → H₊(B)` using copies `0 .. nA - 1` at vertex `t`. -/
def A0Mat (B : ℕ) (_hB : I.nA ≤ B) : ProjMat I.idemp I.W₀ (HPlusSpec B) where
  entry s y :=
    if h : y.1.val < I.nA ∧ y.2.1 = Vertex.t then
      let a := I.eA.symm ⟨y.1.val, h.1⟩
      if hs : a.1 = s then
        I.leftUnit (hs ▸ a.2.1) ⊗ₜ[k] MulOpposite.op (I.rightUnit (hs ▸ a.2.2))
      else 0
    else 0
  corner s y := by
    by_cases h : y.1.val < I.nA ∧ y.2.1 = Vertex.t
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      by_cases hs : (I.eA.symm ⟨y.1.val, h.1⟩).1 = s
      · rw [dite_eq_left_of_eq_true (eq_true hs)]
        simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul,
          ← MulOpposite.op_mul, h.2, I.leftUnit_corner, ← _root_.mul_assoc, I.rightUnit_corner]
      · rw [dite_eq_right_of_eq_false (eq_false hs)]; simp
    · rw [dite_eq_right_of_eq_false (eq_false h)]; simp

/-- Unique common target of `x : (I.W₀.gamma I.m).Idx` under `Γ(A₀)`. -/
def aTarget (B : ℕ) (hB : I.nA ≤ B) (x : (I.W₀.gamma I.m).Idx) : (CommonSpec I.m B).Idx :=
  let a : I.ACopyIdx := ⟨x.1, I.mkLChoice _ _ x.2.2.2.1, I.mkRChoice _ _ x.2.2.2.2⟩
  (⟨(I.eA a).val, lt_of_lt_of_le (I.eA a).isLt hB⟩,
    x.2.1, x.2.2.1, I.tCoordToIndex x.2.1 (I.targetTCoord (I.W₀.src x.1) x.2.1 x.2.2.2.1))

lemma aTarget_inj (B : ℕ) (hB : I.nA ≤ B) : Function.Injective (I.aTarget B hB) := by
  rintro ⟨s₁, a₁, b₁, α₁, β₁⟩ ⟨s₂, a₂, b₂, α₂, β₂⟩ heq
  have hcopy : (I.eA ⟨s₁, I.mkLChoice _ _ α₁, I.mkRChoice _ _ β₁⟩).val =
      (I.eA ⟨s₂, I.mkLChoice _ _ α₂, I.mkRChoice _ _ β₂⟩).val :=
    congrArg (fun p : (CommonSpec I.m B).Idx ↦ p.1.val) heq
  have ha : a₁ = a₂ := congrArg (fun x ↦ x.2.1) heq
  have hb : b₁ = b₂ := congrArg (fun x ↦ x.2.2.1) heq
  have hy := congrArg (fun x ↦ x.2.2.2) heq
  have haIdx := I.eA.injective (Fin.ext hcopy)
  have hs : s₁ = s₂ := congrArg Sigma.fst haIdx
  subst hs; subst ha; subst hb
  have hpair := eq_of_heq (Sigma.mk.inj_iff.mp haIdx).2
  have hα : α₁ = α₂ := I.coord_eq_of_mkLChoice_and_target (congrArg Prod.fst hpair) hy
  have hβ : β₁ = β₂ := I.coord_eq_of_mkRChoice (congrArg Prod.snd hpair)
  subst hα; subst hβ; rfl

/-- Evaluation of `Γ(A₀)` on common columns. -/
lemma gamma_A0Mat_common (B : ℕ) (hB : I.nA ≤ B) (x : (I.W₀.gamma I.m).Idx)
    (c : (CommonSpec I.m B).Idx) :
    (I.subst.gammaMat (I.A0Mat B hB)).entry x ((I.splitGammaHPlus B).symm (.inr (.inl c))) =
      if c = I.aTarget B hB x then I.idemp.ePair x.2.1 x.2.2.1 else 0 := by
  rcases x with ⟨s, a', b', α, β⟩
  rcases c with ⟨v, c', d', z⟩
  have hcoord : MatrixSubst.gammaCoord ((I.splitGammaHPlus B).symm (.inr (.inl (v, c', d', z)))) =
      (I.coords.physPos c' z, pPos I.m d') := I.splitGammaHPlus_symm_coord_common B v c' d' z
  have hfirst_vtx : ((I.splitGammaHPlus B).symm (.inr (.inl (v, c', d', z)))).1.2.1 =
      (I.coords.physPos c' z).1 :=
    congrArg (fun p : FullCoord I.m × FullCoord I.m ↦ p.1.1) hcoord
  have hfirst_v : ((I.splitGammaHPlus B).symm (.inr (.inl (v, c', d', z)))).1.1 = v := rfl
  change I.subst.gammaEnv ((I.A0Mat B hB).entry s _) _ _ = _
  rw [hcoord]
  have hAentry : (I.A0Mat B hB).entry s ((I.splitGammaHPlus B).symm (.inr (.inl (v, c', d', z)))).1 =
      if h : v.val < I.nA ∧ (I.coords.physPos c' z).1 = Vertex.t then
        let a := I.eA.symm ⟨v.val, h.1⟩
        if hs : a.1 = s then
          I.leftUnit (hs ▸ a.2.1) ⊗ₜ[k] MulOpposite.op (I.rightUnit (hs ▸ a.2.2))
        else 0
      else 0 := by
    rcases hy : ((I.splitGammaHPlus B).symm (.inr (.inl (v, c', d', z)))).1 with ⟨v₀, ⟨w₀, hw₀⟩⟩
    rw [hy] at hfirst_v hfirst_vtx
    dsimp only at hfirst_v hfirst_vtx
    subst hfirst_v
    simp only [A0Mat, hfirst_vtx]
  rw [hAentry]
  by_cases hc_eq : (v, c', d', z) = I.aTarget B hB ⟨s, a', b', α, β⟩
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hc_eq h')]
    rcases Prod.mk.inj hc_eq with ⟨hv, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hc', hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨hd', hz⟩
    subst hv; subst hc'; subst hd'; subst hz
    have hvlt : (I.eA ⟨s, I.mkLChoice _ _ α, I.mkRChoice _ _ β⟩).val < I.nA := (I.eA _).isLt
    have hvtx : (I.coords.physPos c' (I.tCoordToIndex c' (I.targetTCoord (I.W₀.src s) c' α))).1 =
        Vertex.t := by rw [I.physPos_tCoordToIndex]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hvlt, hvtx⟩)]
    have heA : I.eA.symm ⟨(I.eA ⟨s, I.mkLChoice _ _ α, I.mkRChoice _ _ β⟩).val, hvlt⟩ =
        ⟨s, I.mkLChoice _ _ α, I.mkRChoice _ _ β⟩ := I.eA.symm_apply_apply _
    rw [heA]
    simp only [↓reduceDIte, I.subst.gammaEnv_tmul, MatrixSubst.gammaCoord]
    rw [I.F_leftUnit_apply, I.F_rightUnit_apply]
    simp [VertexIdempotents.ePair]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hc_eq)]
    by_cases h1 : v.val < I.nA ∧ (I.coords.physPos c' z).1 = Vertex.t
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      rcases ha_eq : I.eA.symm ⟨v.val, h1.1⟩ with ⟨s₀, lc₀, rc₀⟩
      dsimp only
      by_cases h2 : s₀ = s
      · subst h2
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        rw [I.subst.gammaEnv_tmul]
        simp only [MatrixSubst.gammaCoord]
        rw [I.F_leftUnit_apply, I.F_rightUnit_apply]
        split_ifs with hl hr
        · exfalso
          have hcy := I.coords.physPos_inj hl.2
          have haIdx : I.eA.symm ⟨v.val, h1.1⟩ = ⟨s₀, I.mkLChoice _ _ α, I.mkRChoice _ _ β⟩ := by
            rw [ha_eq, hl.1, hr.1]
          have hv_eq : v.val = (I.eA ⟨s₀, I.mkLChoice _ _ α, I.mkRChoice _ _ β⟩).val := by
            have := congrArg I.eA haIdx
            rw [Equiv.apply_symm_apply] at this
            exact congrArg Fin.val this
          apply hc_eq
          exact Prod.ext (Fin.ext hv_eq) (Prod.ext hcy.1 (Prod.ext hr.2 hcy.2))
        · simp
        · simp
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false h2)]; simp
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; simp

lemma gamma_A0Mat_nonCommon_zero (B : ℕ) (hB : I.nA ≤ B) (x : (I.W₀.gamma I.m).Idx)
    (y : ((HPlusSpec B).gamma I.m).Idx) (hy : y.1.2.1 = cVtx) :
    (I.subst.gammaMat (I.A0Mat B hB)).entry x y = 0 := by
  simp only [MatrixSubst.gammaMat, A0Mat, hy, cVtx_ne_t, and_false, ↓reduceDIte, map_zero,
    Matrix.zero_apply]

/-- Left inverse (splitting) `A₁_split : CommonSpec I.m B → Γ W₀` of `A₁_common`. -/
def A1SplitMat (B : ℕ) (hB : I.nA ≤ B) : ProjMat I.idemp (CommonSpec I.m B) (I.W₀.gamma I.m) where
  entry c x := if c = I.aTarget B hB x then I.idemp.ePair x.2.1 x.2.2.1 else 0
  corner c x := by
    split_ifs with h
    · subst h; simp [aTarget]
    · simp

/-- `A₁_common` as a `ProjMat I.idemp (I.W₀.gamma I.m) (CommonSpec I.m B)`. -/
def A1CommonMat (B : ℕ) (hB : I.nA ≤ B) : ProjMat I.idemp (I.W₀.gamma I.m) (CommonSpec I.m B) where
  entry x c := if c = I.aTarget B hB x then I.idemp.ePair x.2.1 x.2.2.1 else 0
  corner x c := by
    split_ifs with h
    · subst h; simp [aTarget]
    · simp

lemma A1CommonMat_mul_A1SplitMat (B : ℕ) (hB : I.nA ≤ B) :
    (I.A1CommonMat B hB).mul (I.A1SplitMat B hB) = ProjMat.id (I.W₀.gamma I.m) := by
  ext x₁ x₂
  simp only [ProjMat.mul, A1CommonMat, A1SplitMat, ProjMat.id]
  rw [Finset.sum_eq_single (I.aTarget B hB x₁)]
  · by_cases h : x₁ = x₂
    · subst h; simp
    · have hne : I.aTarget B hB x₁ ≠ I.aTarget B hB x₂ := fun heq ↦ h (I.aTarget_inj B hB heq)
      simp [h, hne]
  · intro c _ hc; simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The map `B₀_pre : W₊(B) → H₀ ⊕ S_J` using copies `nA .. nA + nB - 1` at vertex `t`. -/
def B0PreMat (B : ℕ) (_hB : I.nA + I.nB ≤ B) : ProjMat I.idemp (WPlusSpec B) I.STarg where
  entry x z :=
    if h : I.nA ≤ x.1.val ∧ x.1.val < I.nA + I.nB ∧ x.2.1 = Vertex.t then
      let b := I.eB.symm ⟨x.1.val - I.nA, by omega⟩
      if hz : b.1 = z then
        I.rightUnit (hz ▸ b.2.1) ⊗ₜ[k] MulOpposite.op (I.leftUnit (hz ▸ b.2.2))
      else 0
    else 0
  corner x z := by
    by_cases h : I.nA ≤ x.1.val ∧ x.1.val < I.nA + I.nB ∧ x.2.1 = Vertex.t
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      by_cases hz : (I.eB.symm ⟨x.1.val - I.nA, by omega⟩).1 = z
      · rw [dite_eq_left_of_eq_true (eq_true hz)]
        simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul,
          ← MulOpposite.op_mul, h.2.2, I.rightUnit_corner, ← _root_.mul_assoc, I.leftUnit_corner]
      · rw [dite_eq_right_of_eq_false (eq_false hz)]; simp
    · rw [dite_eq_right_of_eq_false (eq_false h)]; simp

/-- Unique common source of `y : (I.STarg.gamma I.m).Idx` under `Γ(B₀_pre)`. -/
def bSource (B : ℕ) (hB : I.nA + I.nB ≤ B) (y : (I.STarg.gamma I.m).Idx) : (CommonSpec I.m B).Idx :=
  let b : I.BCopyIdx := ⟨y.1, I.mkRChoice _ _ y.2.2.2.1, I.mkLChoice _ _ y.2.2.2.2⟩
  (⟨I.nA + (I.eB b).val, by have := (I.eB b).isLt; omega⟩,
    y.2.1, y.2.2.1, I.tCoordToIndex y.2.2.1 (I.targetTCoord (I.STarg.tgt y.1) y.2.2.1 y.2.2.2.2))

lemma bSource_inj (B : ℕ) (hB : I.nA + I.nB ≤ B) : Function.Injective (I.bSource B hB) := by
  rintro ⟨z₁, a₁, b₁, α₁, β₁⟩ ⟨z₂, a₂, b₂, α₂, β₂⟩ heq
  have hcopy : I.nA + (I.eB ⟨z₁, I.mkRChoice _ _ α₁, I.mkLChoice _ _ β₁⟩).val =
      I.nA + (I.eB ⟨z₂, I.mkRChoice _ _ α₂, I.mkLChoice _ _ β₂⟩).val :=
    congrArg (fun p : (CommonSpec I.m B).Idx ↦ p.1.val) heq
  have ha : a₁ = a₂ := congrArg (fun x ↦ x.2.1) heq
  have hb : b₁ = b₂ := congrArg (fun x ↦ x.2.2.1) heq
  have hy := congrArg (fun x ↦ x.2.2.2) heq
  have hbIdx := I.eB.injective (Fin.ext (Nat.add_left_cancel hcopy))
  have hz : z₁ = z₂ := congrArg Sigma.fst hbIdx
  subst hz; subst ha; subst hb
  have hpair := eq_of_heq (Sigma.mk.inj_iff.mp hbIdx).2
  have hα : α₁ = α₂ := I.coord_eq_of_mkRChoice (congrArg Prod.fst hpair)
  have hβ : β₁ = β₂ := I.coord_eq_of_mkLChoice_and_target (congrArg Prod.snd hpair) hy
  subst hα; subst hβ; rfl

lemma gamma_B0PreMat_common (B : ℕ) (hB : I.nA + I.nB ≤ B) (c : (CommonSpec I.m B).Idx)
    (y : (I.STarg.gamma I.m).Idx) :
    (I.subst.gammaMat (I.B0PreMat B hB)).entry ((I.splitGammaWPlus B).symm (.inr (.inl c))) y =
      if c = I.bSource B hB y then I.idemp.ePair y.2.1 y.2.2.1 else 0 := by
  rcases c with ⟨u, a', b', w⟩
  rcases y with ⟨z, c', d', α, β⟩
  have hcoord : MatrixSubst.gammaCoord ((I.splitGammaWPlus B).symm (.inr (.inl (u, a', b', w)))) =
      (pPos I.m a', I.coords.physPos b' w) := I.splitGammaWPlus_symm_coord_common B u a' b' w
  have hfirst_vtx : ((I.splitGammaWPlus B).symm (.inr (.inl (u, a', b', w)))).1.2.1 =
      (I.coords.physPos b' w).1 :=
    congrArg (fun p : FullCoord I.m × FullCoord I.m ↦ p.2.1) hcoord
  have hfirst_u : ((I.splitGammaWPlus B).symm (.inr (.inl (u, a', b', w)))).1.1 = u := rfl
  change I.subst.gammaEnv ((I.B0PreMat B hB).entry _ z) _ _ = _
  rw [hcoord]
  have hBentry : (I.B0PreMat B hB).entry ((I.splitGammaWPlus B).symm (.inr (.inl (u, a', b', w)))).1 z =
      if h : I.nA ≤ u.val ∧ u.val < I.nA + I.nB ∧ (I.coords.physPos b' w).1 = Vertex.t then
        let b := I.eB.symm ⟨u.val - I.nA, by omega⟩
        if hz : b.1 = z then
          I.rightUnit (hz ▸ b.2.1) ⊗ₜ[k] MulOpposite.op (I.leftUnit (hz ▸ b.2.2))
        else 0
      else 0 := by
    rcases hx : ((I.splitGammaWPlus B).symm (.inr (.inl (u, a', b', w)))).1 with ⟨u₀, ⟨w₀, hw₀⟩⟩
    rw [hx] at hfirst_u hfirst_vtx
    dsimp only at hfirst_u hfirst_vtx
    subst hfirst_u
    simp only [B0PreMat, hfirst_vtx]
  rw [hBentry]
  by_cases hc_eq : (u, a', b', w) = I.bSource B hB ⟨z, c', d', α, β⟩
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hc_eq h')]
    rcases Prod.mk.inj hc_eq with ⟨hu, hrest⟩
    rcases Prod.mk.inj hrest with ⟨ha', hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨hb', hw⟩
    subst hu; subst ha'; subst hb'; subst hw
    have hlt := (I.eB ⟨z, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩).isLt
    have hvtx : (I.coords.physPos b' (I.tCoordToIndex b' (I.targetTCoord (I.STarg.tgt z) b' β))).1 =
        Vertex.t := by rw [I.physPos_tCoordToIndex]
    have hcond : I.nA ≤ I.nA + (I.eB ⟨z, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩).val ∧
        I.nA + (I.eB ⟨z, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩).val < I.nA + I.nB ∧
        (I.coords.physPos b' (I.tCoordToIndex b' (I.targetTCoord (I.STarg.tgt z) b' β))).1 =
          Vertex.t := ⟨Nat.le_add_right _ _, by omega, hvtx⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have heB : I.eB.symm ⟨I.nA + (I.eB ⟨z, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩).val - I.nA,
        by omega⟩ = ⟨z, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩ := by
      have hsub : (⟨I.nA + (I.eB ⟨z, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩).val - I.nA,
          by omega⟩ : Fin I.nB) = I.eB ⟨z, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩ :=
        Fin.ext (by simp)
      rw [hsub, Equiv.symm_apply_apply]
    rw [heB]
    simp only [↓reduceDIte, I.subst.gammaEnv_tmul, MatrixSubst.gammaCoord]
    rw [I.F_rightUnit_apply, I.F_leftUnit_apply]
    simp [VertexIdempotents.ePair]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hc_eq)]
    by_cases h1 : I.nA ≤ u.val ∧ u.val < I.nA + I.nB ∧ (I.coords.physPos b' w).1 = Vertex.t
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      rcases hb_eq : I.eB.symm ⟨u.val - I.nA, by omega⟩ with ⟨z₀, rc₀, lc₀⟩
      dsimp only
      by_cases h2 : z₀ = z
      · subst h2
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        rw [I.subst.gammaEnv_tmul]
        simp only [MatrixSubst.gammaCoord]
        rw [I.F_rightUnit_apply, I.F_leftUnit_apply]
        split_ifs with hr hl
        · exfalso
          have hbw := I.coords.physPos_inj hl.2
          have hbIdx : I.eB.symm ⟨u.val - I.nA, by omega⟩ =
              ⟨z₀, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩ := by
            rw [hb_eq, hr.1, hl.1]
          have hu_eq : u.val = I.nA + (I.eB ⟨z₀, I.mkRChoice _ _ α, I.mkLChoice _ _ β⟩).val := by
            have := congrArg I.eB hbIdx
            rw [Equiv.apply_symm_apply] at this
            have hval := congrArg Fin.val this
            dsimp [STarg] at hval ⊢
            omega
          apply hc_eq
          exact Prod.ext (Fin.ext hu_eq) (Prod.ext hr.2 (Prod.ext hbw.1 hbw.2))
        · simp
        · simp
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false h2)]; simp
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; simp

lemma gamma_B0PreMat_nonCommon_zero (B : ℕ) (hB : I.nA + I.nB ≤ B)
    (x : ((WPlusSpec B).gamma I.m).Idx) (y : (I.STarg.gamma I.m).Idx)
    (hx : x.1.2.1 = cVtx) :
    (I.subst.gammaMat (I.B0PreMat B hB)).entry x y = 0 := by
  simp only [MatrixSubst.gammaMat, B0PreMat, hx, cVtx_ne_t, and_false, ↓reduceDIte, map_zero,
    Matrix.zero_apply]

/-- `B₁_pre_common` as a `ProjMat I.idemp (CommonSpec I.m B) (I.STarg.gamma I.m)`. -/
def B1PreCommonMat (B : ℕ) (hB : I.nA + I.nB ≤ B) :
    ProjMat I.idemp (CommonSpec I.m B) (I.STarg.gamma I.m) where
  entry c y := if c = I.bSource B hB y then I.idemp.ePair y.2.1 y.2.2.1 else 0
  corner c y := by
    split_ifs with h
    · subst h; simp [bSource]
    · simp

/-- Right inverse (section) `B₁_pre_sec : Γ(H₀ ⊕ S_J) → CommonSpec I.m B` of `B₁_pre_common`. -/
def B1PreSecMat (B : ℕ) (hB : I.nA + I.nB ≤ B) :
    ProjMat I.idemp (I.STarg.gamma I.m) (CommonSpec I.m B) where
  entry y c := if c = I.bSource B hB y then I.idemp.ePair y.2.1 y.2.2.1 else 0
  corner y c := by
    split_ifs with h
    · subst h; simp [bSource]
    · simp

lemma B1PreSecMat_mul_B1PreCommonMat (B : ℕ) (hB : I.nA + I.nB ≤ B) :
    (I.B1PreSecMat B hB).mul (I.B1PreCommonMat B hB) = ProjMat.id (I.STarg.gamma I.m) := by
  ext y₁ y₂
  simp only [ProjMat.mul, B1PreSecMat, B1PreCommonMat, ProjMat.id]
  rw [Finset.sum_eq_single (I.bSource B hB y₁)]
  · by_cases h : y₁ = y₂
    · subst h; simp
    · have hne : I.bSource B hB y₁ ≠ I.bSource B hB y₂ := fun heq ↦ h (I.bSource_inj B hB heq)
      simp [h, hne]
  · intro c _ hc; simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end BlockElimInput

end GorensteinSymmetry.Part23
