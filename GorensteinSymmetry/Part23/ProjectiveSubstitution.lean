module

public import GorensteinSymmetry.Part23.ProjectiveMatrices

/-! # Matrix substitution on projective bimodules
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

/-- Full coordinate index `(v, i, α)` of the matrix substitution `F` at vertex `v` and label `i`. -/
abbrev FullCoord (m : ℕ) : Type := Σ (v i : Vertex), CoordIdx m v i

/-- Vertices other than `p`. -/
abbrev NonP : Type := { v : Vertex // v ≠ Vertex.p }

/-- Common coordinate index set `I = Σ_{v ≠ p} CommonIdx m v` of cardinality `∑_{v ≠ p} z_v`. -/
abbrev CoordIndex (m : ℕ) : Type := Σ (v : NonP), CommonIdx m v.1

/-- The distinguished line vertex `c = 1`. -/
def cVtx : Vertex := Vertex.line ⟨1, by decide⟩

lemma cVtx_ne_p : cVtx ≠ Vertex.p := by decide
lemma cVtx_ne_t : cVtx ≠ Vertex.t := by decide
lemma t_ne_p : Vertex.t ≠ Vertex.p := by decide
lemma o_ne_p : Vertex.o ≠ Vertex.p := by decide

/-- The unique `FullCoord` at vertex `p` on label `i`. -/
def pPos (m : ℕ) (i : Vertex) : FullCoord m := ⟨Vertex.p, i, .common ()⟩

/-- The diagonal matrix `diagE v` representing `F(e_v)` in `Matrix (FullCoord m) (FullCoord m) A`. -/
def diagE {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) (m : ℕ) (v : Vertex) :
    Matrix (FullCoord m) (FullCoord m) A :=
  fun c₁ c₂ ↦ if c₁ = c₂ ∧ c₁.1 = v then E.e c₁.2.1 else 0

/-- A directed path of generating arrows in diagrammatic order. -/
inductive GenPath {ArrowIdx : Type} (src tgt : ArrowIdx → Vertex) : Vertex → Vertex → Type where
  | nil (v : Vertex) : GenPath src tgt v v
  | cons {w : Vertex} (α : ArrowIdx) (p : GenPath src tgt (tgt α) w) : GenPath src tgt (src α) w

/-- Evaluate a `GenPath` in `A` (diagrammatic product order). -/
def evalPath {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) {ArrowIdx : Type} {src tgt : ArrowIdx → Vertex}
    (val : ArrowIdx → A) : ∀ {u v : Vertex}, GenPath src tgt u v → A
  | _, _, .nil v => E.e v
  | _, _, .cons α p => val α * evalPath E val p

/-- Matrix substitution `F : A → Matrix (FullCoord m) (FullCoord m) A` preserving multiplication
and vertex idempotents. -/
structure MatrixSubst {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (E : VertexIdempotents k A) (m : ℕ) where
  F : A →ₗ[k] Matrix (FullCoord m) (FullCoord m) A
  F_mul : ∀ a b : A, F (a * b) = F a * F b
  F_e : ∀ v : Vertex, F (E.e v) = diagE E m v

namespace MatrixSubst

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {E : VertexIdempotents k A} {m : ℕ}
variable (S : MatrixSubst E m)

lemma diagE_mul (v : Vertex) (M : Matrix (FullCoord m) (FullCoord m) A)
    (c₁ c₂ : FullCoord m) :
    (diagE E m v * M) c₁ c₂ = if c₁.1 = v then E.e c₁.2.1 * M c₁ c₂ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : c₁.1 = v
  · rw [Finset.sum_eq_single c₁]
    · simp [diagE, h]
    · intro c _ hc; simp [diagE, Ne.symm hc]
    · intro hm; exact absurd (Finset.mem_univ c₁) hm
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro c _
    simp [diagE, h]

lemma mul_diagE (M : Matrix (FullCoord m) (FullCoord m) A) (v : Vertex)
    (c₁ c₂ : FullCoord m) :
    (M * diagE E m v) c₁ c₂ = if c₂.1 = v then M c₁ c₂ * E.e c₂.2.1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : c₂.1 = v
  · rw [Finset.sum_eq_single c₂]
    · simp [diagE, h]
    · intro c _ hc; simp [diagE, hc]
    · intro hm; exact absurd (Finset.mem_univ c₂) hm
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hcc : c = c₂
    · subst hcc; simp [diagE, h]
    · simp [diagE, hcc]

lemma F_e_mul (v : Vertex) (a : A) (c₁ c₂ : FullCoord m) :
    S.F (E.e v * a) c₁ c₂ = if c₁.1 = v then E.e c₁.2.1 * S.F a c₁ c₂ else 0 := by
  rw [S.F_mul, S.F_e, diagE_mul]

lemma F_mul_e (a : A) (v : Vertex) (c₁ c₂ : FullCoord m) :
    S.F (a * E.e v) c₁ c₂ = if c₂.1 = v then S.F a c₁ c₂ * E.e c₂.2.1 else 0 := by
  rw [S.F_mul, S.F_e, mul_diagE]

lemma F_corner (a : A) (c₁ c₂ : FullCoord m) :
    E.e c₁.2.1 * S.F a c₁ c₂ * E.e c₂.2.1 = S.F a c₁ c₂ := by
  have h1 : S.F (E.e c₁.1 * a * E.e c₂.1) c₁ c₂ = E.e c₁.2.1 * S.F a c₁ c₂ * E.e c₂.2.1 := by
    simp only [S.F_mul_e, S.F_e_mul, ↓reduceIte]
  have h2 : S.F (E.e c₁.1 * a * E.e c₂.1) c₁ c₂ = S.F a c₁ c₂ := by
    have ha : a = ∑ u : Vertex, ∑ v : Vertex, E.e u * a * E.e v := by
      calc
        a = 1 * a * 1 := by simp
        _ = (∑ u : Vertex, E.e u) * a * (∑ v : Vertex, E.e v) := by rw [E.sum_e]
        _ = ∑ u : Vertex, (E.e u * a) * (∑ v : Vertex, E.e v) := by
          rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ u : Vertex, ∑ v : Vertex, E.e u * a * E.e v := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
    conv_rhs => rw [ha]
    simp only [map_sum, Matrix.sum_apply]
    symm
    rw [Finset.sum_eq_single c₁.1]
    · rw [Finset.sum_eq_single c₂.1]
      · intro v _ hv
        simp only [S.F_mul_e, Ne.symm hv, ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_univ c₂.1) hm
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro v _
      rw [S.F_mul_e]
      split_ifs
      · simp only [S.F_e_mul, Ne.symm hu, ↓reduceIte, zero_mul]
      · rfl
    · intro hm; exact absurd (Finset.mem_univ c₁.1) hm
  exact h1.symm.trans h2

/-- The enveloping-algebra substitution `gammaEnv : Aᵉ →ₗ[k] Matrix (FullCoord m × FullCoord m) ... Aᵉ`,
acting by `γ ⊗ op δ ↦ (c_a, c_b), (c_c, c_d) ↦ F(γ)_{c_a, c_c} ⊗ op(F(δ)_{c_d, c_b})`. -/
def gammaEnv :
    EnvAlg k A →ₗ[k]
      Matrix (FullCoord m × FullCoord m) (FullCoord m × FullCoord m) (EnvAlg k A) :=
  TensorProduct.lift
    { toFun := fun γ ↦
        { toFun := fun δ ↦ fun p q ↦
            S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ) q.2 p.2)
          map_add' := fun δ₁ δ₂ ↦ by
            ext p q
            change S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop (δ₁ + δ₂)) q.2 p.2) =
              S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ₁) q.2 p.2) +
              S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ₂) q.2 p.2)
            rw [MulOpposite.unop_add, map_add, Matrix.add_apply, MulOpposite.op_add,
              TensorProduct.tmul_add]
          map_smul' := fun c δ ↦ by
            ext p q
            change S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop (c • δ)) q.2 p.2) =
              c • (S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ) q.2 p.2))
            rw [MulOpposite.unop_smul, map_smul, Matrix.smul_apply, MulOpposite.op_smul,
              TensorProduct.tmul_smul] }
      map_add' := fun γ₁ γ₂ ↦ by
        apply LinearMap.ext; intro δ; ext p q
        change S.F (γ₁ + γ₂) p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ) q.2 p.2) =
          S.F γ₁ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ) q.2 p.2) +
          S.F γ₂ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ) q.2 p.2)
        rw [map_add, Matrix.add_apply, TensorProduct.add_tmul]
      map_smul' := fun c γ ↦ by
        apply LinearMap.ext; intro δ; ext p q
        change S.F (c • γ) p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ) q.2 p.2) =
          c • (S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F (MulOpposite.unop δ) q.2 p.2))
        rw [map_smul, Matrix.smul_apply, TensorProduct.smul_tmul'] }

@[simp] lemma gammaEnv_tmul (γ δ : A) (p q : FullCoord m × FullCoord m) :
    S.gammaEnv (γ ⊗ₜ[k] MulOpposite.op δ) p q =
      S.F γ p.1 q.1 ⊗ₜ[k] MulOpposite.op (S.F δ q.2 p.2) := rfl

lemma gammaEnv_mul (z₁ z₂ : EnvAlg k A) :
    S.gammaEnv (z₁ * z₂) = S.gammaEnv z₁ * S.gammaEnv z₂ := by
  induction z₁ using TensorProduct.inductionOn with
  | add x y ihx ihy => simp [_root_.add_mul, map_add, ihx, ihy]
  | tmul γ₁ δ₁ =>
    induction δ₁ using MulOpposite.rec' with | h δ₁ =>
    induction z₂ using TensorProduct.inductionOn with
    | add x y ihx ihy => simp [_root_.mul_add, map_add, ihx, ihy]
    | tmul γ₂ δ₂ =>
      induction δ₂ using MulOpposite.rec' with | h δ₂ =>
      ext ⟨c_a, c_b⟩ ⟨c_e, c_f⟩
      simp only [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        gammaEnv_tmul, Matrix.mul_apply, S.F_mul]
      rw [Fintype.sum_prod_type]
      have hop : ∀ (c_c : FullCoord m),
          (∑ c_d : FullCoord m,
            (S.F γ₁ c_a c_c * S.F γ₂ c_c c_e) ⊗ₜ[k]
              MulOpposite.op (S.F δ₂ c_f c_d * S.F δ₁ c_d c_b)) =
          (S.F γ₁ c_a c_c * S.F γ₂ c_c c_e) ⊗ₜ[k]
            MulOpposite.op (∑ c_d : FullCoord m, S.F δ₂ c_f c_d * S.F δ₁ c_d c_b) := by
        intro c_c
        rw [← TensorProduct.tmul_sum]
        congr 1
        exact (map_sum MulOpposite.opAddEquiv (fun c_d ↦ S.F δ₂ c_f c_d * S.F δ₁ c_d c_b)
          Finset.univ).symm
      simp only [hop, ← TensorProduct.sum_tmul]

lemma gammaEnv_ePair (a b : Vertex) (p q : FullCoord m × FullCoord m) :
    S.gammaEnv (E.ePair a b) p q =
      if p = q ∧ p.1.1 = a ∧ p.2.1 = b then E.ePair p.1.2.1 p.2.2.1 else 0 := by
  simp only [VertexIdempotents.ePair, gammaEnv_tmul, S.F_e, diagE]
  rcases p with ⟨c₁, c₂⟩
  rcases q with ⟨c₃, c₄⟩
  by_cases h1 : c₁ = c₃ ∧ c₁.1 = a
  · by_cases h2 : c₄ = c₂ ∧ c₄.1 = b
    · rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      simp
    · simp only [h1, ↓reduceIte, h2, MulOpposite.op_zero, TensorProduct.tmul_zero]
      split_ifs with h
      · rcases h with ⟨hpair, _, hc2⟩
        have hc42 : c₄ = c₂ := (Prod.mk.inj hpair).2.symm
        exact absurd ⟨hc42, hc42 ▸ hc2⟩ h2
      · rfl
  · simp only [h1, ↓reduceIte, TensorProduct.zero_tmul]
    split_ifs with h
    · rcases h with ⟨hpair, hc1, _⟩
      exact absurd ⟨(Prod.mk.inj hpair).1, hc1⟩ h1
    · rfl

lemma gammaEnv_corner (z : EnvAlg k A) (p q : FullCoord m × FullCoord m) :
    E.ePair p.1.2.1 p.2.2.1 * S.gammaEnv z p q * E.ePair q.1.2.1 q.2.2.1 = S.gammaEnv z p q := by
  induction z using TensorProduct.inductionOn with
  | add x y ihx ihy =>
    simp only [map_add, Matrix.add_apply, _root_.mul_add, _root_.add_mul, ihx, ihy]
  | tmul γ δ =>
    induction δ using MulOpposite.rec' with | h δ =>
    simp only [gammaEnv_tmul, VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul,
      ← MulOpposite.op_mul, ← _root_.mul_assoc, S.F_corner]

/-- Extract the pair of `FullCoord m` from an index of `ProjSpec.gamma m S'`. -/
def gammaCoord {S' : ProjSpec} (x : (S'.gamma m).Idx) : FullCoord m × FullCoord m :=
  (⟨S'.src x.1, x.2.1, x.2.2.2.1⟩, ⟨S'.tgt x.1, x.2.2.1, x.2.2.2.2⟩)

/-- Action of `Γ` on `ProjMat E S₁ S₂`. -/
def gammaMat {S₁ S₂ : ProjSpec} (M : ProjMat E S₁ S₂) :
    ProjMat E (S₁.gamma m) (S₂.gamma m) where
  entry x y := S.gammaEnv (M.entry x.1 y.1) (gammaCoord x) (gammaCoord y)
  corner x y := S.gammaEnv_corner (M.entry x.1 y.1) (gammaCoord x) (gammaCoord y)

lemma gammaMat_id (S' : ProjSpec) : S.gammaMat (ProjMat.id (E := E) S') = ProjMat.id (S'.gamma m) := by
  ext ⟨s₁, a₁, b₁, α₁, β₁⟩ ⟨s₂, a₂, b₂, α₂, β₂⟩
  simp only [gammaMat, ProjMat.id, gammaCoord]
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [↓reduceIte, S.gammaEnv_ePair]
    by_cases heq : (⟨s₁, a₁, b₁, α₁, β₁⟩ : (S'.gamma m).Idx) = ⟨s₁, a₂, b₂, α₂, β₂⟩
    · cases heq; simp
    · rw [ite_eq_right (fun h ↦ absurd h heq)]
      rw [ite_eq_right]
      rintro ⟨hpair, _, _⟩
      apply heq
      have h1' := (Prod.mk.inj hpair).1
      have h2' := (Prod.mk.inj hpair).2
      have ha : a₁ = a₂ := congrArg (fun c : FullCoord m ↦ c.2.1) h1'
      have hb : b₁ = b₂ := congrArg (fun c : FullCoord m ↦ c.2.1) h2'
      subst ha; subst hb
      have hα : α₁ = α₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h1').2)).2
      have hβ : β₁ = β₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h2').2)).2
      subst hα; subst hβ
      rfl
  · have hne : (⟨s₁, a₁, b₁, α₁, β₁⟩ : (S'.gamma m).Idx) ≠ ⟨s₂, a₂, b₂, α₂, β₂⟩ := by
      intro h; exact hs (congrArg Sigma.fst h)
    simp [hs, hne]

lemma gammaMat_mul {S₁ S₂ S₃ : ProjSpec}
    (M : ProjMat E S₁ S₂) (N : ProjMat E S₂ S₃) :
    S.gammaMat (M.mul N) = (S.gammaMat M).mul (S.gammaMat N) := by
  ext x z
  change S.gammaEnv (∑ s₂ : S₂.Idx, M.entry x.1 s₂ * N.entry s₂ z.1) (gammaCoord x) (gammaCoord z) =
    ∑ y : (S₂.gamma m).Idx,
      S.gammaEnv (M.entry x.1 y.1) (gammaCoord x) (gammaCoord y) *
        S.gammaEnv (N.entry y.1 z.1) (gammaCoord y) (gammaCoord z)
  simp only [map_sum, Matrix.sum_apply, S.gammaEnv_mul, Matrix.mul_apply]
  rw [show (∑ y : (S₂.gamma m).Idx,
        S.gammaEnv (M.entry x.1 y.1) (gammaCoord x) (gammaCoord y) *
          S.gammaEnv (N.entry y.1 z.1) (gammaCoord y) (gammaCoord z)) =
      ∑ s₂ : S₂.Idx, ∑ r : (Σ (a' b' : Vertex), CoordIdx m (S₂.src s₂) a' × CoordIdx m (S₂.tgt s₂) b'),
        S.gammaEnv (M.entry x.1 s₂) (gammaCoord x) (gammaCoord (⟨s₂, r⟩ : (S₂.gamma m).Idx)) *
          S.gammaEnv (N.entry s₂ z.1) (gammaCoord (⟨s₂, r⟩ : (S₂.gamma m).Idx)) (gammaCoord z)
    from Fintype.sum_sigma _]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  have hsub : ∀ p : FullCoord m × FullCoord m,
      S.gammaEnv (M.entry x.1 s₂) (gammaCoord x) p *
        S.gammaEnv (N.entry s₂ z.1) p (gammaCoord z) =
      if p.1.1 = S₂.src s₂ ∧ p.2.1 = S₂.tgt s₂ then
        S.gammaEnv (M.entry x.1 s₂) (gammaCoord x) p *
          S.gammaEnv (N.entry s₂ z.1) p (gammaCoord z)
      else 0 := by
    intro p
    split_ifs with hp
    · rfl
    · have hM : M.entry x.1 s₂ = M.entry x.1 s₂ * E.ePair (S₂.src s₂) (S₂.tgt s₂) :=
        (M.corner_right x.1 s₂).symm
      rw [hM, S.gammaEnv_mul, Matrix.mul_apply]
      have hzero : (∑ q : FullCoord m × FullCoord m,
          S.gammaEnv (M.entry x.1 s₂) (gammaCoord x) q *
            S.gammaEnv (E.ePair (S₂.src s₂) (S₂.tgt s₂)) q p) = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        rw [S.gammaEnv_ePair]
        split_ifs with hq
        · rcases hq with ⟨rfl, h1, h2⟩
          exact absurd ⟨h1, h2⟩ hp
        · simp
      rw [hzero, zero_mul]
  let P_pred (p : FullCoord m × FullCoord m) : Prop := p.1.1 = S₂.src s₂ ∧ p.2.1 = S₂.tgt s₂
  have hsum :
      (∑ p : FullCoord m × FullCoord m,
        S.gammaEnv (M.entry x.1 s₂) (gammaCoord x) p *
          S.gammaEnv (N.entry s₂ z.1) p (gammaCoord z)) =
      ∑ p : { p : FullCoord m × FullCoord m // P_pred p },
        S.gammaEnv (M.entry x.1 s₂) (gammaCoord x) p.1 *
          S.gammaEnv (N.entry s₂ z.1) p.1 (gammaCoord z) := by
    let g : FullCoord m × FullCoord m → EnvAlg k A := fun p ↦
      S.gammaEnv (M.entry x.1 s₂) (gammaCoord x) p *
        S.gammaEnv (N.entry s₂ z.1) p (gammaCoord z)
    calc
      ∑ p : FullCoord m × FullCoord m, g p
          = ∑ p : FullCoord m × FullCoord m, if P_pred p then g p else 0 :=
        Finset.sum_congr rfl fun p _ ↦ hsub p
      _ = ∑ p ∈ Finset.univ.filter P_pred, g p := (Finset.sum_filter P_pred g).symm
      _ = ∑ p : { p : FullCoord m × FullCoord m // P_pred p }, g p.1 :=
        Finset.sum_subtype (Finset.univ.filter P_pred) (fun p ↦ by simp) g
  rw [hsum]
  let e : (Σ (a' b' : Vertex), CoordIdx m (S₂.src s₂) a' × CoordIdx m (S₂.tgt s₂) b') ≃
      { p : FullCoord m × FullCoord m // P_pred p } :=
    { toFun := fun ⟨a', b', α, β⟩ ↦ ⟨(⟨S₂.src s₂, a', α⟩, ⟨S₂.tgt s₂, b', β⟩), rfl, rfl⟩
      invFun := fun ⟨(⟨v₁, a', α⟩, ⟨v₂, b', β⟩), hv₁, hv₂⟩ ↦
        ⟨a', b', hv₁ ▸ α, hv₂ ▸ β⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨⟨⟨v₁, a', α⟩, ⟨v₂, b', β⟩⟩, hv₁, hv₂⟩
        dsimp [P_pred] at hv₁ hv₂
        subst hv₁; subst hv₂; rfl }
  rw [← Equiv.sum_comp e]
  rfl

/-- Functor `Γ` on `Aᵉ`-linear maps between projective bimodules. -/
def gammaMap {S₁ S₂ : ProjSpec} (f : ProjBimod E S₁ →ₗ[EnvAlg k A] ProjBimod E S₂) :
    ProjBimod E (S₁.gamma m) →ₗ[EnvAlg k A] ProjBimod E (S₂.gamma m) :=
  (S.gammaMat (ProjMat.ofLinearMap f)).toLinearMap

lemma gammaMap_toLinearMap {S₁ S₂ : ProjSpec} (M : ProjMat E S₁ S₂) :
    S.gammaMap M.toLinearMap = (S.gammaMat M).toLinearMap := by
  simp [gammaMap, ProjMat.ofLinearMap_toLinearMap]

lemma gammaMap_id (S' : ProjSpec) :
    S.gammaMap (LinearMap.id (R := EnvAlg k A) (M := ProjBimod E S')) = LinearMap.id := by
  rw [← ProjMat.toLinearMap_id (E := E) S', S.gammaMap_toLinearMap, S.gammaMat_id,
    ProjMat.toLinearMap_id]

lemma gammaMap_comp {S₁ S₂ S₃ : ProjSpec}
    (g : ProjBimod E S₂ →ₗ[EnvAlg k A] ProjBimod E S₃)
    (f : ProjBimod E S₁ →ₗ[EnvAlg k A] ProjBimod E S₂) :
    S.gammaMap (g.comp f) = (S.gammaMap g).comp (S.gammaMap f) := by
  rw [← ProjMat.toLinearMap_ofLinearMap g, ← ProjMat.toLinearMap_ofLinearMap f,
    ← ProjMat.toLinearMap_mul, S.gammaMap_toLinearMap, S.gammaMap_toLinearMap,
    S.gammaMap_toLinearMap, S.gammaMat_mul, ProjMat.toLinearMap_mul]

end MatrixSubst

end GorensteinSymmetry.Part23
