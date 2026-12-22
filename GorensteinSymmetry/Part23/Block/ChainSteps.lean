module

public import GorensteinSymmetry.Part23.Block.Paths

/-! # Realizing a tensor by a chain of elementary steps
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

lemma evalPath_corner {u v : Vertex} (p : GenPath I.arrowSrc I.arrowTgt u v) :
    I.idemp.e u * evalPath I.idemp I.arrowVal p * I.idemp.e v = evalPath I.idemp I.arrowVal p := by
  induction p with
  | nil w => simp [evalPath]
  | @cons w α p ih =>
    simp only [evalPath]
    have h1 := I.arrowVal_corner α
    calc
      I.idemp.e (I.arrowSrc α) * (I.arrowVal α * evalPath I.idemp I.arrowVal p) * I.idemp.e w
          = (I.idemp.e (I.arrowSrc α) * I.arrowVal α) *
              (evalPath I.idemp I.arrowVal p * I.idemp.e w) := by simp only [_root_.mul_assoc]
      _ = (I.idemp.e (I.arrowSrc α) * (I.idemp.e (I.arrowSrc α) * I.arrowVal α * I.idemp.e (I.arrowTgt α))) *
            ((I.idemp.e (I.arrowTgt α) * evalPath I.idemp I.arrowVal p * I.idemp.e w) * I.idemp.e w) := by
          rw [h1, ih]
      _ = (I.idemp.e (I.arrowSrc α) * I.arrowVal α * I.idemp.e (I.arrowTgt α)) *
            (I.idemp.e (I.arrowTgt α) * evalPath I.idemp I.arrowVal p * I.idemp.e w) := by
          have hL : I.idemp.e (I.arrowSrc α) *
              (I.idemp.e (I.arrowSrc α) * I.arrowVal α * I.idemp.e (I.arrowTgt α)) =
              I.idemp.e (I.arrowSrc α) * I.arrowVal α * I.idemp.e (I.arrowTgt α) := by
            simp only [← _root_.mul_assoc, I.idemp.e_mul_self]
          have hR : (I.idemp.e (I.arrowTgt α) * evalPath I.idemp I.arrowVal p * I.idemp.e w) *
              I.idemp.e w =
              I.idemp.e (I.arrowTgt α) * evalPath I.idemp I.arrowVal p * I.idemp.e w := by
            simp only [_root_.mul_assoc, I.idemp.e_mul_self]
          rw [hL, hR]
      _ = I.arrowVal α * evalPath I.idemp I.arrowVal p := by rw [h1, ih]

/-- Any element `z ∈ ePair a0 b0 * Aᵉ * ePair a1 b1` is a finite `k`-linear combination of
`evalPath p ⊗ op (evalPath q)` for `p : a0 → a1`, `q : b1 → b0`. -/
lemma env_corner_span (a0 b0 a1 b1 : Vertex) (z : EnvAlg k I.A)
    (hz : I.idemp.ePair a0 b0 * z * I.idemp.ePair a1 b1 = z) :
    ∃ l : List (k × GenPath I.arrowSrc I.arrowTgt a0 a1 × GenPath I.arrowSrc I.arrowTgt b1 b0),
      z = (l.map fun t ↦
        t.1 • (evalPath I.idemp I.arrowVal t.2.1 ⊗ₜ[k]
          MulOpposite.op (evalPath I.idemp I.arrowVal t.2.2))).sum := by
  rw [← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | add x y ihx ihy =>
    rcases ihx with ⟨lx, hlx⟩
    rcases ihy with ⟨ly, hly⟩
    refine ⟨lx ++ ly, ?_⟩
    rw [_root_.mul_add, _root_.add_mul, List.map_append, List.sum_append, hlx, hly]
  | tmul x y =>
    induction y using MulOpposite.rec' with | h y =>
    have hx : I.idemp.e a0 * (I.idemp.e a0 * x * I.idemp.e a1) * I.idemp.e a1 =
        I.idemp.e a0 * x * I.idemp.e a1 := by
      simp only [_root_.mul_assoc, I.idemp.e_mul_self]
      rw [← _root_.mul_assoc (I.idemp.e a0), I.idemp.e_mul_self]
    have hy : I.idemp.e b1 * (I.idemp.e b1 * y * I.idemp.e b0) * I.idemp.e b0 =
        I.idemp.e b1 * y * I.idemp.e b0 := by
      simp only [_root_.mul_assoc, I.idemp.e_mul_self]
      rw [← _root_.mul_assoc (I.idemp.e b1), I.idemp.e_mul_self]
    rcases I.corner_span a0 a1 (I.idemp.e a0 * x * I.idemp.e a1) hx with ⟨lx, hlx⟩
    rcases I.corner_span b1 b0 (I.idemp.e b1 * y * I.idemp.e b0) hy with ⟨ly, hly⟩
    refine ⟨lx.flatMap (fun tx ↦ ly.map (fun ty ↦ (tx.1 * ty.1, tx.2, ty.2))), ?_⟩
    simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      ← _root_.mul_assoc]
    rw [hlx, hly]
    clear hlx hly hx hy x y
    induction lx with
    | nil => simp
    | cons tx lx ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        TensorProduct.add_tmul, ih]
      congr 1
      clear ih lx
      induction ly with
      | nil => simp
      | cons ty ly ihy =>
        simp only [List.map_cons, List.sum_cons, MulOpposite.op_add, TensorProduct.tmul_add, ihy]
        congr 1
        rw [TensorProduct.smul_tmul', MulOpposite.op_smul, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', smul_smul, mul_comm, TensorProduct.smul_tmul']

/-- An atomic step in a `Δ`-chain: a rank-1 term `γ ⊗ δ` (with `γ, δ ∈ I.allowedSpan`) whose
`Γ`-image maps a single common node `(aSrc, bSrc, ySrc)` to `(aTgt, bTgt, yTgt)` with value `val`
and vanishes on all extra positions. -/
structure StepSpec where
  aSrc : Vertex
  bSrc : Vertex
  ySrc : CoordIndex I.m
  aTgt : Vertex
  bTgt : Vertex
  yTgt : CoordIndex I.m
  γ : I.A
  δ : I.A
  hγ_mem : γ ∈ I.allowedSpan
  hδ_mem : δ ∈ I.allowedSpan
  val : EnvAlg k I.A
  hgamma_common : ∀ (a b c d : Vertex) (y z : CoordIndex I.m),
    I.subst.F γ (pPos I.m a) (I.coords.physPos c z) ⊗ₜ[k]
      MulOpposite.op (I.subst.F δ (pPos I.m d) (I.coords.physPos b y)) =
    if (a, b, y) = (aSrc, bSrc, ySrc) ∧ (c, d, z) = (aTgt, bTgt, yTgt) then val else 0
  hgamma_extra_left : ∀ (a c : Vertex) (hc : c ≠ Vertex.p),
    I.subst.F γ (pPos I.m a) (I.coords.extraPos c hc) = 0
  hgamma_extra_right : ∀ (d b : Vertex) (hb : b ≠ Vertex.p),
    I.subst.F δ (pPos I.m d) (I.coords.extraPos b hb) = 0

/-- Scalar step `(a, b, ySrc) → (a, b, yTgt)` with value `c • ePair a b`. -/
def stepScalar (a b : Vertex) (ySrc yTgt : CoordIndex I.m) (c : k) : I.StepSpec where
  aSrc := a
  bSrc := b
  ySrc := ySrc
  aTgt := a
  bTgt := b
  yTgt := yTgt
  γ := c • I.gElem yTgt a
  δ := I.gElem ySrc b
  hγ_mem := I.allowedSpan.smul_mem c (I.gElem_mem_allowedSpan yTgt a)
  hδ_mem := I.gElem_mem_allowedSpan ySrc b
  val := c • I.idemp.ePair a b
  hgamma_common a' b' c' d' y z := by
    rw [map_smul, Matrix.smul_apply, I.F_gElem_apply, I.F_gElem_apply]
    by_cases hcond : (a', b', y) = (a, b, ySrc) ∧ (c', d', z) = (a, b, yTgt)
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hcond h')]
      rcases Prod.mk.inj hcond.1 with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hcond.2 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp [VertexIdempotents.ePair, TensorProduct.smul_tmul']
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hcond)]
      split_ifs with h1 h2
      · exfalso
        have ha' : a' = a := congrArg (fun x : FullCoord I.m ↦ x.2.1) h1.1
        have hcz := I.coords.physPos_inj h1.2
        have hd' : d' = b := congrArg (fun x : FullCoord I.m ↦ x.2.1) h2.1
        have hby := I.coords.physPos_inj h2.2
        exact hcond ⟨Prod.ext ha' (Prod.ext hby.1 hby.2), Prod.ext hcz.1 (Prod.ext hd' hcz.2)⟩
      · simp
      · simp
      · simp
  hgamma_extra_left a' c' hc' := by
    rw [map_smul, Matrix.smul_apply, I.F_gElem_apply]
    have hne : I.coords.extraPos c' hc' ≠ I.coords.physPos a yTgt :=
      (I.coords.physPos_ne_extraPos a c' hc' yTgt).symm
    simp [hne]
  hgamma_extra_right d' b' hb' := by
    rw [I.F_gElem_apply]
    have hne : I.coords.extraPos b' hb' ≠ I.coords.physPos b ySrc :=
      (I.coords.physPos_ne_extraPos b b' hb' ySrc).symm
    simp [hne]

/-- Left arrow step `(arrowSrc α, b, xIdx) → (arrowTgt α, b, xIdx)` with value
`arrowVal α ⊗ op (e b)`. -/
def stepLeftArrow (α : I.ArrowIdx) (b : Vertex) : I.StepSpec where
  aSrc := I.arrowSrc α
  bSrc := b
  ySrc := I.coords.xIdx
  aTgt := I.arrowTgt α
  bTgt := b
  yTgt := I.coords.xIdx
  γ := I.qArrow α
  δ := I.gElem I.coords.xIdx b
  hγ_mem := I.qArrow_mem_allowedSpan α
  hδ_mem := I.gElem_mem_allowedSpan I.coords.xIdx b
  val := I.arrowVal α ⊗ₜ[k] MulOpposite.op (I.idemp.e b)
  hgamma_common a' b' c' d' y z := by
    rw [I.F_qArrow, Matrix.single_apply, I.F_gElem_apply]
    by_cases hcond : (a', b', y) = (I.arrowSrc α, b, I.coords.xIdx) ∧
        (c', d', z) = (I.arrowTgt α, b, I.coords.xIdx)
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hcond h')]
      rcases Prod.mk.inj hcond.1 with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hcond.2 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hcond)]
      split_ifs with h1 h2
      · exfalso
        have ha' : a' = I.arrowSrc α := (congrArg (fun x : FullCoord I.m ↦ x.2.1) h1.1).symm
        have hcz := I.coords.physPos_inj h1.2.symm
        have hd' : d' = b := congrArg (fun x : FullCoord I.m ↦ x.2.1) h2.1
        have hby := I.coords.physPos_inj h2.2
        exact hcond ⟨Prod.ext ha' (Prod.ext hby.1 hby.2), Prod.ext hcz.1 (Prod.ext hd' hcz.2)⟩
      · simp
      · simp
      · simp
  hgamma_extra_left a' c' hc' := by
    rw [I.F_qArrow, Matrix.single_apply]
    have hne : I.coords.physPos (I.arrowTgt α) I.coords.xIdx ≠ I.coords.extraPos c' hc' :=
      I.coords.physPos_ne_extraPos (I.arrowTgt α) c' hc' I.coords.xIdx
    simp [hne]
  hgamma_extra_right d' b' hb' := by
    rw [I.F_gElem_apply]
    have hne : I.coords.extraPos b' hb' ≠ I.coords.physPos b I.coords.xIdx :=
      (I.coords.physPos_ne_extraPos b b' hb' I.coords.xIdx).symm
    simp [hne]

/-- Right arrow step `(a, arrowTgt β, xIdx) → (a, arrowSrc β, xIdx)` with value
`e a ⊗ op (arrowVal β)`. -/
def stepRightArrow (a : Vertex) (β : I.ArrowIdx) : I.StepSpec where
  aSrc := a
  bSrc := I.arrowTgt β
  ySrc := I.coords.xIdx
  aTgt := a
  bTgt := I.arrowSrc β
  yTgt := I.coords.xIdx
  γ := I.gElem I.coords.xIdx a
  δ := I.qArrow β
  hγ_mem := I.gElem_mem_allowedSpan I.coords.xIdx a
  hδ_mem := I.qArrow_mem_allowedSpan β
  val := I.idemp.e a ⊗ₜ[k] MulOpposite.op (I.arrowVal β)
  hgamma_common a' b' c' d' y z := by
    rw [I.F_gElem_apply, I.F_qArrow, Matrix.single_apply]
    by_cases hcond : (a', b', y) = (a, I.arrowTgt β, I.coords.xIdx) ∧
        (c', d', z) = (a, I.arrowSrc β, I.coords.xIdx)
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hcond h')]
      rcases Prod.mk.inj hcond.1 with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hcond.2 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hcond)]
      split_ifs with h1 h2
      · exfalso
        have ha' : a' = a := congrArg (fun x : FullCoord I.m ↦ x.2.1) h1.1
        have hcz := I.coords.physPos_inj h1.2
        have hd' : d' = I.arrowSrc β := (congrArg (fun x : FullCoord I.m ↦ x.2.1) h2.1).symm
        have hby := I.coords.physPos_inj h2.2.symm
        exact hcond ⟨Prod.ext ha' (Prod.ext hby.1 hby.2), Prod.ext hcz.1 (Prod.ext hd' hcz.2)⟩
      · simp
      · simp
      · simp
  hgamma_extra_left a' c' hc' := by
    rw [I.F_gElem_apply]
    have hne : I.coords.extraPos c' hc' ≠ I.coords.physPos a I.coords.xIdx :=
      (I.coords.physPos_ne_extraPos a c' hc' I.coords.xIdx).symm
    simp [hne]
  hgamma_extra_right d' b' hb' := by
    rw [I.F_qArrow, Matrix.single_apply]
    have hne : I.coords.physPos (I.arrowTgt β) I.coords.xIdx ≠ I.coords.extraPos b' hb' :=
      I.coords.physPos_ne_extraPos (I.arrowTgt β) b' hb' I.coords.xIdx
    simp [hne]

/-- Left arrow steps along a `GenPath` from `u` to `v` at fixed right label `b`. -/
def leftPathSteps (b : Vertex) : ∀ {u v : Vertex}, GenPath I.arrowSrc I.arrowTgt u v → List I.StepSpec
  | _, _, .nil _ => []
  | _, _, .cons α p => I.stepLeftArrow α b :: leftPathSteps b p

/-- Right arrow steps along a `GenPath` from `v` to `u` (walked in reverse, from `u` to `v`)
at fixed left label `a`. -/
def rightPathSteps (a : Vertex) : ∀ {v u : Vertex}, GenPath I.arrowSrc I.arrowTgt v u → List I.StepSpec
  | _, _, .nil _ => []
  | _, _, .cons β q => rightPathSteps a q ++ [I.stepRightArrow a β]

lemma leftPathSteps_prod (b : Vertex) {u v : Vertex} (p : GenPath I.arrowSrc I.arrowTgt u v) :
    I.idemp.ePair u b * ((I.leftPathSteps b p).map StepSpec.val).prod =
      evalPath I.idemp I.arrowVal p ⊗ₜ[k] MulOpposite.op (I.idemp.e b) := by
  induction p with
  | nil w => simp [leftPathSteps, evalPath, VertexIdempotents.ePair]
  | cons α p ih =>
    simp only [leftPathSteps, List.map_cons, List.prod_cons, stepLeftArrow, evalPath]
    have h1 : I.idemp.ePair (I.arrowSrc α) b * (I.arrowVal α ⊗ₜ[k] MulOpposite.op (I.idemp.e b)) =
        (I.arrowVal α ⊗ₜ[k] MulOpposite.op (I.idemp.e b)) * I.idemp.ePair (I.arrowTgt α) b := by
      simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        I.idemp.e_mul_self]
      congr 1
      have hc := I.arrowVal_corner α
      calc
        I.idemp.e (I.arrowSrc α) * I.arrowVal α
            = I.idemp.e (I.arrowSrc α) *
                (I.idemp.e (I.arrowSrc α) * I.arrowVal α * I.idemp.e (I.arrowTgt α)) := by rw [hc]
        _ = (I.idemp.e (I.arrowSrc α) * I.idemp.e (I.arrowSrc α)) * I.arrowVal α *
              I.idemp.e (I.arrowTgt α) := by simp only [_root_.mul_assoc]
        _ = I.arrowVal α * I.idemp.e (I.arrowTgt α) := by
              rw [I.idemp.e_mul_self, hc]
              calc
                I.arrowVal α = I.idemp.e (I.arrowSrc α) * I.arrowVal α * I.idemp.e (I.arrowTgt α) :=
                  hc.symm
                _ = (I.idemp.e (I.arrowSrc α) * I.arrowVal α * I.idemp.e (I.arrowTgt α)) *
                      I.idemp.e (I.arrowTgt α) := by
                        simp only [_root_.mul_assoc, I.idemp.e_mul_self]
                _ = I.arrowVal α * I.idemp.e (I.arrowTgt α) := by rw [hc]
    rw [← _root_.mul_assoc, h1, _root_.mul_assoc, ih]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, I.idemp.e_mul_self]

lemma rightPathSteps_prod (a : Vertex) {v u : Vertex} (q : GenPath I.arrowSrc I.arrowTgt v u) :
    ((I.rightPathSteps a q).map StepSpec.val).prod * I.idemp.ePair a v =
      I.idemp.e a ⊗ₜ[k] MulOpposite.op (evalPath I.idemp I.arrowVal q) := by
  induction q with
  | nil w => simp [rightPathSteps, evalPath, VertexIdempotents.ePair]
  | cons β q ih =>
    simp only [rightPathSteps, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, stepRightArrow, evalPath]
    have h1 : (I.idemp.e a ⊗ₜ[k] MulOpposite.op (I.arrowVal β)) * I.idemp.ePair a (I.arrowSrc β) =
        I.idemp.ePair a (I.arrowTgt β) * (I.idemp.e a ⊗ₜ[k] MulOpposite.op (I.arrowVal β)) := by
      simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        I.idemp.e_mul_self]
      congr 2
      have hc := I.arrowVal_corner β
      calc
        I.idemp.e (I.arrowSrc β) * I.arrowVal β
            = I.idemp.e (I.arrowSrc β) *
                (I.idemp.e (I.arrowSrc β) * I.arrowVal β * I.idemp.e (I.arrowTgt β)) := by rw [hc]
        _ = (I.idemp.e (I.arrowSrc β) * I.idemp.e (I.arrowSrc β)) * I.arrowVal β *
              I.idemp.e (I.arrowTgt β) := by simp only [_root_.mul_assoc]
        _ = I.arrowVal β * I.idemp.e (I.arrowTgt β) := by
              rw [I.idemp.e_mul_self, hc]
              calc
                I.arrowVal β = I.idemp.e (I.arrowSrc β) * I.arrowVal β * I.idemp.e (I.arrowTgt β) :=
                  hc.symm
                _ = (I.idemp.e (I.arrowSrc β) * I.arrowVal β * I.idemp.e (I.arrowTgt β)) *
                      I.idemp.e (I.arrowTgt β) := by
                        simp only [_root_.mul_assoc, I.idemp.e_mul_self]
                _ = I.arrowVal β * I.idemp.e (I.arrowTgt β) := by rw [hc]
    rw [_root_.mul_assoc, h1, ← _root_.mul_assoc, ih]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, I.idemp.e_mul_self]

/-- A single directed `Δ`-chain realizing `coeff • (evalPath leftPath ⊗ op (evalPath rightPath))`
from `(uSrc, a0, b0, ySrc)` to `(vTgt, aEnd, bEnd, yTgt)` through fresh intermediate copies at
position `xIdx`. -/
structure ChainSpec where
  uSrc : ℕ
  vTgt : ℕ
  a0 : Vertex
  b0 : Vertex
  aEnd : Vertex
  bEnd : Vertex
  ySrc : CoordIndex I.m
  yTgt : CoordIndex I.m
  coeff : k
  leftPath : GenPath I.arrowSrc I.arrowTgt a0 aEnd
  rightPath : GenPath I.arrowSrc I.arrowTgt bEnd b0

/-- The full step list of a `ChainSpec`, of length `≥ 2`. -/
def chainSteps (ch : I.ChainSpec) : List I.StepSpec :=
  let mid := I.leftPathSteps ch.b0 ch.leftPath ++ I.rightPathSteps ch.aEnd ch.rightPath
  let sgn : k := ((-1 : ℤ) ^ (mid.length + 2) : k)
  I.stepScalar ch.a0 ch.b0 ch.ySrc I.coords.xIdx (sgn * ch.coeff) ::
    (mid ++ [I.stepScalar ch.aEnd ch.bEnd I.coords.xIdx ch.yTgt 1])

lemma chainSteps_length (ch : I.ChainSpec) :
    (I.chainSteps ch).length =
      (I.leftPathSteps ch.b0 ch.leftPath).length + (I.rightPathSteps ch.aEnd ch.rightPath).length + 2 := by
  simp [chainSteps, Nat.add_assoc]

lemma chainSteps_length_ge_two (ch : I.ChainSpec) : 2 ≤ (I.chainSteps ch).length := by
  rw [I.chainSteps_length]; omega

/-- Product of `val`s along a `ChainSpec` equals `(-1)^len • coeff • (evalPath p ⊗ op (evalPath q))`. -/
lemma chainSteps_prod (ch : I.ChainSpec) :
    ((I.chainSteps ch).map StepSpec.val).prod =
      ((-1 : ℤ) ^ (I.chainSteps ch).length) •
        (ch.coeff • (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
          MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath))) := by
  let L := I.leftPathSteps ch.b0 ch.leftPath
  let R := I.rightPathSteps ch.aEnd ch.rightPath
  have hlen : (I.chainSteps ch).length = L.length + R.length + 2 := I.chainSteps_length ch
  have hmid : (L ++ R).length + 2 = (I.chainSteps ch).length := by
    rw [List.length_append, hlen]
  have hLR : (I.idemp.ePair ch.a0 ch.b0 * (L.map StepSpec.val).prod) *
      ((R.map StepSpec.val).prod * I.idemp.ePair ch.aEnd ch.bEnd) =
      evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
        MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath) := by
    rw [I.leftPathSteps_prod, I.rightPathSteps_prod]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    have hL := I.evalPath_corner ch.leftPath
    have hR := I.evalPath_corner ch.rightPath
    congr 1
    · calc
        evalPath I.idemp I.arrowVal ch.leftPath * I.idemp.e ch.aEnd
            = (I.idemp.e ch.a0 * evalPath I.idemp I.arrowVal ch.leftPath * I.idemp.e ch.aEnd) *
                I.idemp.e ch.aEnd := by rw [hL]
        _ = I.idemp.e ch.a0 * evalPath I.idemp I.arrowVal ch.leftPath *
              (I.idemp.e ch.aEnd * I.idemp.e ch.aEnd) := by simp only [_root_.mul_assoc]
        _ = evalPath I.idemp I.arrowVal ch.leftPath := by rw [I.idemp.e_mul_self, hL]
    · congr 1
      calc
        evalPath I.idemp I.arrowVal ch.rightPath * I.idemp.e ch.b0
            = (I.idemp.e ch.bEnd * evalPath I.idemp I.arrowVal ch.rightPath * I.idemp.e ch.b0) *
                I.idemp.e ch.b0 := by rw [hR]
        _ = I.idemp.e ch.bEnd * evalPath I.idemp I.arrowVal ch.rightPath *
              (I.idemp.e ch.b0 * I.idemp.e ch.b0) := by simp only [_root_.mul_assoc]
        _ = evalPath I.idemp I.arrowVal ch.rightPath := by rw [I.idemp.e_mul_self, hR]
  have hlhs : ((I.chainSteps ch).map StepSpec.val).prod =
      ((((-1 : ℤ) ^ (I.chainSteps ch).length : k) * ch.coeff) • I.idemp.ePair ch.a0 ch.b0) *
        ((L.map StepSpec.val).prod * (R.map StepSpec.val).prod * I.idemp.ePair ch.aEnd ch.bEnd) := by
    conv_lhs => unfold chainSteps
    simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons,
      List.prod_append, List.prod_nil, mul_one, stepScalar, one_smul]
    change ((((-1 : ℤ) ^ ((L ++ R).length + 2) : k) * ch.coeff) • I.idemp.ePair ch.a0 ch.b0) *
      ((L.map StepSpec.val).prod * (R.map StepSpec.val).prod * I.idemp.ePair ch.aEnd ch.bEnd) = _
    rw [hmid]
  rw [hlhs]
  calc
    ((((-1 : ℤ) ^ (I.chainSteps ch).length : k) * ch.coeff) • I.idemp.ePair ch.a0 ch.b0) *
        ((L.map StepSpec.val).prod * (R.map StepSpec.val).prod * I.idemp.ePair ch.aEnd ch.bEnd)
        = (((-1 : ℤ) ^ (I.chainSteps ch).length : k) * ch.coeff) •
            ((I.idemp.ePair ch.a0 ch.b0 * (L.map StepSpec.val).prod) *
              ((R.map StepSpec.val).prod * I.idemp.ePair ch.aEnd ch.bEnd)) := by
            rw [smul_mul_assoc]
            simp only [_root_.mul_assoc]
    _ = (((-1 : ℤ) ^ (I.chainSteps ch).length : k) * ch.coeff) •
          (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
            MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath)) := by rw [hLR]
    _ = ((-1 : ℤ) ^ (I.chainSteps ch).length) •
          (ch.coeff • (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
            MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath))) := by
          rw [mul_smul, ← Int.cast_pow, Int.cast_smul_eq_zsmul k]

/-- Node `(a, b, y)` after `r` steps of `ch` (where `0 ≤ r ≤ len`). -/
def chainNode (ch : I.ChainSpec) (r : ℕ) : Vertex × Vertex × CoordIndex I.m :=
  if h : r < (I.chainSteps ch).length then
    let st := (I.chainSteps ch)[r]
    (st.aSrc, st.bSrc, st.ySrc)
  else
    (ch.aEnd, ch.bEnd, ch.yTgt)

private def StepSpec.src {I : BlockElimInput k} (s : I.StepSpec) := (s.aSrc, s.bSrc, s.ySrc)
private def StepSpec.tgt {I : BlockElimInput k} (s : I.StepSpec) := (s.aTgt, s.bTgt, s.yTgt)

/-- Read the same list of vertices by recording sources followed by the final vertex,
or the initial vertex followed by targets. This invariant composes by concatenation. -/
private def Tracks (l : List I.StepSpec) (x y : Vertex × Vertex × CoordIndex I.m) : Prop :=
  ∀ tail, l.map StepSpec.src ++ y :: tail = x :: (l.map StepSpec.tgt ++ tail)

private lemma Tracks.append {I : BlockElimInput k} {l r : List I.StepSpec} {x y z}
    (hl : I.Tracks l x y) (hr : I.Tracks r y z) : I.Tracks (l ++ r) x z := by
  intro tail
  rw [List.map_append, List.map_append, List.append_assoc, hr, hl, List.append_assoc]

private lemma leftSteps_at (b : Vertex) {u v : Vertex} (p : GenPath I.arrowSrc I.arrowTgt u v) :
    I.Tracks (I.leftPathSteps b p) (u, b, I.coords.xIdx) (v, b, I.coords.xIdx) ∧
      ∀ s ∈ I.leftPathSteps b p, s.ySrc = I.coords.xIdx := by
  induction p with
  | nil => exact ⟨fun _ ↦ rfl, by simp [leftPathSteps]⟩
  | cons α p ih =>
    exact ⟨fun tail ↦ congrArg (_ :: ·) (ih.1 tail), List.forall_mem_cons.mpr ⟨rfl, ih.2⟩⟩

private lemma rightSteps_at (a : Vertex) {u v : Vertex} (p : GenPath I.arrowSrc I.arrowTgt v u) :
    I.Tracks (I.rightPathSteps a p) (a, u, I.coords.xIdx) (a, v, I.coords.xIdx) ∧
      ∀ s ∈ I.rightPathSteps a p, s.ySrc = I.coords.xIdx := by
  induction p with
  | nil => exact ⟨fun _ ↦ rfl, by simp [rightPathSteps]⟩
  | cons α p ih =>
    refine ⟨ih.1.append (r := [I.stepRightArrow a α]) (fun _ ↦ rfl), ?_⟩
    simp only [rightPathSteps, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨ih.2, rfl⟩

private lemma chainNode_get (ch : I.ChainSpec) {r : ℕ} (hr : r ≤ (I.chainSteps ch).length) :
    ((I.chainSteps ch).map StepSpec.src ++ [(ch.aEnd, ch.bEnd, ch.yTgt)])[r]? =
      some (I.chainNode ch r) := by
  unfold chainNode
  split
  · rename_i h
    rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt h), List.length_map,
      Nat.sub_eq_zero_of_le hr, List.getElem?_cons_zero]

lemma chainSteps_src_tgt (ch : I.ChainSpec) (r : ℕ) (hr : r < (I.chainSteps ch).length) :
    let st := (I.chainSteps ch)[r]
    (st.aSrc, st.bSrc, st.ySrc) = I.chainNode ch r ∧
    (st.aTgt, st.bTgt, st.yTgt) = I.chainNode ch (r + 1) := by
  have h : I.Tracks (I.chainSteps ch) (ch.a0, ch.b0, ch.ySrc) (ch.aEnd, ch.bEnd, ch.yTgt) := by
    have hm := (I.leftSteps_at ch.b0 ch.leftPath).1.append (I.rightSteps_at ch.aEnd ch.rightPath).1
    exact fun tail ↦ congrArg (_ :: ·)
      ((hm.append (r := [I.stepScalar ch.aEnd ch.bEnd I.coords.xIdx ch.yTgt 1])
        (z := (ch.aEnd, ch.bEnd, ch.yTgt)) (fun _ ↦ rfl)) tail)
  refine ⟨by simp [chainNode, hr], ?_⟩
  have e := I.chainNode_get ch (r := r+1) hr
  rw [h [], List.append_nil, List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_eq_getElem hr] at e
  exact Option.some.inj e

lemma chainNode_interior (ch : I.ChainSpec) {r : ℕ}
    (h0 : r ≠ 0) (hr : r < (I.chainSteps ch).length) :
    (I.chainNode ch r).2.2 = I.coords.xIdx := by
  simp only [chainNode, hr, ↓reduceDIte]
  cases r with
  | zero => contradiction
  | succ r =>
    have h : ∀ s ∈ (I.chainSteps ch).tail, s.ySrc = I.coords.xIdx := by
      simp only [chainSteps, List.tail_cons, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨⟨(I.leftSteps_at _ _).2, (I.rightSteps_at _ _).2⟩, rfl⟩
    exact h _ (List.getElem_mem (l := (I.chainSteps ch).tail) (n := r)
      (by rw [List.length_tail]; omega))

lemma chainNode_zero (ch : I.ChainSpec) : I.chainNode ch 0 = (ch.a0, ch.b0, ch.ySrc) := by
  unfold chainNode
  have hpos : 0 < (I.chainSteps ch).length := by have := I.chainSteps_length_ge_two ch; omega
  rw [dite_eq_left_of_eq_true (eq_true hpos)]
  rfl

lemma chainNode_end (ch : I.ChainSpec) :
    I.chainNode ch (I.chainSteps ch).length = (ch.aEnd, ch.bEnd, ch.yTgt) := by
  unfold chainNode
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl _))]

end BlockElimInput

end GorensteinSymmetry.Part23
