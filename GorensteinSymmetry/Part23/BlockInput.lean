module

public import GorensteinSymmetry.Part23.BlockCoordinates
public import GorensteinSymmetry.Part23.SchurElimination

/-! # Input and output of the block construction
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

/-- Clean abstract input data for Part 3 block elimination over an arbitrary field `k`. -/
structure BlockElimInput (k : Type u) [Field k] where
  /-- The ordinary associative unital `k`-algebra `A`. -/
  A : Type u
  [ringA : Ring A]
  [algebraA : Algebra k A]
  /-- Orthogonal vertex idempotents `e : Vertex → A` summing to `1`. -/
  idemp : VertexIdempotents k A
  /-- Tensor-space parameter `m > 0` and 22 distinguished common coordinates at `c = line 1`. -/
  m : ℕ
  hm : 0 < m
  coords : SpecialCoords m
  /-- Matrix substitution `F : A → Matrix (FullCoord m) (FullCoord m) A`. -/
  subst : MatrixSubst idemp m
  /-- Finite generating set of arrows of `A` (in diagrammatic order). -/
  ArrowIdx : Type
  [fintypeArrow : Fintype ArrowIdx]
  [decEqArrow : DecidableEq ArrowIdx]
  arrowSrc : ArrowIdx → Vertex
  arrowTgt : ArrowIdx → Vertex
  arrowVal : ArrowIdx → A
  arrowVal_corner : ∀ α, idemp.e (arrowSrc α) * arrowVal α * idemp.e (arrowTgt α) = arrowVal α
  corner_span : ∀ (u v : Vertex) (a : A),
    idemp.e u * a * idemp.e v = a →
    ∃ l : List (k × GenPath arrowSrc arrowTgt u v),
      a = (l.map fun p ↦ p.1 • evalPath idemp arrowVal p.2).sum
  /-- Scalar units from `p` to every vertex `v ≠ p`. -/
  unitFromP : ∀ (v : Vertex), v ≠ Vertex.p → ∀ (i : Vertex) (_α : CoordIdx m v i), A
  unitFromP_corner : ∀ v hv i α,
    idemp.e Vertex.p * unitFromP v hv i α * idemp.e v = unitFromP v hv i α
  F_unitFromP : ∀ v hv i α,
    subst.F (unitFromP v hv i α) = Matrix.single (pPos m i) ⟨v, i, α⟩ (idemp.e i)
  /-- Scalar units from every vertex `v ≠ t` to `t` (landing at `.common ()`). -/
  unitToT : ∀ (v : Vertex), v ≠ Vertex.t → ∀ (i : Vertex) (_α : CoordIdx m v i), A
  unitToT_corner : ∀ v hv i α,
    idemp.e v * unitToT v hv i α * idemp.e Vertex.t = unitToT v hv i α
  F_unitToT : ∀ v hv i α,
    subst.F (unitToT v hv i α) = Matrix.single ⟨v, i, α⟩ ⟨Vertex.t, i, .common ()⟩ (idemp.e i)
  /-- Arrow-reading paths `q_α : p → c` placing `arrowVal α` at `xIdx`. -/
  qArrow : ArrowIdx → A
  qArrow_corner : ∀ α, idemp.e Vertex.p * qArrow α * idemp.e cVtx = qArrow α
  F_qArrow : ∀ α,
    subst.F (qArrow α) =
      Matrix.single (pPos m (arrowSrc α)) (coords.physPos (arrowTgt α) coords.xIdx) (arrowVal α)
  /-- Part 3 `l` and `r` path prescriptions on `D` and `{b_L, b_R, s_L, s_R}`. -/
  exists_l : ∀ (a : k) (f : Fin 16 → A),
    (∀ d, f d ∈ Submodule.span k
      (Set.range (fun p : CoordIndex m × Vertex ↦
          if h : p.2 ≠ Vertex.p ∧ p.1 = coords.exchIdx then
            unitFromP p.2 h.1 p.2 (.extra rfl h.1)
          else
            unitFromP p.1.1.1 p.1.1.2 p.2 (.common p.1.2)) ∪
       Set.range qArrow ∪
       {∑ i : NonP, unitFromP cVtx cVtx_ne_p i.1 (.common coords.exchCoord)})) →
    ∃ l : A,
      idemp.e Vertex.p * l * idemp.e cVtx = l ∧
      subst.F l =
        placeAt idemp coords l coords.bLIdx +
        a • (placeAt idemp coords (idemp.e Vertex.p) coords.sLIdx -
             placeAt idemp coords
               (∑ i : NonP, unitFromP cVtx cVtx_ne_p i.1 (.common coords.exchCoord))
               coords.bRIdx) +
        ∑ d : Fin 16, placeAt idemp coords (f d) (coords.dIdx d)
  exists_r : ∀ (a : k) (f : Fin 16 → A),
    (∀ d, f d ∈ Submodule.span k
      (Set.range (fun p : CoordIndex m × Vertex ↦
          if h : p.2 ≠ Vertex.p ∧ p.1 = coords.exchIdx then
            unitFromP p.2 h.1 p.2 (.extra rfl h.1)
          else
            unitFromP p.1.1.1 p.1.1.2 p.2 (.common p.1.2)) ∪
       Set.range qArrow ∪
       {∑ i : NonP, unitFromP cVtx cVtx_ne_p i.1 (.common coords.exchCoord)})) →
    ∃ r : A,
      idemp.e Vertex.p * r * idemp.e cVtx = r ∧
      subst.F r =
        placeAt idemp coords r coords.bRIdx +
        a • (placeAt idemp coords (idemp.e Vertex.p) coords.sRIdx -
             placeAt idemp coords
               (∑ i : NonP, unitFromP cVtx cVtx_ne_p i.1 (.common coords.exchCoord))
               coords.bLIdx) +
        ∑ d : Fin 16, placeAt idemp coords (f d) (coords.dIdx d)
  /-- Part 2 data: bimodule `V`, stabilized submodule `J ≤ V`, discrepancy projective `S_U`,
  initial projectives `W₀, H₀` with `counts(W₀) - counts(H₀) = E₁` and
  `counts(U) = T^t * E₁ * T - E₁`. -/
  V : Type u
  [addCommGroupV : AddCommGroup V]
  [moduleV : Module (EnvAlg k A) V]
  J : Submodule (EnvAlg k A) V
  S_U : ProjSpec
  W₀ : ProjSpec
  H₀ : ProjSpec
  E₁ : Vertex → Vertex → ℤ
  hE₁ : ∀ a b : Vertex, (W₀.countMatrix a b : ℤ) - (H₀.countMatrix a b : ℤ) = E₁ a b
  hU : ∀ a b : Vertex,
    (S_U.countMatrix a b : ℤ) =
      (∑ i : Vertex, ∑ j : Vertex,
        (multMatrix m i a : ℤ) * E₁ i j * (multMatrix m j b : ℤ)) - E₁ a b
  /-- Functorial extension `Γ(φ) : Γ(S) → U ⊕ J ⊆ U ⊕ V` of maps `φ : S → J`, compatible with
  precomposition by projective bimodule maps. -/
  gammaToUJ : ∀ {S : ProjSpec},
    (ProjBimod idemp S →ₗ[EnvAlg k A] J) →
    (ProjBimod idemp (S.gamma m) →ₗ[EnvAlg k A] ProjBimod idemp S_U × V)
  gammaToUJ_mem : ∀ {S : ProjSpec} (φ : ProjBimod idemp S →ₗ[EnvAlg k A] J) x,
    (gammaToUJ φ x).2 ∈ J
  gammaToUJ_comp : ∀ {S₁ S₂ : ProjSpec} (φ : ProjBimod idemp S₂ →ₗ[EnvAlg k A] J)
    (ψ : ProjBimod idemp S₁ →ₗ[EnvAlg k A] ProjBimod idemp S₂),
    gammaToUJ (φ.comp ψ) = (gammaToUJ φ).comp (subst.gammaMap ψ)
  /-- Finite projective generating family `pJ : S_J → J` whose `Γ`-image is `U ⊕ J`. -/
  S_J : ProjSpec
  pJ : ProjBimod idemp S_J →ₗ[EnvAlg k A] J
  gammaToUJ_pJ_surj : ∀ (u : ProjBimod idemp S_U) (j : J),
    ∃ x : ProjBimod idemp (S_J.gamma m), gammaToUJ pJ x = (u, j.1)

attribute [instance] BlockElimInput.ringA BlockElimInput.algebraA
  BlockElimInput.fintypeArrow BlockElimInput.decEqArrow
  BlockElimInput.addCommGroupV BlockElimInput.moduleV

/-- Complete output bundle of the Part 3 block-elimination construction:
finite projective bimodule specifications `W, H`, bimodule maps `D₀ : W → H` and `θ : W → J`,
a quasi-isomorphism `qi` from `dTop = (Γ D₀, Γ_θ)` to `dBot = (D₀, incl_J ∘ θ)`,
and the exact restriction property `qi.projY (0, (u, v)) = (0, v)` on `U ⊕ V`. -/
structure BlockElimResult {k : Type u} [Field k] (I : BlockElimInput k) where
  W : ProjSpec
  H : ProjSpec
  D₀ : ProjBimod I.idemp W →ₗ[EnvAlg k I.A] ProjBimod I.idemp H
  θ : ProjBimod I.idemp W →ₗ[EnvAlg k I.A] I.J
  qi : TwoTermQuasiIso (R := EnvAlg k I.A)
    (LinearMap.prod (I.subst.gammaMap D₀) (I.gammaToUJ θ))
    (LinearMap.prod D₀ (I.J.subtype.comp θ))
  projY_on_UV : ∀ (u : ProjBimod I.idemp I.S_U) (v : I.V),
    qi.projY (0, (u, v)) = (0, v)

end GorensteinSymmetry.Part23
