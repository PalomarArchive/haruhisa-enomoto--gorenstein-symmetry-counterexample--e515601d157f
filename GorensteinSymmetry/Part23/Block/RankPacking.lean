module

public import GorensteinSymmetry.Part23.Block.CommonInvolution

/-! # Packing the rank-one summands into the available slots
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Each group of copies contributes one rank-one term for the corresponding
family of labels. Each of the seven fixed labels is a family of size one. -/
abbrev PermIdx := (Fin 7 × Fin I.BFinal) ⊕ Fin (I.BFinal / 16) ⊕ Fin (I.BFinal / I.qIPrime)

/-- The diagonal, the involution, and the edges. -/
abbrev RankIdx := Fin I.BFinal ⊕ I.PermIdx ⊕ I.EdgeIdx I.targetChains

lemma card_RankIdx_le : Fintype.card I.RankIdx ≤ 16 * I.BFinal := by
  simp only [RankIdx, PermIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 : I.BFinal / 16 ≤ I.BFinal := Nat.div_le_self _ _
  have h2 : I.BFinal / I.qIPrime ≤ I.BFinal := Nat.div_le_self _ _
  have h3 : Fintype.card (I.EdgeIdx I.targetChains) ≤ I.BFinal := by
    change I.nDelta I.targetChains ≤ I.BFinal
    unfold BFinal
    have h16q : 1 ≤ 16 * I.qIPrime := by have := I.qIPrime_pos; omega
    calc
      I.nDelta I.targetChains
          ≤ 1 * (I.nA + I.nB + I.nInter I.targetChains + I.nDelta I.targetChains + 1) := by omega
      _ ≤ 16 * I.qIPrime *
            (I.nA + I.nB + I.nInter I.targetChains + I.nDelta I.targetChains + 1) :=
          Nat.mul_le_mul_right _ h16q
  rw [Nat.mul_comm 7]
  omega

/-- Factors have values in the allowed span, including at unused slots. -/
abbrev Factor := Fin I.BFinal → I.allowedSpan

def groupFactor {J X : Type} [DecidableEq J] (e : Fin I.BFinal ≃ J × X)
    (pos : X → CoordIndex I.m) (j : J) : I.Factor :=
  fun u ↦ if (e u).1 = j then ⟨I.gPath (pos (e u).2), I.gPath_mem_allowedSpan _⟩ else 0

def permFactor : I.PermIdx → I.Factor
  | .inl (i,w) => I.groupFactor (Equiv.prodUnique _ Unit).symm (fun _ ↦ I.coords.setAside i) w
  | .inr (.inl j) => I.groupFactor I.dCopies I.coords.dIdx j
  | .inr (.inr j) => I.groupFactor I.otherCopies Subtype.val j

def diagFactor (w : Fin I.BFinal) : I.Factor :=
  fun u ↦ if u = w then ⟨I.ePath, I.ePath_mem_allowedSpan⟩ else 0

def factors : I.RankIdx → I.Factor × I.Factor
  | .inl w => (I.diagFactor w, I.diagFactor w)
  | .inr (.inl i) => (I.permFactor i, I.permFactor i)
  | .inr (.inr e) =>
    let step := I.edgeStep I.targetChains e
    (fun u ↦ if u = I.edgeStartCopy I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge e
              then ⟨step.γ, step.hγ_mem⟩ else 0,
     fun v ↦ if v = I.edgeEndCopy I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge e
              then ⟨step.δ, step.hδ_mem⟩ else 0)

/-- Pack the factors by any injection into the available slots and extend by zero. -/
def rankToSlot : I.RankIdx ↪ Fin I.BFinal × Fin 16 :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    exact I.card_RankIdx_le)).some

def packed : Fin I.BFinal × Fin 16 → I.Factor × I.Factor :=
  Function.extend I.rankToSlot I.factors 0

def αFactor (s : Fin I.BFinal × Fin 16) (u : Fin I.BFinal) : I.A := (I.packed s).1 u
def βFactor (s : Fin I.BFinal × Fin 16) (v : Fin I.BFinal) : I.A := (I.packed s).2 v

lemma αFactor_mem (s : Fin I.BFinal × Fin 16) (u : Fin I.BFinal) : I.αFactor s u ∈ I.allowedSpan :=
  ((I.packed s).1 u).2
lemma βFactor_mem (s : Fin I.BFinal × Fin 16) (v : Fin I.BFinal) : I.βFactor s v ∈ I.allowedSpan :=
  ((I.packed s).2 v).2

def rankPairMat (p : I.Factor × I.Factor) :
    ProjMat I.idemp (WPlusSpec I.BFinal) (HPlusSpec I.BFinal) :=
  I.tensorBlock I.BFinal (fun u _ ↦ p.1 u) (fun _ v ↦ p.2 v)
    (fun u _ ↦ (I.allowedSpan_corner (p.1 u).2).1)
    (fun _ v ↦ (I.allowedSpan_corner (p.2 v).2).1)

lemma gammaMat_rankPairMat (p : I.Factor × I.Factor)
    (x : ((WPlusSpec I.BFinal).gamma I.m).Idx) (y : ((HPlusSpec I.BFinal).gamma I.m).Idx) :
    (I.subst.gammaMat (I.rankPairMat p)).entry x y =
      I.subst.F (p.1 x.1.1) (MatrixSubst.gammaCoord x).1 (MatrixSubst.gammaCoord y).1 ⊗ₜ[k]
        MulOpposite.op (I.subst.F (p.2 y.1.1) (MatrixSubst.gammaCoord y).2 (MatrixSubst.gammaCoord x).2) :=
  I.gamma_tensorBlock _ _ _ _ _ _ _

def diagEEMat : ProjMat I.idemp (WPlusSpec I.BFinal) (HPlusSpec I.BFinal) :=
  ∑ w, I.rankPairMat (I.diagFactor w, I.diagFactor w)

def permMat : ProjMat I.idemp (WPlusSpec I.BFinal) (HPlusSpec I.BFinal) :=
  ∑ i, I.rankPairMat (I.permFactor i, I.permFactor i)

def CMat : ProjMat I.idemp (WPlusSpec I.BFinal) (HPlusSpec I.BFinal) :=
  I.permMat + I.deltaMat I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge

lemma sum_packed_rankPairMat :
    (∑ s, I.rankPairMat (I.packed s)) = I.diagEEMat + I.CMat := by
  have h : ∑ r, I.rankPairMat (I.factors r) = ∑ s, I.rankPairMat (I.packed s) := by
    refine Fintype.sum_of_injective _ I.rankToSlot.injective _ _ ?_ ?_
    · intro s hs
      rw [packed, Function.extend_apply' _ _ _ hs]
      ext x y
      simp [rankPairMat, tensorBlock]
    · intro r
      rw [packed, I.rankToSlot.injective.extend_apply]
  rw [← h]
  simp only [RankIdx, Fintype.sum_sum_type, factors, diagEEMat, CMat, permMat]
  congr 2
  unfold deltaMat
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ext x y
  simp only [rankPairMat, rankOneAt, tensorBlock]
  split_ifs <;> rfl

end BlockElimInput

end GorensteinSymmetry.Part23
