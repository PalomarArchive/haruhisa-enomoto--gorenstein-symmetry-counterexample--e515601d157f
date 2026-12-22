module

public import GorensteinSymmetry.Part23.Block.SchurTargets
public import GorensteinSymmetry.Part23.Block.ChainInverse

/-! # Realizing the prescribed entries by disjoint chains
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Realize `targetMat` as a finite valid list of `ChainSpec`s. -/
lemma exists_targetChains :
    ∃ (chains : List I.ChainSpec) (hvalid : I.ValidChains chains),
      ∀ (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B)
        (σ τ : (CommonSpec I.m B).Idx)
        (hσ : I.isSourcePos σ.1.val σ.2.2.2) (hτ : I.isTargetPos τ.1.val τ.2.2.2),
        (I.deltaNeumannInv chains hvalid B hB).entry σ τ =
          I.targetMat.entry
            (⟨σ.1.val, I.isSourcePos_lt _ _ hσ⟩, σ.2)
            (⟨τ.1.val, I.isTargetPos_lt _ _ hτ⟩, τ.2) := by
  classical
  -- For each pair `(σ₀, τ₀)` in `CommonSpec B₀`, pick a finite expansion of `targetMat.entry σ₀ τ₀`.
  let expandPair (p : (CommonSpec I.m I.B₀).Idx × (CommonSpec I.m I.B₀).Idx) :
      List I.ChainSpec :=
    if h : I.isSourcePos p.1.1.val p.1.2.2.2 ∧ I.isTargetPos p.2.1.val p.2.2.2.2 then
      (Classical.choose (I.env_corner_span p.1.2.1 p.1.2.2.1 p.2.2.1 p.2.2.2.1
          (I.targetMat.entry p.1 p.2) (I.targetMat.corner p.1 p.2))).map
        fun t ↦
          { uSrc := p.1.1.val
            vTgt := p.2.1.val
            a0 := p.1.2.1
            b0 := p.1.2.2.1
            aEnd := p.2.2.1
            bEnd := p.2.2.2.1
            ySrc := p.1.2.2.2
            yTgt := p.2.2.2.2
            coeff := t.1
            leftPath := t.2.1
            rightPath := t.2.2 }
    else []
  let pairs : List ((CommonSpec I.m I.B₀).Idx × (CommonSpec I.m I.B₀).Idx) :=
    (Finset.univ : Finset ((CommonSpec I.m I.B₀).Idx × (CommonSpec I.m I.B₀).Idx)).toList
  let chains : List I.ChainSpec := pairs.flatMap expandPair
  have hvalid : I.ValidChains chains := by
    intro ch hmem
    rcases List.mem_flatMap.mp hmem with ⟨p, _, hch⟩
    dsimp only [expandPair] at hch
    by_cases h : I.isSourcePos p.1.1.val p.1.2.2.2 ∧ I.isTargetPos p.2.1.val p.2.2.2.2
    · rw [dite_eq_left_of_eq_true (eq_true h)] at hch
      rcases List.mem_map.mp hch with ⟨t, _, rfl⟩
      exact h
    · rw [dite_eq_right_of_eq_false (eq_false h)] at hch
      simp at hch
  refine ⟨chains, hvalid, fun B hB σ τ hσ hτ ↦ ?_⟩
  rw [I.deltaNeumannInv_src_to_tgt chains hvalid B hB σ τ hσ hτ]
  let σ₀ : (CommonSpec I.m I.B₀).Idx := (⟨σ.1.val, I.isSourcePos_lt _ _ hσ⟩, σ.2)
  let τ₀ : (CommonSpec I.m I.B₀).Idx := (⟨τ.1.val, I.isTargetPos_lt _ _ hτ⟩, τ.2)
  -- Convert the `Fin chains.length` sum into a `List.sum` over `chains`.
  have hsum_list :
      (∑ idx : Fin chains.length,
        if σ = I.chainFullNode chains hvalid B hB idx 0 ∧
           τ = I.chainFullNode chains hvalid B hB idx (I.chainSteps (chains[idx.val])).length then
          (chains[idx.val]).coeff •
            (evalPath I.idemp I.arrowVal (chains[idx.val]).leftPath ⊗ₜ[k]
              MulOpposite.op (evalPath I.idemp I.arrowVal (chains[idx.val]).rightPath))
        else 0) =
      (chains.map fun ch ↦
        if σ.1.val = ch.uSrc ∧ σ.2 = (ch.a0, ch.b0, ch.ySrc) ∧
           τ.1.val = ch.vTgt ∧ τ.2 = (ch.aEnd, ch.bEnd, ch.yTgt) then
          ch.coeff •
            (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
              MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath))
        else 0).sum := by
    rw [← Fin.sum_univ_getElem (l := chains.map _)]
    have hlen : (chains.map fun ch ↦
        if σ.1.val = ch.uSrc ∧ σ.2 = (ch.a0, ch.b0, ch.ySrc) ∧
           τ.1.val = ch.vTgt ∧ τ.2 = (ch.aEnd, ch.bEnd, ch.yTgt) then
          ch.coeff •
            (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
              MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath))
        else 0).length = chains.length := List.length_map _
    refine (Finset.sum_equiv (finCongr hlen.symm) (by simp) fun idx _ ↦ ?_)
    simp only [List.getElem_map, finCongr_apply, Fin.val_cast]
    have hiff :
        (σ = I.chainFullNode chains hvalid B hB idx 0 ∧
         τ = I.chainFullNode chains hvalid B hB idx (I.chainSteps (chains[idx.val])).length) ↔
        (σ.1.val = (chains[idx.val]).uSrc ∧ σ.2 = ((chains[idx.val]).a0, (chains[idx.val]).b0, (chains[idx.val]).ySrc) ∧
         τ.1.val = (chains[idx.val]).vTgt ∧ τ.2 = ((chains[idx.val]).aEnd, (chains[idx.val]).bEnd, (chains[idx.val]).yTgt)) := by
      have hstart : I.chainFullNode chains hvalid B hB idx 0 =
          (⟨(chains[idx.val]).uSrc, by
              have := I.isSourcePos_lt _ _ (hvalid _ (List.getElem_mem idx.isLt)).1; omega⟩,
            ((chains[idx.val]).a0, (chains[idx.val]).b0, (chains[idx.val]).ySrc)) := by
        unfold chainFullNode
        simp only [↓reduceDIte, I.chainNode_zero]
      have hend : I.chainFullNode chains hvalid B hB idx (I.chainSteps (chains[idx.val])).length =
          (⟨(chains[idx.val]).vTgt, by
              have := I.isTargetPos_lt _ _ (hvalid _ (List.getElem_mem idx.isLt)).2; omega⟩,
            ((chains[idx.val]).aEnd, (chains[idx.val]).bEnd, (chains[idx.val]).yTgt)) := by
        unfold chainFullNode
        have hpos : (I.chainSteps (chains[idx.val])).length ≠ 0 := by
          have := I.chainSteps_length_ge_two (chains[idx.val]); omega
        simp only [hpos, lt_irrefl, ↓reduceDIte, I.chainNode_end]
      rw [hstart, hend]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨congrArg (fun p : (CommonSpec I.m B).Idx ↦ p.1.val) h1,
               congrArg Prod.snd h1,
               congrArg (fun p : (CommonSpec I.m B).Idx ↦ p.1.val) h2,
               congrArg Prod.snd h2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨Prod.ext (Fin.ext h1) h2, Prod.ext (Fin.ext h3) h4⟩
    simp only [hiff]
  rw [hsum_list]
  -- Evaluate the `flatMap` sum over `pairs`
  have hsum_flatMap : ∀ {α : Type _} (l : List α) (f : α → List (EnvAlg k I.A)),
      (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
    intro α l f
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  dsimp only [chains]
  rw [List.map_flatMap, hsum_flatMap]
  have hpair_eval : ∀ p : (CommonSpec I.m I.B₀).Idx × (CommonSpec I.m I.B₀).Idx,
      ((expandPair p).map fun ch ↦
        if σ.1.val = ch.uSrc ∧ σ.2 = (ch.a0, ch.b0, ch.ySrc) ∧
           τ.1.val = ch.vTgt ∧ τ.2 = (ch.aEnd, ch.bEnd, ch.yTgt) then
          ch.coeff •
            (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
              MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath))
        else 0).sum =
      if p = (σ₀, τ₀) then I.targetMat.entry σ₀ τ₀ else 0 := by
    intro p
    by_cases hp : p = (σ₀, τ₀)
    · subst hp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      dsimp only [expandPair]
      have hst : I.isSourcePos σ₀.1.val σ₀.2.2.2 ∧ I.isTargetPos τ₀.1.val τ₀.2.2.2 := ⟨hσ, hτ⟩
      rw [dite_eq_left_of_eq_true (eq_true hst), List.map_map]
      have hspec := Classical.choose_spec (I.env_corner_span σ₀.2.1 σ₀.2.2.1 τ₀.2.1 τ₀.2.2.1
          (I.targetMat.entry σ₀ τ₀) (I.targetMat.corner σ₀ τ₀))
      conv_rhs => rw [hspec]
      congr 1
      apply List.map_congr_left
      intro t _
      dsimp only [Function.comp_apply, σ₀, τ₀]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      dsimp only [expandPair]
      by_cases hst : I.isSourcePos p.1.1.val p.1.2.2.2 ∧ I.isTargetPos p.2.1.val p.2.2.2.2
      · rw [dite_eq_left_of_eq_true (eq_true hst), List.map_map]
        have hzero : ∀ t ∈ Classical.choose (I.env_corner_span p.1.2.1 p.1.2.2.1 p.2.2.1 p.2.2.2.1
            (I.targetMat.entry p.1 p.2) (I.targetMat.corner p.1 p.2)),
            (if σ.1.val = p.1.1.val ∧ σ.2 = (p.1.2.1, p.1.2.2.1, p.1.2.2.2) ∧
                τ.1.val = p.2.1.val ∧ τ.2 = (p.2.2.1, p.2.2.2.1, p.2.2.2.2) then
              t.1 • (evalPath I.idemp I.arrowVal t.2.1 ⊗ₜ[k]
                MulOpposite.op (evalPath I.idemp I.arrowVal t.2.2))
            else 0) = 0 := by
          intro t _
          apply ite_eq_right_iff.mpr
          rintro ⟨h1, h2, h3, h4⟩
          exfalso
          apply hp
          exact Prod.ext (Prod.ext (Fin.ext h1.symm) h2.symm) (Prod.ext (Fin.ext h3.symm) h4.symm)
        have hmap0 :
            ((Classical.choose (I.env_corner_span p.1.2.1 p.1.2.2.1 p.2.2.1 p.2.2.2.1
              (I.targetMat.entry p.1 p.2) (I.targetMat.corner p.1 p.2))).map
              ((fun ch : I.ChainSpec ↦
                if σ.1.val = ch.uSrc ∧ σ.2 = (ch.a0, ch.b0, ch.ySrc) ∧
                   τ.1.val = ch.vTgt ∧ τ.2 = (ch.aEnd, ch.bEnd, ch.yTgt) then
                  ch.coeff • (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
                    MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath))
                else 0) ∘
              fun t ↦
                { uSrc := p.1.1.val, vTgt := p.2.1.val, a0 := p.1.2.1, b0 := p.1.2.2.1,
                  aEnd := p.2.2.1, bEnd := p.2.2.2.1, ySrc := p.1.2.2.2, yTgt := p.2.2.2.2,
                  coeff := t.1, leftPath := t.2.1, rightPath := t.2.2 })).sum =
            ((Classical.choose (I.env_corner_span p.1.2.1 p.1.2.2.1 p.2.2.1 p.2.2.2.1
              (I.targetMat.entry p.1 p.2) (I.targetMat.corner p.1 p.2))).map (fun _ ↦ (0 : EnvAlg k I.A))).sum := by
          congr 1
          exact List.map_congr_left hzero
        rw [hmap0, List.sum_map_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hst)]; simp
  have hcongr :
      (pairs.map fun p ↦ ((expandPair p).map fun ch ↦
        if σ.1.val = ch.uSrc ∧ σ.2 = (ch.a0, ch.b0, ch.ySrc) ∧
           τ.1.val = ch.vTgt ∧ τ.2 = (ch.aEnd, ch.bEnd, ch.yTgt) then
          ch.coeff •
            (evalPath I.idemp I.arrowVal ch.leftPath ⊗ₜ[k]
              MulOpposite.op (evalPath I.idemp I.arrowVal ch.rightPath))
        else 0).sum).sum =
      (pairs.map fun p ↦ if p = (σ₀, τ₀) then I.targetMat.entry σ₀ τ₀ else 0).sum := by
    congr 1
    exact List.map_congr_left fun p _ ↦ hpair_eval p
  rw [hcongr]
  -- Convert `pairs.map` sum back to `Finset.sum` over `Finset.univ`
  have hfin : (pairs.map fun p ↦ if p = (σ₀, τ₀) then I.targetMat.entry σ₀ τ₀ else 0).sum =
      ∑ p ∈ (Finset.univ : Finset ((CommonSpec I.m I.B₀).Idx × (CommonSpec I.m I.B₀).Idx)),
        if p = (σ₀, τ₀) then I.targetMat.entry σ₀ τ₀ else 0 := by
    dsimp only [pairs]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hfin]
  simp [σ₀, τ₀]

lemma placeAt_physPos (f : I.A) (y : CoordIndex I.m) (a c : Vertex) (z : CoordIndex I.m) :
    placeAt I.idemp I.coords f y (pPos I.m a) (I.coords.physPos c z) =
      if a = Vertex.p ∧ z = y then f * I.idemp.e c else 0 := by
  unfold placeAt
  have hv : (I.coords.physPos c z).2.1 = c := by
    unfold SpecialCoords.physPos
    by_cases h : c ≠ Vertex.p ∧ z = I.coords.exchIdx
    · rw [dite_eq_left_of_eq_true (eq_true h)]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
  rw [hv]
  have hiff : (pPos I.m a = pPos I.m Vertex.p ∧ I.coords.physPos c z = I.coords.physPos c y) ↔
      (a = Vertex.p ∧ z = y) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨congrArg (fun x : FullCoord I.m ↦ x.2.1) h1, (I.coords.physPos_inj h2).2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  simp only [hiff]

lemma placeAt_extraPos (f : I.A) (y : CoordIndex I.m) (a c : Vertex) (hc : c ≠ Vertex.p) :
    placeAt I.idemp I.coords f y (pPos I.m a) (I.coords.extraPos c hc) = 0 := by
  unfold placeAt
  have hv : (I.coords.extraPos c hc).2.1 = c := rfl
  rw [hv]
  have hne : I.coords.extraPos c hc ≠ I.coords.physPos c y :=
    (I.coords.physPos_ne_extraPos c c hc y).symm
  simp [hne]

/-- Fixed valid chain list realizing `targetMat`. -/
def targetChains : List I.ChainSpec := Classical.choose I.exists_targetChains

lemma targetChains_valid : I.ValidChains I.targetChains :=
  (Classical.choose_spec I.exists_targetChains).1

lemma targetChains_spec (B : ℕ) (hB : I.nA + I.nB + I.nInter I.targetChains ≤ B)
    (σ τ : (CommonSpec I.m B).Idx)
    (hσ : I.isSourcePos σ.1.val σ.2.2.2) (hτ : I.isTargetPos τ.1.val τ.2.2.2) :
    (I.deltaNeumannInv I.targetChains I.targetChains_valid B hB).entry σ τ =
      I.targetMat.entry
        (⟨σ.1.val, I.isSourcePos_lt _ _ hσ⟩, σ.2)
        (⟨τ.1.val, I.isTargetPos_lt _ _ hτ⟩, τ.2) :=
  (Classical.choose_spec I.exists_targetChains).2 B hB σ τ hσ hτ

end BlockElimInput

end GorensteinSymmetry.Part23
