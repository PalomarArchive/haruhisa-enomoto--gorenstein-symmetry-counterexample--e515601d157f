module

public import GorensteinSymmetry.Part23.Block.ChainMatrix

/-! # The finite geometric series along the chains
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

section Chains

variable (cs : List I.ChainSpec) (hcs : I.ValidChains cs)
  (B : ℕ) (hB : I.nA + I.nB + I.nInter cs ≤ B)

local notation "Δ" => I.deltaCommonMat cs hcs B hB
local notation "node" => I.chainFullNode cs hcs B hB
local notation "spec" => CommonSpec I.m B
local notation "CI" => ProjSpec.Idx (CommonSpec I.m B)

private lemma source_node (i : Fin cs.length) :
    I.isSourcePos (node i 0).1.val (node i 0).2.2.2 := by
  simpa [chainFullNode, I.chainNode_zero] using (hcs _ (List.getElem_mem i.isLt)).1

private lemma target_node (i : Fin cs.length) :
    I.isTargetPos (node i ((I.chainSteps cs[i.val]).length)).1.val (node i ((I.chainSteps cs[i.val]).length)).2.2.2 := by
  have h : (I.chainSteps cs[i.val]).length ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (I.chainSteps_length_ge_two _))
  simpa [chainFullNode, I.chainNode_end, h] using (hcs _ (List.getElem_mem i.isLt)).2

private lemma inter_copy (i : Fin cs.length) (r : ℕ) (hr : r + 1 < (I.chainSteps cs[i.val]).length) :
    (node i (r+1)).1.val = I.nA + I.nB + (I.eInter cs ⟨i, ⟨r, by omega⟩⟩).val := by
  simp [chainFullNode, hr, interCopy]

private lemma edge_source (e : I.EdgeIdx cs) :
    I.isSourcePos (node e.1 e.2.val).1.val (node e.1 e.2.val).2.2.2 ∨
    (node e.1 e.2.val).2.2.2 = I.coords.xIdx := by
  by_cases h : e.2.val = 0
  · rw [h]; exact .inl (I.source_node cs hcs B hB _)
  · exact .inr (I.chainNode_interior _ h e.2.isLt)

private lemma edge_target (e : I.EdgeIdx cs) :
    I.isTargetPos (node e.1 (e.2.val+1)).1.val (node e.1 (e.2.val+1)).2.2.2 ∨
    (node e.1 (e.2.val+1)).2.2.2 = I.coords.xIdx := by
  rcases Nat.lt_or_eq_of_le
      (show e.2.val + 1 ≤ (I.chainSteps cs[e.1.val]).length from e.2.isLt) with h | h
  · exact .inr (I.chainNode_interior _ (Nat.succ_ne_zero _) h)
  · rw [h]; exact .inl (I.target_node cs hcs B hB _)

lemma delta_row_zero (σ : CI) (hs : ¬I.isSourcePos σ.1.val σ.2.2.2)
    (hx : σ.2.2.2 ≠ I.coords.xIdx) (τ : CI) : (Δ).entry σ τ = 0 := by
  refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right (fun he ↦ ?_)
  obtain ⟨rfl,_⟩ := he
  exact (I.edge_source cs hcs B hB e).elim hs hx

lemma delta_col_zero (τ : CI) (ht : ¬I.isTargetPos τ.1.val τ.2.2.2)
    (hx : τ.2.2.2 ≠ I.coords.xIdx) (σ : CI) : (Δ).entry σ τ = 0 := by
  refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right (fun he ↦ ?_)
  obtain ⟨_,rfl⟩ := he
  exact (I.edge_target cs hcs B hB e).elim ht hx

/-- Multiplication by the correction matrix is a sum over incoming edges. -/
private lemma mul_delta (M : ProjMat I.idemp spec spec) (σ τ : CI) :
    (M.mul Δ).entry σ τ = ∑ e : I.EdgeIdx cs,
      if τ = node e.1 (e.2.val+1) then M.entry σ (node e.1 e.2.val) * (I.edgeStep cs e).val else 0 := by
  simp only [ProjMat.mul, deltaCommonMat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single (node e.1 e.2.val)]
  · simp [mul_ite]
  · intro c _ hc; simp [hc]
  · simp

private lemma no_source_end (e : I.EdgeIdx cs) :
    ¬I.isSourcePos (node e.1 (e.2.val+1)).1.val (node e.1 (e.2.val+1)).2.2.2 := by
  intro hs
  rcases Nat.lt_or_eq_of_le
      (show e.2.val + 1 ≤ (I.chainSteps cs[e.1.val]).length from e.2.isLt) with h | h
  · have hc := I.isSourcePos_lt _ _ hs
    rw [I.inter_copy cs hcs B hB _ _ h] at hc
    omega
  · rw [h] at hs
    exact I.not_isSourcePos_and_isTargetPos _ _ ⟨hs, I.target_node cs hcs B hB _⟩

private lemma mul_delta_source (M : ProjMat I.idemp spec spec) (σ τ : CI)
    (ht : I.isSourcePos τ.1.val τ.2.2.2) :
    (M.mul Δ).entry σ τ = 0 := by
  rw [I.mul_delta]
  refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right (fun h ↦ ?_)
  rw [h] at ht
  exact I.no_source_end cs hcs B hB _ ht

/-- An internal vertex has exactly one incoming edge, since the intermediate
copies were allocated injectively and lie outside the endpoint blocks. -/
private lemma mul_delta_interior (M : ProjMat I.idemp spec spec) (σ : CI)
    (i : Fin cs.length) (r : ℕ) (hr : r + 1 < (I.chainSteps cs[i.val]).length) :
    (M.mul Δ).entry σ (node i (r+1)) =
      M.entry σ (node i r) * ((I.chainSteps cs[i.val])[r]'(by omega)).val := by
  rw [I.mul_delta]
  let e₀ : I.EdgeIdx cs := ⟨i, ⟨r, by omega⟩⟩
  rw [Finset.sum_eq_single e₀]
  · exact ite_eq_left rfl
  · rintro ⟨j, ⟨s, hs⟩⟩ _ hne
    refine ite_eq_right fun h ↦ hne ?_
    change node i (r+1) = node j (s+1) at h
    have hc := congrArg (fun v : CI ↦ v.1.val) h
    rw [I.inter_copy cs hcs B hB i r hr] at hc
    rcases Nat.lt_or_eq_of_le (show s + 1 ≤ (I.chainSteps cs[j.val]).length from hs) with hj|hj
    · rw [I.inter_copy cs hcs B hB j s hj] at hc
      have he := (I.eInter cs).injective (Fin.ext (Nat.add_left_cancel hc))
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
      obtain rfl : r = s := congrArg Fin.val (eq_of_heq he)
      rfl
    · rw [hj] at hc
      have := I.isTargetPos_lt _ _ (I.target_node cs hcs B hB j)
      omega
  · simp

/-- A product of more than r edges cannot end at stage r of a chain
before its final vertex. This proves nilpotence without ordering the copies. -/
private lemma delta_pow_early (σ : CI) (i : Fin cs.length) (r : ℕ)
    (hr : r < (I.chainSteps cs[i.val]).length) (n : ℕ) (hn : r < n) :
    ((Δ).pow n).entry σ (node i r) = 0 := by
  induction r generalizing n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [ProjMat.pow_succ]
    exact I.mul_delta_source cs hcs B hB _ _ _ (I.source_node cs hcs B hB _)
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [ProjMat.pow_succ, I.mul_delta_interior cs hcs B hB _ σ i r hr,
        ih (by omega) n (by omega), zero_mul]

lemma deltaCommonMat_pow_zero :
    (Δ).pow (I.maxChainLen cs + 1) = 0 := by
  ext σ τ
  rw [ProjMat.pow_succ, I.mul_delta]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [I.delta_pow_early cs hcs B hB σ e.1 e.2.val e.2.isLt _
    (lt_of_lt_of_le e.2.isLt (I.len_le_maxChainLen cs e.1)), zero_mul, ite_self]

/-- Finite Neumann inverse `(1 + Δ)⁻¹ = ∑_{n=0}^{M} (-1)^n Δ^n` on `CommonSpec I.m B`. -/
def deltaNeumannInv (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) :
    ProjMat I.idemp (CommonSpec I.m B) (CommonSpec I.m B) :=
  ∑ n ∈ Finset.range (I.maxChainLen chains + 1),
    ((-1 : ℤ) ^ n) • (I.deltaCommonMat chains hvalid B hB).pow n

lemma deltaNeumannInv_mul_right (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) :
    (ProjMat.id (CommonSpec I.m B) + I.deltaCommonMat chains hvalid B hB).mul
      (I.deltaNeumannInv chains hvalid B hB) = ProjMat.id (CommonSpec I.m B) :=
  ProjMat.neumann_right _ _ (I.deltaCommonMat_pow_zero chains hvalid B hB)

lemma deltaNeumannInv_mul_left (chains : List I.ChainSpec) (hvalid : I.ValidChains chains)
    (B : ℕ) (hB : I.nA + I.nB + I.nInter chains ≤ B) :
    (I.deltaNeumannInv chains hvalid B hB).mul
      (ProjMat.id (CommonSpec I.m B) + I.deltaCommonMat chains hvalid B hB) =
      ProjMat.id (CommonSpec I.m B) :=
  ProjMat.neumann_left _ _ (I.deltaCommonMat_pow_zero chains hvalid B hB)

/-- Prefix product of the first `r` steps of chain `ch`. -/
def chainPrefixProd (ch : I.ChainSpec) (r : ℕ) : EnvAlg k I.A :=
  (((I.chainSteps ch).take r).map StepSpec.val).prod

lemma chainPrefixProd_succ (ch : I.ChainSpec) (r : ℕ) (hr : r < (I.chainSteps ch).length) :
    I.chainPrefixProd ch (r + 1) = I.chainPrefixProd ch r * ((I.chainSteps ch)[r]).val := by
  unfold chainPrefixProd
  rw [List.take_succ_eq_append_getElem hr, List.map_append, List.map_singleton, List.prod_append,
    List.prod_singleton]

lemma chainPrefixProd_full (ch : I.ChainSpec) :
    I.chainPrefixProd ch (I.chainSteps ch).length = ((I.chainSteps ch).map StepSpec.val).prod := by
  simp [chainPrefixProd]

local notation "R" => I.deltaNeumannInv cs hcs B hB
local notation "oneMat" => ProjMat.id (E := I.idemp) spec

private lemma inverse_entry (σ τ : CI) :
    (R).entry σ τ = (oneMat).entry σ τ - ((R).mul Δ).entry σ τ := by
  have h := I.deltaNeumannInv_mul_left cs hcs B hB
  rw [ProjMat.mul_add, ProjMat.mul_id] at h
  exact eq_sub_iff_add_eq.mpr (congrArg (fun M ↦ M.entry σ τ) h)

/-- Back substitution along the unique edges gives the signed prefix product. -/
private lemma inverse_prefix (σ : CI) (hs : I.isSourcePos σ.1.val σ.2.2.2)
    (i : Fin cs.length) (r : ℕ) (hr : r < (I.chainSteps cs[i.val]).length) :
    (R).entry σ (node i r) =
      ((-1 : ℤ)^r) • ((oneMat).entry σ (node i 0) * I.chainPrefixProd cs[i.val] r) := by
  induction r with
  | zero =>
    rw [I.inverse_entry, I.mul_delta_source cs hcs B hB _ _ _ (I.source_node cs hcs B hB i)]
    simp [chainPrefixProd]
  | succ r ih =>
    have hne : σ ≠ node i (r+1) := by
      intro h
      have hc := I.isSourcePos_lt _ _ hs
      rw [h, I.inter_copy cs hcs B hB i r hr] at hc
      omega
    rw [I.inverse_entry, I.mul_delta_interior cs hcs B hB _ _ i r hr, ih (by omega),
      I.chainPrefixProd_succ _ r (by omega), smul_mul_assoc, mul_assoc, pow_succ, mul_neg_one,
      neg_smul]
    simp [ProjMat.id, hne]

private lemma start_fixes_prod (ch : I.ChainSpec) :
    I.idemp.ePair ch.a0 ch.b0 * ((I.chainSteps ch).map StepSpec.val).prod =
      ((I.chainSteps ch).map StepSpec.val).prod := by
  simp only [chainSteps, List.map_cons, List.prod_cons, stepScalar]
  rw [← mul_assoc, mul_smul_comm, I.idemp.ePair_mul_self]

private lemma inverse_last (σ : CI) (hs : I.isSourcePos σ.1.val σ.2.2.2)
    (i : Fin cs.length) (r : ℕ) (hr : r+1 = (I.chainSteps cs[i.val]).length) :
    -((R).entry σ (node i r) * ((I.chainSteps cs[i.val])[r]'(by omega)).val) =
      if σ = node i 0 then cs[i.val].coeff •
        (evalPath I.idemp I.arrowVal cs[i.val].leftPath ⊗ₜ[k]
          MulOpposite.op (evalPath I.idemp I.arrowVal cs[i.val].rightPath)) else 0 := by
  rw [I.inverse_prefix cs hcs B hB _ hs i r (by omega), smul_mul_assoc, mul_assoc,
    ← I.chainPrefixProd_succ _ r (by omega), ← neg_smul, ← mul_neg_one, ← pow_succ, hr,
    I.chainPrefixProd_full]
  by_cases h : σ = node i 0
  · subst σ
    simp only [ProjMat.id, ↓reduceIte]
    change _ • (I.idemp.ePair cs[i.val].a0 cs[i.val].b0 * _) = _
    rw [I.start_fixes_prod, I.chainSteps_prod, ← mul_smul, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_smul]
  · simp [ProjMat.id, h]

/-- Only the final edge of each chain can contribute to a target column. -/
lemma deltaNeumannInv_src_to_tgt (σ τ : CI)
    (hσ : I.isSourcePos σ.1.val σ.2.2.2) (hτ : I.isTargetPos τ.1.val τ.2.2.2) :
    (R).entry σ τ = ∑ i : Fin cs.length,
        if σ = node i 0 ∧ τ = node i (I.chainSteps cs[i.val]).length then
          cs[i.val].coeff • (evalPath I.idemp I.arrowVal cs[i.val].leftPath ⊗ₜ[k]
            MulOpposite.op (evalPath I.idemp I.arrowVal cs[i.val].rightPath)) else 0 := by
  have hne : σ ≠ τ := by rintro rfl; exact I.not_isSourcePos_and_isTargetPos _ _ ⟨hσ, hτ⟩
  have hid : (oneMat).entry σ τ = 0 := ite_eq_right hne
  rw [I.inverse_entry, hid, zero_sub, I.mul_delta, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlen := I.chainSteps_length_ge_two cs[i.val]
  let t : Fin (I.chainSteps cs[i.val]).length := ⟨_, Nat.sub_lt (by omega) (by decide : 0 < 1)⟩
  have ht : t.val + 1 = (I.chainSteps cs[i.val]).length := by dsimp [t]; omega
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (by
    intro j _ hj
    have hj' : j.val + 1 < (I.chainSteps cs[i.val]).length := by omega
    have hn : τ ≠ node i (j.val+1) := by
      intro h
      have hc := I.isTargetPos_lt _ _ hτ
      rw [h, I.inter_copy cs hcs B hB i j.val hj'] at hc
      omega
    exact ite_eq_right hn)]
  simp only [edgeStep, ht]
  split
  · rename_i h
    rw [I.inverse_last cs hcs B hB σ hσ i t.val ht]
    simp [h]
  · rename_i h
    simp [h]

lemma inverse_row (σ : CI) (h : ∀ c, (Δ).entry σ c = 0) (τ : CI) :
    (R).entry σ τ = (oneMat).entry σ τ := by
  have e := I.deltaNeumannInv_mul_right cs hcs B hB
  rw [ProjMat.add_mul, ProjMat.id_mul] at e
  have he := congrArg (fun M ↦ M.entry σ τ) e
  simpa [ProjMat.add_entry, ProjMat.mul, h] using he

lemma inverse_col (τ : CI) (h : ∀ c, (Δ).entry c τ = 0) (σ : CI) :
    (R).entry σ τ = (oneMat).entry σ τ := by
  rw [I.inverse_entry]
  simp [ProjMat.mul, h]

lemma deltaCommonMat_zero_outside_five (c : CI)
    (hout : c.2.2.2 ≠ SpecialCoords.tIdx ∧ c.2.2.2 ≠ I.coords.exchIdx ∧
      c.2.2.2 ≠ I.coords.xIdx ∧ c.2.2.2 ≠ I.coords.sLIdx ∧ c.2.2.2 ≠ I.coords.sRIdx) :
    (∀ c', (Δ).entry c c' = 0) ∧ (∀ c', (Δ).entry c' c = 0) := by
  refine ⟨I.delta_row_zero cs hcs B hB c ?_ hout.2.2.1,
    I.delta_col_zero cs hcs B hB c ?_ hout.2.2.1⟩
  · simp [isSourcePos, hout.1, hout.2.1, hout.2.2.2.1]
  · simp [isTargetPos, hout.1, hout.2.1, hout.2.2.2.2]

lemma deltaNeumannInv_outside_five (c : CI)
    (hout : c.2.2.2 ≠ SpecialCoords.tIdx ∧ c.2.2.2 ≠ I.coords.exchIdx ∧
      c.2.2.2 ≠ I.coords.xIdx ∧ c.2.2.2 ≠ I.coords.sLIdx ∧ c.2.2.2 ≠ I.coords.sRIdx) :
    (∀ c', (R).entry c c' = (oneMat).entry c c') ∧ (∀ c', (R).entry c' c = (oneMat).entry c' c) :=
  let h := I.deltaCommonMat_zero_outside_five cs hcs B hB c hout
  ⟨I.inverse_row cs hcs B hB c h.1, I.inverse_col cs hcs B hB c h.2⟩

end Chains

end BlockElimInput

end GorensteinSymmetry.Part23
