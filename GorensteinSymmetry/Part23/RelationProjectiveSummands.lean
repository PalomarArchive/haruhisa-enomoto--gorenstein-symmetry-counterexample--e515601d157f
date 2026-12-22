module

public import GorensteinSymmetry.Part23.RelationEnvelopingCorners
public import GorensteinSymmetry.Part23.RelationProjectiveCone
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Extracting elementary summands from projective retracts -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

abbrev relationSpecLabel (S : ProjSpec) (s : S.Idx) : Vertex × Vertex := (S.src s, S.tgt s)

private theorem relationPairRank_le (i : Vertex × Vertex) : relationPairRank i ≤ 32 := by
  have h := (Vertex.idx i.1).isLt
  unfold relationPairRank
  omega

/-- A nonzero idempotent on a sum of relation projectives has a nonzero
entry between copies of the same elementary projective. -/
theorem relationIdempotent_same_label_entry (S : ProjSpec)
    (M : ProjMat (relationVertexIdempotents k) S S) (hM : M.mul M = M) (hne : M ≠ 0) :
    ∃ s t, relationSpecLabel S s = relationSpecLabel S t ∧ M.entry s t ≠ 0 := by
  by_contra h
  have hlt (s t : S.Idx) (hne' : M.entry s t ≠ 0) :
      relationPairRank (relationSpecLabel S s) < relationPairRank (relationSpecLabel S t) := by
    have hst : relationSpecLabel S s ≠ relationSpecLabel S t := fun hst ↦ h ⟨s, t, hst, hne'⟩
    exact relationPairRank_lt_of_corner_ne_zero k _ _ hst _ (fun hz ↦ hne' ((M.corner s t).symm.trans hz))
  have hrank (n : ℕ) (s t : S.Idx) (hne' : M.entry s t ≠ 0) :
      relationPairRank (relationSpecLabel S s) + n ≤ relationPairRank (relationSpecLabel S t) := by
    induction n generalizing s t with
    | zero => exact (hlt s t hne').le
    | succ n ih =>
      have hsum : (∑ a : S.Idx, M.entry s a * M.entry a t) ≠ 0 := by
        exact fun hz ↦ hne' ((congrArg (fun N : ProjMat (relationVertexIdempotents k) S S ↦ N.entry s t) hM).symm.trans hz)
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      have h₁ := ih s a (left_ne_zero_of_mul ha)
      have h₂ := hlt a t (right_ne_zero_of_mul ha)
      omega
  apply hne
  ext s t
  by_contra hentry
  have hn := hrank 33 s t hentry
  have ht := relationPairRank_le (relationSpecLabel S t)
  omega

private def elemProjLabelEquiv {i j : Vertex × Vertex} (h : i = j) :
    (relationVertexIdempotents k).elemProj i.1 i.2 ≃ₗ[relationEnv k]
      (relationVertexIdempotents k).elemProj j.1 j.2 := by
  subst j
  exact LinearEquiv.refl _ _

private theorem elemProjLabelEquiv_val {i j : Vertex × Vertex} (h : i = j)
    (x : (relationVertexIdempotents k).elemProj i.1 i.2) : (elemProjLabelEquiv k h x).1 = x.1 := by
  subst j
  rfl

/-- A nonzero direct summand of elementary projectives admits an elementary
projective as a direct summand. -/
theorem relationProjectiveSummand_extract (S : ProjSpec)
    (P : Submodule (relationEnv k) (ProjBimod (relationVertexIdempotents k) S))
    (p : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] P) (hp : ∀ x : P, p x.1 = x)
    (hP : P ≠ ⊥) :
    ∃ s : S.Idx, ∃ f : (relationVertexIdempotents k).elemProj (S.src s) (S.tgt s) →ₗ[relationEnv k] P,
      ∃ r : P →ₗ[relationEnv k] (relationVertexIdempotents k).elemProj (S.src s) (S.tgt s),
        ∀ x, r (f x) = x := by
  let q := P.subtype.comp p
  let M := ProjMat.ofLinearMap q
  have hq : q.comp q = q := LinearMap.ext fun x ↦ congrArg Subtype.val (hp (p x))
  have hM : M.mul M = M := by
    apply_fun ProjMat.toLinearMap using Function.LeftInverse.injective ProjMat.ofLinearMap_toLinearMap
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_ofLinearMap, hq]
  have hne : M ≠ 0 := by
    intro hzero
    have hq₀ : q = 0 := (ProjMat.toLinearMap_ofLinearMap q).symm.trans
      ((congrArg ProjMat.toLinearMap hzero).trans ProjMat.toLinearMap_zero)
    apply hP
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hy := LinearMap.congr_fun hq₀ x
    change (p x).1 = 0 at hy
    exact (congrArg Subtype.val (hp ⟨x, hx⟩)).symm.trans hy
  obtain ⟨s, t, hst, hst₀⟩ := relationIdempotent_same_label_entry k S M hM hne
  let E := relationVertexIdempotents k
  let W := E.elemProj (S.src s) (S.tgt s)
  let g := E.elemProjGen (S.src s) (S.tgt s)
  let i := LinearMap.single (relationEnv k) (fun v : S.Idx ↦ E.elemProj (S.src v) (S.tgt v)) s
  let j := LinearMap.proj (R := relationEnv k) (φ := fun v : S.Idx ↦ E.elemProj (S.src v) (S.tgt v)) t
  let f := p.comp i
  let r := (elemProjLabelEquiv k hst.symm).toLinearMap.comp (j.comp P.subtype)
  have hgen : i g = ProjBimod.basisGen (E := E) S s := rfl
  have hval : (r (f g)).1 = M.entry s t := by
    exact (elemProjLabelEquiv_val k hst.symm (j (P.subtype (f g)))).trans (by
      change (q (i g) t).1 = _
      rw [hgen]
      rfl)
  have hcorner : relationPairIdem k (relationSpecLabel S s) * M.entry s t *
      relationPairIdem k (relationSpecLabel S s) = M.entry s t := by
    have h := M.corner s t
    change relationPairIdem k (relationSpecLabel S s) * M.entry s t *
      relationPairIdem k (relationSpecLabel S t) = M.entry s t at h
    exact (congrArg (fun v ↦ relationPairIdem k (relationSpecLabel S s) * M.entry s t * relationPairIdem k v)
      hst).trans h
  obtain ⟨c, hc⟩ := relationPairCorner_eq_smul k (relationSpecLabel S s) (M.entry s t)
  have hcf : r (f g) = c • g := Subtype.ext (hval.trans (hcorner.symm.trans hc))
  have hc₀ : c ≠ 0 := by
    intro hz
    apply hst₀
    exact hcorner.symm.trans (hc.trans (by rw [hz, zero_smul]))
  let r' : P →ₗ[relationEnv k] W := c⁻¹ • r
  have hg : r' (f g) = g := by
    change c⁻¹ • r (f g) = g
    rw [hcf, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  refine ⟨s, f, r', fun x ↦ ?_⟩
  conv_lhs => rw [E.elemProj_eq_smul_gen x]
  rw [map_smul, map_smul, hg]
  exact (E.elemProj_eq_smul_gen x).symm

/-- A retract of a finite sum of elementary projectives is again such a sum. -/
theorem relationProjectiveSummand_decompose (S : ProjSpec)
    (P : Submodule (relationEnv k) (ProjBimod (relationVertexIdempotents k) S))
    (p : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] P) (hp : ∀ x : P, p x.1 = x) :
    ∃ T : ProjSpec, Nonempty (P ≃ₗ[relationEnv k] ProjBimod (relationVertexIdempotents k) T) := by
  induction hn : Module.finrank k P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hP : P = ⊥
    · subst P
      let T : ProjSpec := { Idx := PEmpty, src := PEmpty.elim, tgt := PEmpty.elim }
      let f : (⊥ : Submodule (relationEnv k) (ProjBimod (relationVertexIdempotents k) S)) →ₗ[relationEnv k]
          ProjBimod (relationVertexIdempotents k) T := 0
      have hf : Function.Bijective f :=
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, funext fun s ↦ s.elim⟩⟩
      exact ⟨T, ⟨LinearEquiv.ofBijective f hf⟩⟩
    obtain ⟨s, f, r, hr⟩ := relationProjectiveSummand_extract k S P p hp hP
    let E := relationVertexIdempotents k
    let W := E.elemProj (S.src s) (S.tgt s)
    have hsurj : Function.Surjective r := fun x ↦ ⟨f x, hr x⟩
    let d := splitProjectiveSurjection (R := relationEnv k) (P := P) (Q := W) r hsurj
    let K := LinearMap.ker r
    let Q := K.map P.subtype
    let : Module.Finite k (RelationH0 k)ᵐᵒᵖ := Module.Finite.of_surjective
      (MulOpposite.opLinearEquiv k).toLinearMap (MulOpposite.opLinearEquiv k).surjective
    let : Module.Finite k (relationEnv k) := Module.Finite.tensorProduct k (RelationH0 k) (RelationH0 k)ᵐᵒᵖ
    let : Module.Finite k (ProjBimod E S) := inferInstance
    let : Module.Finite k P := Module.Finite.of_injective (P.subtype.restrictScalars k) P.injective_subtype
    let eK := Submodule.equivMapOfInjective P.subtype P.injective_subtype K
    let q := eK.toLinearMap.comp ((splitProjectiveSurjectionKer (R := relationEnv k) (P := P) (Q := W) r hsurj).comp p)
    have hq (x : Q) : q x.1 = x := by
      obtain ⟨y, rfl⟩ := eK.surjective x
      change eK (splitProjectiveSurjectionKer r hsurj (p (eK y).1)) = eK y
      have hv : (eK y).1 = y.1.1 := Submodule.coe_equivMapOfInjective_apply P.subtype P.injective_subtype K y
      rw [hv, hp, splitProjectiveSurjectionKer_retract]
    have hk : Module.finrank k K = Module.finrank k Q := (eK.restrictScalars k).finrank_eq
    have hK : K.restrictScalars k < (⊤ : Submodule k P) := lt_top_iff_ne_top.mpr (fun he ↦ by
      let g := E.elemProjGen (S.src s) (S.tgt s)
      have hmem : f g ∈ K.restrictScalars k := he.symm ▸ Submodule.mem_top
      have hg := LinearMap.mem_ker.mp (show f g ∈ K from hmem)
      exact relationPairIdem_ne_zero k (relationSpecLabel S s) (congrArg Subtype.val ((hr g).symm.trans hg)))
    have hdim : Module.finrank k Q < n := by
      have hd := @Submodule.finrank_lt_finrank_of_lt k P _ P.addCommGroup _ (K.restrictScalars k) ⊤ _ hK
      rw [finrank_top, hn] at hd
      exact hk ▸ hd
    obtain ⟨T, ⟨e⟩⟩ := ih (Module.finrank k Q) hdim Q q hq rfl
    let T₁ : ProjSpec := { Idx := PUnit, src := fun _ ↦ S.src s, tgt := fun _ ↦ S.tgt s }
    let e₁ : W ≃ₗ[relationEnv k] ProjBimod E T₁ := {
      toFun x _ := x
      invFun y := y PUnit.unit
      left_inv _ := rfl
      right_inv y := funext fun () ↦ rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    exact ⟨T.sum T₁, ⟨d.trans (((eK.trans e).prodCongr e₁).trans (ProjBimod.sumEquiv T T₁).symm)⟩⟩

end GorensteinSymmetry.Part23
