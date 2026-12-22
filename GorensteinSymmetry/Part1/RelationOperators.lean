module

public import GorensteinSymmetry.Part1.Recognition
public import GorensteinSymmetry.Part1.MatrixProductOperators

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! # Substitution of relations, injectivity of pullback and the functor `F : ARep k → ARep k` -/

section RelationSubstitution

variable (k : Type u) [Field k]

/-- Matrices of relation symbols `CoordIdx m₀ u i × CoordIdx m₀ w j → RelPoly k i j`. -/
abbrev RelMat (u w : Vertex) : Type u :=
  ∀ (i j : Vertex), CoordIdx m₀ u i → CoordIdx m₀ w j → RelPoly k i j

/-- Embed a `RelCommonOp k` on line vertices `line a → line b` into `RelMat k` (zero on extra). -/
noncomputable def embedRelLineOp (a b : Fin 13) (O : RelCommonOp k) :
    RelMat k (.line a) (.line b) :=
  fun i j α β ↦
    match α, β with
    | .common h₁, .common h₂ => O i j (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂)
    | _, _ => 0

lemma relDiff_embedRelLineOp (a b : Fin 13) (O : RelCommonOp k)
    (i j : Vertex) (α : CoordIdx m₀ (.line a) i) (β : CoordIdx m₀ (.line b) j) :
    relDiff k (embedRelLineOp k a b O i j α β) =
      embedLineOp k a b (fun u w x y ↦ relDiff k (O u w x y)) i j α β := by
  cases α <;> cases β <;> simp [embedRelLineOp, embedLineOp]

/-! #### Explicit evaluation of `blockQMat * opStep` -/

/-- Support condition on `(x, z)` for a nonzero entry of `blockQMat k I r * opStep k I.1`. -/
def lineBlockCond (I : LineInterval) (x z : PosVec m₀) : Prop :=
  (∀ p ∈ I.1.activePos, x p = ⟨0, m₀_pos⟩) ∧
  x auxPos1 = ⟨0, m₀_pos⟩ ∧ x auxPos2 = ⟨0, m₀_pos⟩ ∧
  z auxPos1 = ⟨0, m₀_pos⟩ ∧ z auxPos2 = ⟨0, m₀_pos⟩ ∧
  (∀ p ∉ I.1.activePos, z p = x p) ∧
  (∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start → z p = ⟨0, m₀_pos⟩)

noncomputable instance (I : LineInterval) (x z : PosVec m₀) : Decidable (lineBlockCond I x z) :=
  Classical.dec _

/-- Row tag read from the first slot of `I` in output vector `z`. -/
def rowTagOfPos (I : LineInterval) (z : PosVec m₀) : Tag m₀ :=
  (z (slotPos1 I.1.start), z (slotPos2 I.1.start))

lemma ulzrMat_apply (I : LineInterval) (r : Fin b₀) (s : Bool) (z y : PosVec m₀) :
    ulzrMat k I r s z y =
      if y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
         z auxPos1 = ⟨0, m₀_pos⟩ ∧ z auxPos2 = ⟨0, m₀_pos⟩ ∧
         (∀ p ∉ I.1.activePos, z p = y p) ∧
         (∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start → z p = ⟨0, m₀_pos⟩) ∧
         lineMask I r s (Function.update (Function.update y auxPos1 (z (slotPos1 I.1.start)))
           auxPos2 (z (slotPos2 I.1.start))) = true
      then 1 else 0 := by
  have h1 : 2 * I.1.start.val + 2 * I.1.len ≤ 24 := by have := I.1.hbound; omega
  have hlen_pos : 0 < I.1.len := by rcases I.2 with h | h <;> omega
  have hs1_in : slotPos1 I.1.start ∈ I.1.activePos := by
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1]
    omega
  have hs2_in : slotPos2 I.1.start ∈ I.1.activePos := by
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos2]
    omega
  have ha1_out : auxPos1 ∉ I.1.activePos := by
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, auxPos1]
    omega
  have ha2_out : auxPos2 ∉ I.1.activePos := by
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, auxPos2]
    omega
  -- Write out the 4-factor matrix product step by step via exact unique witnesses
  let w0 : PosVec m₀ :=
    Function.update (Function.update y auxPos1 (z (slotPos1 I.1.start)))
      auxPos2 (z (slotPos2 I.1.start))
  let u0 : PosVec m₀ :=
    fun p ↦ if 2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + 2 * I.1.len
      then ⟨0, m₀_pos⟩ else w0 p
  have hzr : ∀ w, zrMat k I r s w y =
      if (∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → w p = y p) ∧
         y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
         lineMask I r s w = true
      then 1 else 0 := fun w ↦ by
    rw [zrMat, maskZMat, diagMask, Matrix.diagonal_mul, opRFull_apply]
    by_cases hm : lineMask I r s w = true <;> by_cases hr :
        (∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → w p = y p) ∧
          y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ <;>
      simp [hm, hr]
  have hu0_eq : ∀ p : Fin 26, p ∈ I.1.activePos ↔
      (2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + 2 * I.1.len) := fun p ↦ by
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [ulzrMat, lzrMat, Matrix.mul_apply]
  -- Collapse sum over u via opUSlot_apply, and sum over w via opLRange_apply!
  have hlzr : ∀ u, (opLRange (k := k) m₀_pos (2 * I.1.start.val) (2 * I.1.len) h1 *
      zrMat k I r s) u y =
      if y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
         (∀ p ∈ I.1.activePos, u p = ⟨0, m₀_pos⟩) ∧
         (∀ p ∉ I.1.activePos, p ≠ auxPos1 → p ≠ auxPos2 → u p = y p) ∧
         lineMask I r s (Function.update (Function.update y auxPos1 (u auxPos1))
           auxPos2 (u auxPos2)) = true
      then 1 else 0 := fun u ↦ by
    rw [Matrix.mul_apply]
    let wu : PosVec m₀ := Function.update (Function.update y auxPos1 (u auxPos1)) auxPos2 (u auxPos2)
    rw [Finset.sum_eq_single wu]
    · rw [opLRange_apply, hzr]
      have hwu_off : ∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → wu p = y p := fun p hp1 hp2 ↦ by
        simp [wu, hp1, hp2]
      have hu_iff :
          (u = fun p ↦ if 2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + 2 * I.1.len
            then ⟨0, m₀_pos⟩ else wu p) ↔
          ((∀ p ∈ I.1.activePos, u p = ⟨0, m₀_pos⟩) ∧
           (∀ p ∉ I.1.activePos, p ≠ auxPos1 → p ≠ auxPos2 → u p = y p)) := by
        constructor
        · intro heq
          refine ⟨fun p hp ↦ ?_, fun p hp hp1 hp2 ↦ ?_⟩
          · rw [heq]; dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hu0_eq p).mp hp) h)]
          · rw [heq]; dsimp only
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq p).mpr h) hp)]
            exact hwu_off p hp1 hp2
        · rintro ⟨hin, hout⟩
          funext p
          by_cases hp : p ∈ I.1.activePos
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hu0_eq p).mp hp) h)]; exact hin p hp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq p).mpr h) hp)]
            by_cases hp1 : p = auxPos1
            · subst hp1; simp [wu, auxPos1_ne_auxPos2]
            · by_cases hp2 : p = auxPos2
              · subst hp2; simp [wu]
              · rw [hwu_off p hp1 hp2]; exact hout p hp hp1 hp2
      by_cases hc1 : (∀ p ∈ I.1.activePos, u p = ⟨0, m₀_pos⟩) ∧
          (∀ p ∉ I.1.activePos, p ≠ auxPos1 → p ≠ auxPos2 → u p = y p)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hu_iff.mpr hc1) h), one_mul]
        by_cases hy1 : y auxPos1 = ⟨0, m₀_pos⟩ <;> by_cases hy2 : y auxPos2 = ⟨0, m₀_pos⟩ <;>
          by_cases hm : lineMask I r s wu = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hwu_off, hy1, hy2, hm⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy1, hy2, hc1.1, hc1.2, hm⟩ h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2.2 hm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2.2.2 hm)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2.1 hy2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hy2)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2.1 hy2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hy2)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hy1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hy1)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hy1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hy1)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hy1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hy1)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hy1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hy1)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hu_iff.mp h) hc1), zero_mul]
        symm; rw [ite_eq_right_iff]; rintro ⟨_, _, hin, hout, _⟩; exact absurd ⟨hin, hout⟩ hc1
    · intro w _ hne
      rw [opLRange_apply, hzr]
      by_cases hL : u = fun p ↦ if 2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + 2 * I.1.len
          then ⟨0, m₀_pos⟩ else w p
      · by_cases hR : (∀ p : Fin 26, p ≠ auxPos1 → p ≠ auxPos2 → w p = y p) ∧
            y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧ lineMask I r s w = true
        · exfalso; apply hne
          funext p
          by_cases hp2 : p = auxPos2
          · subst hp2
            have hu2 := congrFun hL auxPos2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq auxPos2).mpr h) ha2_out)] at hu2
            simp [wu, hu2]
          · by_cases hp1 : p = auxPos1
            · subst hp1
              have hu1 := congrFun hL auxPos1
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq auxPos1).mpr h) ha1_out)] at hu1
              simp [wu, auxPos1_ne_auxPos2, hu1]
            · simp [wu, hp1, hp2, hR.1 p hp1 hp2]
        · simp [hR]
      · simp [hL]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single u0]
  · rw [opUSlot_apply, hlzr]
    have hu0_s1 : u0 (slotPos1 I.1.start) = ⟨0, m₀_pos⟩ := by
      dsimp only [u0]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hu0_eq _).mp hs1_in) h)]
    have hu0_s2 : u0 (slotPos2 I.1.start) = ⟨0, m₀_pos⟩ := by
      dsimp only [u0]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hu0_eq _).mp hs2_in) h)]
    have hu0_a1 : u0 auxPos1 = z (slotPos1 I.1.start) := by
      dsimp only [u0]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq _).mpr h) ha1_out)]
      simp [w0, auxPos1_ne_auxPos2]
    have hu0_a2 : u0 auxPos2 = z (slotPos2 I.1.start) := by
      dsimp only [u0]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq _).mpr h) ha2_out)]
      simp [w0]
    have hu0_in : ∀ p ∈ I.1.activePos, u0 p = ⟨0, m₀_pos⟩ := fun p hp ↦ by
      dsimp only [u0]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hu0_eq _).mp hp) h)]
    have hu0_out : ∀ p ∉ I.1.activePos, p ≠ auxPos1 → p ≠ auxPos2 → u0 p = y p :=
      fun p hp hp1 hp2 ↦ by
        dsimp only [u0]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq _).mpr h) hp)]
        simp [w0, hp1, hp2]
    rw [hu0_s1, hu0_s2, hu0_a1, hu0_a2]
    have hz_iff : y auxPos1 = ⟨0, m₀_pos⟩ → y auxPos2 = ⟨0, m₀_pos⟩ →
        ((z = Function.update (Function.update (Function.update (Function.update u0 auxPos2 ⟨0, m₀_pos⟩)
              (slotPos2 I.1.start) (z (slotPos2 I.1.start))) auxPos1 ⟨0, m₀_pos⟩)
              (slotPos1 I.1.start) (z (slotPos1 I.1.start))) ↔
         (z auxPos1 = ⟨0, m₀_pos⟩ ∧ z auxPos2 = ⟨0, m₀_pos⟩ ∧
          (∀ p ∉ I.1.activePos, z p = y p) ∧
          (∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start → z p = ⟨0, m₀_pos⟩))) := by
      intro hy1 hy2
      constructor
      · intro heq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [heq]; simp [(slotPos1_ne_auxPos1 _).symm]
        · rw [heq]; simp [(slotPos1_ne_auxPos2 _).symm, auxPos1_ne_auxPos2.symm, (slotPos2_ne_auxPos2 _).symm]
        · intro p hp
          by_cases hp1 : p = auxPos1
          · subst hp1; rw [heq]; simp [(slotPos1_ne_auxPos1 _).symm, hy1]
          · by_cases hp2 : p = auxPos2
            · subst hp2; rw [heq]; simp [(slotPos1_ne_auxPos2 _).symm, auxPos1_ne_auxPos2.symm, (slotPos2_ne_auxPos2 _).symm, hy2]
            · have hs1p : p ≠ slotPos1 I.1.start := fun h ↦ hp (h ▸ hs1_in)
              have hs2p : p ≠ slotPos2 I.1.start := fun h ↦ hp (h ▸ hs2_in)
              rw [heq]; simp [hs1p, hs2p, hp1, hp2, hu0_out p hp hp1 hp2]
        · intro p hp hs1p hs2p
          have hp1 : p ≠ auxPos1 := fun h ↦ ha1_out (h ▸ hp)
          have hp2 : p ≠ auxPos2 := fun h ↦ ha2_out (h ▸ hp)
          rw [heq]; simp [hs1p, hs2p, hp1, hp2, hu0_in p hp]
      · rintro ⟨hz1, hz2, hout, hin⟩
        funext p
        by_cases hs1p : p = slotPos1 I.1.start
        · subst hs1p; simp
        · by_cases hp1 : p = auxPos1
          · subst hp1; simp [(slotPos1_ne_auxPos1 _).symm, hz1]
          · by_cases hs2p : p = slotPos2 I.1.start
            · subst hs2p; simp [hs1p, hp1]
            · by_cases hp2 : p = auxPos2
              · subst hp2; simp [hs1p, hp1, hs2p, hz2]
              · simp only [Function.update_of_ne hs1p, Function.update_of_ne hp1,
                  Function.update_of_ne hs2p, Function.update_of_ne hp2]
                by_cases hp : p ∈ I.1.activePos
                · rw [hu0_in p hp]; exact hin p hp hs1p hs2p
                · rw [hu0_out p hp hp1 hp2]; exact hout p hp
    by_cases hy : y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩
    · have hiff := hz_iff hy.1 hy.2
      by_cases hz : z auxPos1 = ⟨0, m₀_pos⟩ ∧ z auxPos2 = ⟨0, m₀_pos⟩ ∧
          (∀ p ∉ I.1.activePos, z p = y p) ∧
          (∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start → z p = ⟨0, m₀_pos⟩)
      · have hL := hiff.mpr hz
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hL, rfl, rfl⟩ h), one_mul]
        by_cases hm : lineMask I r s w0 = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy.1, hy.2, hu0_in, hu0_out, hm⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy.1, hy.2, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hm⟩ h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2.2.2 hm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2.2.2.2.2 hm)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h.1) hz), zero_mul]
        symm; rw [ite_eq_right_iff]; rintro ⟨_, _, h3, h4, h5, h6, _⟩; exact absurd ⟨h3, h4, h5, h6⟩ hz
    · have h0R : (if y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
          (∀ p ∈ I.1.activePos, u0 p = ⟨0, m₀_pos⟩) ∧
          (∀ p ∉ I.1.activePos, p ≠ auxPos1 → p ≠ auxPos2 → u0 p = y p) ∧
          lineMask I r s w0 = true then (1 : k) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hy
      rw [h0R, mul_zero]
      symm; rw [ite_eq_right_iff]; rintro ⟨h1', h2', _⟩; exact absurd ⟨h1', h2'⟩ hy
  · intro u _ hu
    rw [opUSlot_apply, hlzr]
    by_cases h1 : z = Function.update (Function.update (Function.update (Function.update u auxPos2 ⟨0, m₀_pos⟩)
          (slotPos2 I.1.start) (u auxPos2)) auxPos1 ⟨0, m₀_pos⟩) (slotPos1 I.1.start) (u auxPos1) ∧
        u (slotPos1 I.1.start) = ⟨0, m₀_pos⟩ ∧ u (slotPos2 I.1.start) = ⟨0, m₀_pos⟩
    · by_cases h2 : y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
          (∀ p ∈ I.1.activePos, u p = ⟨0, m₀_pos⟩) ∧
          (∀ p ∉ I.1.activePos, p ≠ auxPos1 → p ≠ auxPos2 → u p = y p) ∧
          lineMask I r s (Function.update (Function.update y auxPos1 (u auxPos1))
            auxPos2 (u auxPos2)) = true
      · exfalso; apply hu
        funext p
        by_cases hp : p ∈ I.1.activePos
        · rw [h2.2.2.1 p hp]
          dsimp only [u0]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hu0_eq p).mp hp) h)]
        · dsimp only [u0]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hu0_eq p).mpr h) hp)]
          by_cases hp1 : p = auxPos1
          · subst hp1
            have hzs1 := congrFun h1.1 (slotPos1 I.1.start)
            simp only [Function.update_self] at hzs1
            simp [w0, auxPos1_ne_auxPos2, hzs1]
          · by_cases hp2 : p = auxPos2
            · subst hp2
              have hzs2 := congrFun h1.1 (slotPos2 I.1.start)
              simp only [Function.update_of_ne (slotPos1_ne_slotPos2 _ _).symm,
                Function.update_of_ne (slotPos2_ne_auxPos1 _), Function.update_self] at hzs2
              simp [w0, hzs2]
            · simp [w0, hp1, hp2, h2.2.2.2.1 p hp hp1 hp2]
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Fill the active positions of `I` inside `x` with word `w : Fin I.len → Tag m₀`. -/
def wordToPos (I : StepInterval) (x : PosVec m₀) (w : Fin I.len → Tag m₀) : PosVec m₀ :=
  fun p ↦
    if h : 2 * I.start.val ≤ p.val ∧ p.val < 2 * (I.start.val + I.len) then
      let idx : Fin I.len := ⟨(p.val - 2 * I.start.val) / 2, by omega⟩
      if (p.val - 2 * I.start.val) % 2 = 0 then (w idx).1 else (w idx).2
    else x p

lemma wordToPos_apply_off (I : StepInterval) (x : PosVec m₀) (w : Fin I.len → Tag m₀)
    {p : Fin 26} (hp : p ∉ I.activePos) : wordToPos I x w p = x p := by
  simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp [wordToPos, hp]

lemma posToWord_wordToPos (I : StepInterval) (x : PosVec m₀) (w : Fin I.len → Tag m₀) :
    posToWord I (wordToPos I x w) = w := by
  funext j
  have h1 : 2 * I.start.val ≤ (slotPos1 ⟨I.start.val + j.val, by have := I.hbound; omega⟩).val ∧
      (slotPos1 ⟨I.start.val + j.val, by have := I.hbound; omega⟩).val < 2 * (I.start.val + I.len) := by
    simp [slotPos1]
  have h2 : 2 * I.start.val ≤ (slotPos2 ⟨I.start.val + j.val, by have := I.hbound; omega⟩).val ∧
      (slotPos2 ⟨I.start.val + j.val, by have := I.hbound; omega⟩).val < 2 * (I.start.val + I.len) := by
    simp [slotPos2]; omega
  have hpar1 : ((slotPos1 ⟨I.start.val + j.val, by have := I.hbound; omega⟩).val - 2 * I.start.val) % 2 = 0 := by
    simp [slotPos1]; omega
  have hpar2 : ¬ ((slotPos2 ⟨I.start.val + j.val, by have := I.hbound; omega⟩).val - 2 * I.start.val) % 2 = 0 := by
    simp [slotPos2]; omega
  apply Prod.ext
  · dsimp only [posToWord, wordToPos]
    simp only [h1, hpar1, ↓reduceIte]
    exact congrArg (fun idx : Fin I.len ↦ (w idx).1) (Fin.ext (by simp [slotPos1]; omega))
  · dsimp only [posToWord, wordToPos]
    simp only [h2, hpar2, ↓reduceIte]
    exact congrArg (fun idx : Fin I.len ↦ (w idx).2) (Fin.ext (by simp [slotPos2]; omega))

lemma wordToPos_posToWord (I : StepInterval) {x y : PosVec m₀}
    (hoff : ∀ p ∉ I.activePos, y p = x p) : wordToPos I x (posToWord I y) = y := by
  funext p
  by_cases hp : p ∈ I.activePos
  · have hrange : 2 * I.start.val ≤ p.val ∧ p.val < 2 * (I.start.val + I.len) := by
      simpa [StepInterval.activePos] using hp
    dsimp only [wordToPos, posToWord]
    simp only [hrange]
    by_cases hpar : (p.val - 2 * I.start.val) % 2 = 0
    · simp only [hpar, ↓reduceIte]
      exact congrArg y (Fin.ext (by simp only [slotPos1]; omega))
    · simp only [hpar, ↓reduceIte]
      exact congrArg y (Fin.ext (by simp only [slotPos2]; omega))
  · rw [wordToPos_apply_off I x _ hp, hoff p hp]

lemma blockQMat_mul_opStep_apply (I : LineInterval) (r : Fin b₀) (i j : Vertex) (x z : PosVec m₀) :
    (CommonOp.ofUniformPosMat (blockQMat k I r) * opStep k I.1) i j x z =
      if hi : i = I.1.src then
        if hj : j = I.1.tgt then
          if lineBlockCond I x z then
            hi.symm ▸ hj.symm ▸
              if h2 : I.1.len = 2 then
                match decodeShortRow r (rowTagOfPos I z) with
                | none => 0
                | some slot => structRelPoly k (.shortLine ⟨I.1, h2⟩ slot)
              else
                have h6 : I.1.len = 6 := I.2.resolve_left h2
                match decodeLongRow r (rowTagOfPos I z) with
                | none => 0
                | some (Sum.inl slot) => structRelPoly k (.longLineStruct ⟨I.1, h6⟩ slot)
                | some (Sum.inr slot) => testRelPoly k (.longLineTest ⟨I.1, h6⟩ slot)
          else 0
        else 0
      else 0 := by
  rw [CommonOp.ofUniformPosMat, CommonOp.ofPosMat_mul_left]
  by_cases hi : i = I.1.src
  · subst hi
    by_cases hj : j = I.1.tgt
    · subst hj
      simp only [↓reduceDIte]
      have ha1_out : auxPos1 ∉ I.1.activePos := by
        simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, auxPos1]
        have := I.1.hbound; omega
      have ha2_out : auxPos2 ∉ I.1.activePos := by
        simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, auxPos2]
        have := I.1.hbound; omega
      by_cases hcond : lineBlockCond I x z
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        rcases hcond with ⟨hx_in, hx1, hx2, hz1, hz2, hzx, hz_in⟩
        -- Only y agreeing with x off I.1.activePos contribute; reindex by w : Fin I.1.len → Tag m₀
        have hsum_eq :
            (∑ y : PosVec m₀, blockQMat k I r z y • opStep k I.1 I.1.src I.1.tgt x y) =
            ∑ w : Fin I.1.len → Tag m₀,
              ((if lineMask I r true (Function.update (Function.update (wordToPos I.1 x w)
                  auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))) = true
                then (1 : k) else 0) -
               (if lineMask I r false (Function.update (Function.update (wordToPos I.1 x w)
                  auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))) = true
                then (1 : k) else 0)) • PathPoly.ofPath (I.1.wordPath w) := by
          rw [← Finset.sum_filter_of_ne (p := fun y : PosVec m₀ ↦ ∀ p ∉ I.1.activePos, y p = x p)]
          · refine Finset.sum_bij (fun y _ ↦ posToWord I.1 y) ?_ ?_ ?_ ?_
            · intro y _; exact Finset.mem_univ _
            · intro y₁ hy₁ y₂ hy₂ hEq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
              rw [← wordToPos_posToWord I.1 hy₁, ← wordToPos_posToWord I.1 hy₂, hEq]
            · intro w _
              refine ⟨wordToPos I.1 x w, ?_, posToWord_wordToPos I.1 x w⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun p hp ↦ wordToPos_apply_off I.1 x w hp
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              have hy1 : y auxPos1 = ⟨0, m₀_pos⟩ := by rw [hy auxPos1 ha1_out, hx1]
              have hy2 : y auxPos2 = ⟨0, m₀_pos⟩ := by rw [hy auxPos2 ha2_out, hx2]
              have hzy : ∀ p ∉ I.1.activePos, z p = y p := fun p hp ↦ by rw [hzx p hp, hy p hp]
              have hop : opStep k I.1 I.1.src I.1.tgt x y = PathPoly.ofPath (I.1.wordPath (posToWord I.1 y)) := by
                unfold opStep; simp only [↓reduceDIte]
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx_in, hy⟩ h)]
              have hcond_eq : ∀ s : Bool,
                  (y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
                   z auxPos1 = ⟨0, m₀_pos⟩ ∧ z auxPos2 = ⟨0, m₀_pos⟩ ∧
                   (∀ p ∉ I.1.activePos, z p = y p) ∧
                   (∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start →
                     z p = ⟨0, m₀_pos⟩) ∧
                   lineMask I r s (Function.update (Function.update y auxPos1 (z (slotPos1 I.1.start)))
                     auxPos2 (z (slotPos2 I.1.start))) = true) ↔
                  lineMask I r s (Function.update (Function.update y auxPos1 (z (slotPos1 I.1.start)))
                    auxPos2 (z (slotPos2 I.1.start))) = true := fun s ↦ by
                exact ⟨fun h ↦ h.2.2.2.2.2.2, fun h ↦ ⟨hy1, hy2, hz1, hz2, hzy, hz_in, h⟩⟩
              rw [hop, blockQMat, Matrix.sub_apply, ulzrMat_apply, ulzrMat_apply]
              simp_rw [hcond_eq, wordToPos_posToWord I.1 hy]
          · intro y _ hne
            by_contra hnot
            apply hne
            have hop0 : opStep k I.1 I.1.src I.1.tgt x y = 0 := by
              unfold opStep; simp only [↓reduceDIte]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot)]
            rw [hop0, smul_zero]
        rw [hsum_eq]
        -- Helper: auxTag and posToWord of the updated vector!
        have haux : ∀ w : Fin I.1.len → Tag m₀,
            posToAuxTag (Function.update (Function.update (wordToPos I.1 x w)
              auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))) =
              rowTagOfPos I z := fun w ↦ by
          simp [posToAuxTag, rowTagOfPos, auxPos1_ne_auxPos2]
        have hword : ∀ w : Fin I.1.len → Tag m₀,
            posToWord I.1 (Function.update (Function.update (wordToPos I.1 x w)
              auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))) = w := fun w ↦ by
          have heq : posToWord I.1 (Function.update (Function.update (wordToPos I.1 x w)
              auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))) =
              posToWord I.1 (wordToPos I.1 x w) := by
            funext t
            have h1 : slotPos1 ⟨I.1.start.val + t.val, by have := I.1.hbound; omega⟩ ≠ auxPos1 :=
              slotPos1_ne_auxPos1 _
            have h2 : slotPos1 ⟨I.1.start.val + t.val, by have := I.1.hbound; omega⟩ ≠ auxPos2 :=
              slotPos1_ne_auxPos2 _
            have h3 : slotPos2 ⟨I.1.start.val + t.val, by have := I.1.hbound; omega⟩ ≠ auxPos1 :=
              slotPos2_ne_auxPos1 _
            have h4 : slotPos2 ⟨I.1.start.val + t.val, by have := I.1.hbound; omega⟩ ≠ auxPos2 :=
              slotPos2_ne_auxPos2 _
            simp [posToWord, h1, h2, h3, h4]
          rw [heq, posToWord_wordToPos]
        have hcoeff : ∀ (c : SignedCoeff) (v : PathPoly k m₀ I.1.src I.1.tgt),
            ((if c.isPos = true then (1 : k) else 0) - (if c.isNeg = true then (1 : k) else 0)) • v =
              c.act v := fun c v ↦ by
          cases c <;> simp [SignedCoeff.isPos, SignedCoeff.isNeg, SignedCoeff.act]
        split_ifs with h2
        · -- Short interval (len = 2)
          have hline : ∀ (s : Bool) (w : Fin I.1.len → Tag m₀),
              lineMask I r s (Function.update (Function.update (wordToPos I.1 x w)
                auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))) =
              match decodeShortRow r (rowTagOfPos I z) with
              | none => false
              | some slot =>
                  let c := shortLawWord slot (fun t ↦ w ⟨t.val, by rw [h2]; exact t.isLt⟩)
                  if s then c.isPos else c.isNeg := fun s w ↦ by
            unfold lineMask
            simp only [h2, ↓reduceDIte]
            unfold shortMask
            rw [haux w, hword w]
            cases decodeShortRow r (rowTagOfPos I z) <;> rfl
          simp_rw [hline]
          cases hd : decodeShortRow r (rowTagOfPos I z) with
          | none => simp
          | some slot =>
            dsimp only [structRelPoly, evalWordLawPoly, WordLaw.eval]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hcoeff]
            congr 1
            have hcast : ∀ {n : ℕ} (hn : n = 2) (L : WordLaw 2 m₀) (w' : Fin n → Tag m₀),
                (hn.symm ▸ L : WordLaw n m₀) w' = L (fun t ↦ w' ⟨t.val, by rw [hn]; exact t.isLt⟩) := by
              rintro _ rfl L w'; rfl
            exact (hcast h2 (shortLawWord slot) w).symm
        · -- Long interval (len = 6)
          have h6 : I.1.len = 6 := I.2.resolve_left h2
          have hline : ∀ (s : Bool) (w : Fin I.1.len → Tag m₀),
              lineMask I r s (Function.update (Function.update (wordToPos I.1 x w)
                auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))) =
              match decodeLongRow r (rowTagOfPos I z) with
              | none => false
              | some slot =>
                  let c := longLawWord slot (fun t ↦ w ⟨t.val, by rw [h6]; exact t.isLt⟩)
                  if s then c.isPos else c.isNeg := fun s w ↦ by
            unfold lineMask
            simp only [h2, ↓reduceDIte]
            unfold longMask
            rw [haux w, hword w]
            cases decodeLongRow r (rowTagOfPos I z) <;> rfl
          simp_rw [hline]
          cases hd : decodeLongRow r (rowTagOfPos I z) with
          | none => simp
          | some slot =>
            cases slot with
            | inl s =>
              dsimp only [structRelPoly, evalWordLawPoly, WordLaw.eval, longLawWord]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hcoeff]
              have hcast : ∀ {n : ℕ} (hn : n = 6) (L : WordLaw 6 m₀) (w' : Fin n → Tag m₀),
                  (hn.symm ▸ L : WordLaw n m₀) w' = L (fun t ↦ w' ⟨t.val, by rw [hn]; exact t.isLt⟩) := by
                rintro _ rfl L w'; rfl
              exact congrArg (fun c : SignedCoeff ↦ SignedCoeff.act c (PathPoly.ofPath (I.1.wordPath w)))
                (hcast h6 (longStructLawWord s) w).symm
            | inr s =>
              dsimp only [testRelPoly, evalWordLawPoly, WordLaw.eval, longLawWord]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hcoeff]
              have hcast : ∀ {n : ℕ} (hn : n = 6) (L : WordLaw 6 m₀) (w' : Fin n → Tag m₀),
                  (hn.symm ▸ L : WordLaw n m₀) w' = L (fun t ↦ w' ⟨t.val, by rw [hn]; exact t.isLt⟩) := by
                rintro _ rfl L w'; rfl
              exact congrArg (fun c : SignedCoeff ↦ SignedCoeff.act c (PathPoly.ofPath (I.1.wordPath w)))
                (hcast h6 (longTestLawWord s) w).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        apply Finset.sum_eq_zero; intro y _
        by_cases hop : (∀ p ∈ I.1.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ I.1.activePos, y p = x p)
        · have hb : blockQMat k I r z y = 0 := by
            rw [blockQMat, Matrix.sub_apply, ulzrMat_apply, ulzrMat_apply]
            have hnot : ¬ (y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
                z auxPos1 = ⟨0, m₀_pos⟩ ∧ z auxPos2 = ⟨0, m₀_pos⟩ ∧
                (∀ p ∉ I.1.activePos, z p = y p) ∧
                (∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start →
                  z p = ⟨0, m₀_pos⟩)) := by
              rintro ⟨hy1, hy2, hz1, hz2, hzy, hzin⟩
              apply hcond
              exact ⟨hop.1, by rw [← hop.2 auxPos1 ha1_out, hy1],
                by rw [← hop.2 auxPos2 ha2_out, hy2], hz1, hz2,
                fun p hp ↦ by rw [hzy p hp, hop.2 p hp], hzin⟩
            have h0 : ∀ s : Bool, (if y auxPos1 = ⟨0, m₀_pos⟩ ∧ y auxPos2 = ⟨0, m₀_pos⟩ ∧
                z auxPos1 = ⟨0, m₀_pos⟩ ∧ z auxPos2 = ⟨0, m₀_pos⟩ ∧
                (∀ p ∉ I.1.activePos, z p = y p) ∧
                (∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start →
                  z p = ⟨0, m₀_pos⟩) ∧
                lineMask I r s (Function.update (Function.update y auxPos1 (z (slotPos1 I.1.start)))
                  auxPos2 (z (slotPos2 I.1.start))) = true then (1 : k) else 0) = 0 := fun s ↦
              ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩ hnot
            rw [h0 true, h0 false, sub_self]
          rw [hb, zero_smul]
        · have hop0 : opStep k I.1 I.1.src I.1.tgt x y = 0 := by
            unfold opStep; simp only [↓reduceDIte]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hop)]
          rw [hop0, smul_zero]
    · simp only [hj, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro y _
      simp [opStep, hj]
  · simp only [hi, ↓reduceDIte]
    apply Finset.sum_eq_zero; intro y _
    simp [opStep, hi]

/-! #### Explicit relation-symbol operator `relCommonOpOfTest` and `substRel` -/

/-- Exact relation-symbol array in `RelCommonOp k` for every `LongTestSlot b₀ m₀`. -/
noncomputable def relCommonOpOfTest : LongTestSlot b₀ m₀ → RelCommonOp k
  | Sum.inl (a, base, κ) =>
      fun i j x y ↦
        if hκ : isConstTag κ = true then
          if hi : i = base.v.1 then
            if hj : j = .line a.succ then
              if y = posZero m₀_pos then
                hi.symm ▸ hj.symm ▸
                  RelPoly.single k (Sum.inl (.constActionEq a base ((hIdxEquivPos m₀).symm x) ⟨κ, hκ⟩))
              else 0
            else 0
          else 0
        else 0
  | Sum.inr (.testK t) => MatrixTest.assign k t
  | Sum.inr (.testStepExtraIn a v) =>
      fun i j x y ↦
        if hi : i = v.1 then
          if hj : j = .line a.succ then
            if (∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩) ∧
               (∀ p ∉ (StepInterval.singleton a).activePos, y p = x p) then
              hi.symm ▸ hj.symm ▸
                RelPoly.single k (Sum.inl (.stepExtraIn a v (y (slotPos1 a), y (slotPos2 a))))
            else 0
          else 0
        else 0
  | Sum.inr (.testStepExtraOut a w) =>
      fun i j x y ↦
        if hi : i = .line a.castSucc then
          if hj : j = w.1 then
            if (∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩) ∧
               (∀ p ∉ (StepInterval.singleton a).activePos, y p = x p) then
              hi.symm ▸ hj.symm ▸
                RelPoly.single k (Sum.inl (.stepExtraOut a w (y (slotPos1 a), y (slotPos2 a))))
            else 0
          else 0
        else 0
  | Sum.inr (.testLineBlock I r) =>
      fun i j x z ↦
        if hi : i = I.1.src then
          if hj : j = I.1.tgt then
            if lineBlockCond I x z then
              hi.symm ▸ hj.symm ▸
                if h2 : I.1.len = 2 then
                  match decodeShortRow r (rowTagOfPos I z) with
                  | none => 0
                  | some slot => RelPoly.single k (Sum.inl (.shortLine ⟨I.1, h2⟩ slot))
                else
                  have h6 : I.1.len = 6 := I.2.resolve_left h2
                  match decodeLongRow r (rowTagOfPos I z) with
                  | none => 0
                  | some (Sum.inl slot) => RelPoly.single k (Sum.inl (.longLineStruct ⟨I.1, h6⟩ slot))
                  | some (Sum.inr slot) => RelPoly.single k (Sum.inr (.longLineTest ⟨I.1, h6⟩ slot))
            else 0
          else 0
        else 0

/-- Relation substitution: `0` on structural relations `StructRel`, and the explicit array of
old relation symbols on test relations `TestRel`. -/
noncomputable def substRel : (r : ARel) → RelMat k r.src r.tgt
  | Sum.inl _ => fun _ _ _ _ ↦ 0
  | Sum.inr (.longLineTest I s) =>
      embedRelLineOp k I.1.start.castSucc ⟨I.1.start.val + I.1.len, by have := I.1.hbound; omega⟩
        (relCommonOpOfTest k s)

/-! #### Compatibility of `substRel` with the differential `relDiff` -/

lemma relDiff_relCommonOpOfTest (s : LongTestSlot b₀ m₀) (i j : Vertex) (x y : PosVec m₀) :
    relDiff k (relCommonOpOfTest k s i j x y) =
      (longTestLawWord s).eval (evalWordMonoid (substTagOp k)) i j x y := by
  have h1 : ∀ (a : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a]) = substTagOp k a := fun a ↦ by
    rw [evalWordMonoid_substTagOp_word6 k [a] (by simp)]; simp
  have h2 : ∀ (a b : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b]) =
      substTagOp k a * substTagOp k b := fun a b ↦ by
    rw [evalWordMonoid_substTagOp_word6 k [a, b] (by simp)]; simp
  have h4 : ∀ (a b c d : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b, c, d]) =
      substTagOp k a * substTagOp k b * substTagOp k c * substTagOp k d := fun a b c d ↦ by
    rw [evalWordMonoid_substTagOp_word6 k [a, b, c, d] (by simp)]; simp [mul_assoc]
  have hne_head : ∀ {a b : Tag m₀} {l₁ l₂ : List (Tag m₀)}, a ≠ b → word6 (a :: l₁) ≠ word6 (b :: l₂) := by
    intro a b l₁ l₂ hab heq
    have h := congrFun heq ⟨5, by decide⟩
    simp only [word6, padRightWord, List.getD] at h
    exact hab h
  cases s with
  | inl p =>
    rcases p with ⟨a, base, κ⟩
    dsimp only [relCommonOpOfTest, longTestLawWord]
    by_cases hκ : isConstTag κ = true
    · simp only [hκ, ↓reduceDIte, ↓reduceIte]
      -- Compute the LHS product: f_{slot1, κ.1} * f_{slot2, κ.2} * G_a * B_{base, a.castSucc}
      have hLHS : (evalWordMonoid (substTagOp k)
            (word6 [tagF (slotPos1 a) κ.1, tagF (slotPos2 a) κ.2,
              tagStep (.singleton a), tagRow ⟨base, a.castSucc⟩])) i j x y =
          if hi : i = base.v.1 then
            if hj : j = .line a.succ then
              if y = posZero m₀_pos then
                hi.symm ▸ hj.symm ▸
                  PathPoly.comp (PathPoly.ofArrow (CArrow.step a κ rfl rfl))
                    (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.castSucc)
                      (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ ((hIdxEquivPos m₀).symm x))))
              else 0
            else 0
          else 0 := by
        rw [h4, substTagOp_tagF, substTagOp_tagF, substTagOp_tagStep, substTagOp_tagRow]
        exact step_row_entry k a base κ i j x y
      -- Now match on decodeTag κ and compare with structRelPoly (.constActionEq ...)
      have hLHS_cast :
          relDiff k (RelPoly.single k (Sum.inl (.constActionEq a base ((hIdxEquivPos m₀).symm x) ⟨κ, hκ⟩))) =
          PathPoly.comp (PathPoly.ofArrow (CArrow.step a κ rfl rfl))
            (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.castSucc)
              (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ ((hIdxEquivPos m₀).symm x)))) -
           ∑ h' : HIdx m₀, constAction k base.label κ h' ((hIdxEquivPos m₀).symm x) •
            PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.succ)
              (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h')) := by
        rw [relDiff_single]; rfl
      have hsub_uniform : ∀ (t : NamedTag b₀ m₀), decodeTag κ = some t →
          (∀ w : Vertex, t ≠ Sum.inl (.labelProj w)) →
          substTagOp k κ = CommonOp.ofUniformPosMat (constPosMat k base.label κ) := by
        intro t hdec hneLbl
        have hmat : ∀ v : Vertex, constPosMat k v κ = constPosMat k base.label κ := by
          intro v
          unfold constPosMat
          rw [hdec]
          cases t with
          | inl c =>
            cases c with
            | labelProj w => exact absurd rfl (hneLbl w)
            | _ => rfl
          | inr t' => rcases t' with ⟨p, u⟩ | ⟨r, bk | mk⟩ <;> rfl
        rw [substTagOp_of_isConst k hκ, CommonOp.ofUniformPosMat]
        exact congrArg CommonOp.ofPosMat (funext hmat)
      have hUniformBranch : ∀ (t : NamedTag b₀ m₀), decodeTag κ = some t →
          (∀ w : Vertex, t ≠ Sum.inl (.labelProj w)) →
          relDiff k (if hi : i = base.v.1 then if hj : j = .line a.succ then if y = posZero m₀_pos then
              hi.symm ▸ hj.symm ▸ RelPoly.single k (Sum.inl (.constActionEq a base ((hIdxEquivPos m₀).symm x) ⟨κ, hκ⟩))
            else 0 else 0 else 0) =
          (WordLaw.sub (word6 [tagF (slotPos1 a) κ.1, tagF (slotPos2 a) κ.2,
              tagStep (.singleton a), tagRow ⟨base, a.castSucc⟩])
            (word6 [tagRow ⟨base, a.succ⟩, κ])).eval (evalWordMonoid (substTagOp k)) i j x y := by
        intro t hdec hneLbl
        have hne : tagF (slotPos1 a) κ.1 ≠ tagRow ⟨base, a.succ⟩ := by
          intro h; rw [tagF, tagRow] at h
          split_ifs at h <;> exact absurd (namedTagEmb.injective h) (by simp)
        rw [WordLaw.eval_sub (hne_head hne)]
        change _ = (evalWordMonoid (substTagOp k) _ i j x y) - (evalWordMonoid (substTagOp k) _ i j x y)
        rw [hLHS, h2, substTagOp_tagRow, hsub_uniform t hdec hneLbl,
          CommonOp.ofUniformPosMat, CommonOp.mul_ofPosMat_right]
        by_cases hi : i = base.v.1
        · subst hi; by_cases hj : j = .line a.succ
          · subst hj; by_cases hy : y = posZero m₀_pos
            · subst hy; simp only [↓reduceDIte, ↓reduceIte, opRow]
              rw [hLHS_cast]
              refine congrArg (PathPoly.comp _ _ - ·) ?_
              refine Fintype.sum_equiv (hIdxEquivPos m₀) _ _ fun h' ↦ ?_
              rw [constAction_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            · simp [hy, opRow]
          · simp [hj, opRow]
        · simp [hi, opRow]
      cases hdec : decodeTag κ with
      | none =>
        rw [WordLaw.eval_singlePos, hLHS]
        have hact0 : ∀ h', constAction k base.label κ h' ((hIdxEquivPos m₀).symm x) = 0 := fun h' ↦ by
          rw [constAction_apply]; unfold constPosMat; rw [hdec]; rfl
        by_cases hi : i = base.v.1
        · subst hi; by_cases hj : j = .line a.succ
          · subst hj; by_cases hy : y = posZero m₀_pos
            · subst hy; simp only [↓reduceDIte, ↓reduceIte]
              rw [hLHS_cast]
              simp [hact0]
            · simp [hy]
          · simp [hj]
        · simp [hi]
      | some t =>
        cases t with
        | inl c =>
          cases c with
          | labelProj w =>
            by_cases hwb : w = base.label
            · subst hwb
              simp only [↓reduceIte]
              have hne : tagF (slotPos1 a) κ.1 ≠ tagRow ⟨base, a.succ⟩ := by
                intro h; rw [tagF, tagRow] at h
                split_ifs at h <;> exact absurd (namedTagEmb.injective h) (by simp)
              rw [WordLaw.eval_sub (hne_head hne)]
              change _ = (evalWordMonoid (substTagOp k) _ i j x y) - (evalWordMonoid (substTagOp k) _ i j x y)
              rw [hLHS, h1, substTagOp_tagRow]
              have hact1 : ∀ h', constAction k base.label κ h' ((hIdxEquivPos m₀).symm x) =
                  if h' = (hIdxEquivPos m₀).symm x then 1 else 0 := fun h' ↦ by
                rw [constAction_apply]; unfold constPosMat; rw [hdec]
                simp only [constNamedMat, const0Mat, ↓reduceIte, Matrix.one_apply]
                exact if_congr (hIdxEquivPos m₀).injective.eq_iff rfl rfl
              by_cases hi : i = base.v.1
              · subst hi; by_cases hj : j = .line a.succ
                · subst hj; by_cases hy : y = posZero m₀_pos
                  · subst hy; simp only [↓reduceDIte, ↓reduceIte, opRow]
                    rw [hLHS_cast]
                    simp [hact1]
                  · simp [hy, opRow]
                · simp [hj, opRow]
              · simp [hi, opRow]
            · simp only [hwb, ↓reduceIte]
              rw [WordLaw.eval_singlePos, hLHS]
              have hact0 : ∀ h', constAction k base.label κ h' ((hIdxEquivPos m₀).symm x) = 0 := fun h' ↦ by
                rw [constAction_apply]; unfold constPosMat; rw [hdec]
                simp [constNamedMat, const0Mat, hwb]
              by_cases hi : i = base.v.1
              · subst hi; by_cases hj : j = .line a.succ
                · subst hj; by_cases hy : y = posZero m₀_pos
                  · subst hy; simp only [↓reduceDIte, ↓reduceIte]
                    rw [hLHS_cast]; simp [hact0]
                  · simp [hy]
                · simp [hj]
              · simp [hi]
          | _ => exact hUniformBranch _ hdec (fun _ h ↦ by cases h)
        | inr t' => exact hUniformBranch _ hdec (fun _ h ↦ by cases h)
    · simp only [hκ]
      simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | inr s' =>
    cases s' with
    | testK t => exact MatrixTest.relDiff_assign k i j x y t
    | testStepExtraIn a v =>
      dsimp only [relCommonOpOfTest, longTestLawWord]
      rw [WordLaw.eval_singlePos, h2, substTagOp_tagStep, substTagOp_tagScalar]
      rw [CommonOp.mul_apply, Finset.sum_eq_single (.line a.castSucc)]
      · rw [Finset.sum_eq_single x]
        · by_cases hi : i = v.1
          · subst hi; by_cases hj : j = .line a.succ
            · subst hj
              by_cases hcond : (∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩) ∧
                  (∀ p ∉ (StepInterval.singleton a).activePos, y p = x p)
              · simp only [↓reduceDIte]
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
                refine (relDiff_single k _).trans ?_
                rw [opStep_singleton_apply k a x y hcond.1 hcond.2]
                simp [aRelPoly, structRelPoly, opScalar]
              · simp only [↓reduceDIte, hcond, ↓reduceIte, map_zero]
                rw [opStep_singleton_eq_zero_of_not_cond k a x y hcond, PathPoly.zero_comp]
            · simp only [↓reduceDIte, hj, map_zero]
              have hop0 : opStep k (.singleton a) (.line a.castSucc) j x y = 0 := by
                have htgt : (StepInterval.singleton a).tgt = .line a.succ := by
                  simp [StepInterval.singleton, StepInterval.tgt]; exact Fin.ext (by simp)
                unfold opStep; simp [htgt, hj]
              rw [hop0, PathPoly.zero_comp]
          · simp [hi, opScalar, ScalarArrowIdx.src]
        · intro z _ hzx; simp [opScalar, hzx.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro u _ hu; apply Finset.sum_eq_zero; intro z _; simp [opScalar, ScalarArrowIdx.tgt, hu]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    | testStepExtraOut a w =>
      dsimp only [relCommonOpOfTest, longTestLawWord]
      rw [WordLaw.eval_singlePos, h2, substTagOp_tagScalar, substTagOp_tagStep]
      rw [CommonOp.mul_apply, Finset.sum_eq_single (.line a.succ)]
      · rw [Finset.sum_eq_single y]
        · by_cases hi : i = .line a.castSucc
          · subst hi; by_cases hj : j = w.1
            · subst hj
              by_cases hcond : (∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩) ∧
                  (∀ p ∉ (StepInterval.singleton a).activePos, y p = x p)
              · simp only [↓reduceDIte]
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
                refine (relDiff_single k _).trans ?_
                rw [opStep_singleton_apply k a x y hcond.1 hcond.2]
                simp [aRelPoly, structRelPoly, opScalar, ScalarArrowIdx.src, ScalarArrowIdx.tgt]
              · simp only [↓reduceDIte, hcond, ↓reduceIte, map_zero]
                rw [opStep_singleton_eq_zero_of_not_cond k a x y hcond, PathPoly.comp_zero]
            · simp [hj, opScalar, ScalarArrowIdx.tgt]
          · simp only [hi, ↓reduceDIte, map_zero]
            have hop0 : opStep k (.singleton a) i (.line a.succ) x y = 0 := by
              have hne : i ≠ (StepInterval.singleton a).src := hi
              unfold opStep; simp [hne]
            rw [hop0, PathPoly.comp_zero]
        · intro z _ hzy; simp [opScalar, hzy]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro u _ hu; apply Finset.sum_eq_zero; intro z _; simp [opScalar, ScalarArrowIdx.src, hu]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    | testLineBlock I r =>
      dsimp only [relCommonOpOfTest, longTestLawWord]
      rw [WordLaw.eval_singlePos, h2, substTagOp_tagStep]
      have hQ : substTagOp k (tagBlockQ I r) = CommonOp.ofUniformPosMat (blockQMat k I r) := by
        rw [tagBlockQ, tagBlock, substTagOp_namedTagEmb]; rfl
      rw [hQ, blockQMat_mul_opStep_apply]
      by_cases hi : i = I.1.src
      · subst hi; by_cases hj : j = I.1.tgt
        · subst hj; by_cases hcond : lineBlockCond I x y
          · simp only [↓reduceDIte, hcond, ↓reduceIte]
            split_ifs with h2'
            · cases decodeShortRow r (rowTagOfPos I y) with
              | none => simp
              | some slot => exact relDiff_single_eq k (Sum.inl (.shortLine ⟨I.1, h2'⟩ slot)) rfl rfl
            · cases decodeLongRow r (rowTagOfPos I y) with
              | none => simp
              | some slot =>
                cases slot with
                | inl s => exact relDiff_single_eq k (Sum.inl (.longLineStruct ⟨I.1, Or.resolve_left I.2 h2'⟩ s)) rfl rfl
                | inr s => exact relDiff_single_eq k (Sum.inr (.longLineTest ⟨I.1, Or.resolve_left I.2 h2'⟩ s)) rfl rfl
          · simp [hcond]
        · simp [hj]
      · simp [hi]

/-- **Differential compatibility of relation substitution:** for every relation `r : ARel`
(structural or test), applying `relDiff` entrywise to `substRel k r` gives the exact matrix
substitution `substPoly k (aRelPoly k r)`. -/
theorem substRel_compat_diff (r : ARel) (i j : Vertex)
    (α : CoordIdx m₀ r.src i) (β : CoordIdx m₀ r.tgt j) :
    relDiff k (substRel k r i j α β) = substPoly k (aRelPoly k r) i j α β := by
  cases r with
  | inl sr =>
    simp only [substRel, map_zero, aRelPoly]
    rw [substPoly_structRel_eq_zero]
    rfl
  | inr tr =>
    cases tr with
    | longLineTest I s =>
      dsimp only [ARel.src, ARel.tgt, TestRel.src, TestRel.tgt] at α β ⊢
      dsimp only [substRel, aRelPoly, testRelPoly]
      have hL : relDiff k (embedRelLineOp k I.1.start.castSucc
          ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
          (relCommonOpOfTest k s) i j α β) =
        embedLineOp k I.1.start.castSucc ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
          (fun u w x y ↦ relDiff k (relCommonOpOfTest k s u w x y)) i j α β :=
        relDiff_embedRelLineOp k I.1.start.castSucc ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
          (relCommonOpOfTest k s) i j α β
      have hR : substPoly k (evalWordLawPoly k I.1 (I.2.symm ▸ longTestLawWord s)) i j α β =
        embedLineOp k I.1.start.castSucc ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
          ((I.2.symm ▸ longTestLawWord s : WordLaw I.1.len m₀).eval (evalWordMonoid (substTagOp k))) i j α β :=
        congrFun (congrFun (congrFun (congrFun
          (substPoly_evalWordLawPoly k I.1 (I.2.symm ▸ longTestLawWord s)) i) j) α) β
      rw [hL, hR]
      have hcast : ∀ {n : ℕ} (hn : n = 6) (L : WordLaw 6 m₀),
          (hn.symm ▸ L : WordLaw n m₀).eval (evalWordMonoid (substTagOp k)) =
            L.eval (evalWordMonoid (substTagOp k)) := by
        rintro _ rfl L; rfl
      rw [hcast I.2 (longTestLawWord s)]
      cases α <;> cases β <;> simp only [embedLineOp]
      exact relDiff_relCommonOpOfTest k s i j _ _

/-! #### Unique witness for every relation symbol & injectivity of relation pullback -/

/-- Default long interval `0..6` used to read back any relation symbol from a test relation. -/
def defaultLongInterval : LongInterval :=
  ⟨⟨⟨0, by decide⟩, 6, by decide, by decide⟩, rfl⟩

private lemma kComp_single_eq {u v₁ v₂ w : Vertex} (hv : v₂ = v₁)
    (huv₁ : u.level < v₁.level) (hvw₁ : v₁.level < w.level)
    (huv₂ : u.level < v₂.level) (hvw₂ : v₂.level < w.level)
    (e₂ : KUnit m₀ v₂ w) (e₁ : KUnit m₀ u v₁) :
    RelPoly.single k (Sum.inl (StructRel.kComp u v₂ w huv₂ hvw₂ e₂ (hv.symm ▸ e₁))) =
      RelPoly.single k (Sum.inl (StructRel.kComp u v₁ w huv₁ hvw₁ (hv ▸ e₂) e₁)) := by
  subst hv; rfl

/-- **Unique witness theorem:** every relation `r : ARel` (both structural and test) appears as
the sole relation symbol with coefficient `1` at a specific matrix coordinate `(α, β)` of some
test relation `t : TestRel`. -/
theorem exists_unique_witness_in_substRel (r : ARel) :
    ∃ (t : TestRel) (α : CoordIdx m₀ t.src r.src) (β : CoordIdx m₀ t.tgt r.tgt),
      substRel k (Sum.inr t) r.src r.tgt α β = RelPoly.single k r := by
  have hz : hIdxEquivPos m₀ (hZero m₀_pos) = posZero m₀_pos := by
    funext p; simp [hIdxEquivPos, hZero, posZero]; split_ifs <;> rfl
  let I0 : LongInterval := defaultLongInterval
  cases r with
  | inl sr =>
    cases sr with
    | kComp u v w huv hvw e₂ e₁ =>
      have h1eq := KUnitClass.ofKUnit_toKUnit huv e₁
      generalize hc1 : KUnitClass.ofKUnit huv e₁ = c₁
      rw [hc1] at h1eq
      have hu1 : c₁.src = u := hc1 ▸ KUnitClass.ofKUnit_src huv e₁
      have hv1 : c₁.tgt = v := hc1 ▸ KUnitClass.ofKUnit_tgt huv e₁
      have h2eq := KUnitClass.ofKUnit_toKUnit hvw e₂
      generalize hc2 : KUnitClass.ofKUnit hvw e₂ = c₂
      rw [hc2] at h2eq
      have hv2 : c₂.src = v := hc2 ▸ KUnitClass.ofKUnit_src hvw e₂
      have hw2 : c₂.tgt = w := hc2 ▸ KUnitClass.ofKUnit_tgt hvw e₂
      subst hu1; subst hv1; subst hw2
      have he1 : c₁.toKUnit = e₁ := eq_of_heq h1eq
      subst he1
      have h2eq' : (hv2 ▸ c₂.toKUnit) = e₂ := by
        have haux : ∀ {v₁ v₂ : Vertex} (h : v₂ = v₁) (x : KUnit m₀ v₂ c₂.tgt) (y : KUnit m₀ v₁ c₂.tgt),
            x ≍ y → (h ▸ x) = y := by
          rintro _ _ rfl _ _ hx; exact eq_of_heq hx
        exact haux hv2 c₂.toKUnit e₂ h2eq
      subst h2eq'
      cases c₁ with
      | scalar s₁ =>
        cases c₂ with
        | scalar s₂ =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at huv hvw hv2 ⊢
          refine ⟨.longLineTest I0 (Sum.inr (.testK (.dd s₂ s₁ hv2.symm))),
            .common (hZero m₀_pos), .common (hZero m₀_pos), ?_⟩
          dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, MatrixTest.assign, MatrixTest.relation,
            ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
          simp only [↓reduceDIte, ↓reduceIte]
          exact kComp_single_eq k hv2 huv hvw _ _ (s₂.toKUnit m₀) (s₁.toKUnit m₀)
        | inFam f h =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at huv hvw hv2 ⊢
          refine ⟨.longLineTest I0 (Sum.inr (.testK (.b_d f s₁ hv2.symm))),
            .common h, .common (hZero m₀_pos), ?_⟩
          dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, MatrixTest.assign, MatrixTest.relation,
            ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
          simp only [hz, ↓reduceDIte, ↓reduceIte]
          rw [Equiv.symm_apply_apply]
          exact kComp_single_eq k hv2 huv hvw _ _ (f.toKUnit m₀ h) (s₁.toKUnit m₀)
        | outFam c h =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at huv hvw hv2 ⊢
          cases s₁ with
          | outside _ w₁ _ _ _ _ =>
            dsimp only [ScalarArrowIdx.tgt] at hv2
            have := w₁.2; rw [← hv2] at this; simp [Vertex.isOutside, Vertex.isLine] at this
          | extraIn v₁ a₁ =>
            dsimp only [ScalarArrowIdx.src, ScalarArrowIdx.tgt] at huv hvw hv2 ⊢
            have ha : a₁ = c.a := by cases hv2; rfl
            refine ⟨.longLineTest I0 (Sum.inr (.testK (.c_exIn c v₁ a₁ ha))),
              .common (hZero m₀_pos), .common h, ?_⟩
            subst ha
            dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, MatrixTest.assign, MatrixTest.relation,
            ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
            simp only [hz, ↓reduceDIte, ↓reduceIte]
            rw [Equiv.symm_apply_apply]
          | extraOut _ w₁ =>
            dsimp only [ScalarArrowIdx.tgt] at hv2
            rcases w₁.2 with h1 | h1 <;> rw [h1] at hv2 <;> cases hv2
      | inFam b h₁ =>
        cases c₂ with
        | scalar s₂ =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at huv hvw hv2 ⊢
          cases s₂ with
          | outside v₂ _ _ _ _ _ =>
            dsimp only [ScalarArrowIdx.src] at hv2
            have := v₂.2; rw [hv2] at this; simp [Vertex.isOutside, Vertex.isLine] at this
          | extraIn v₂ _ =>
            dsimp only [ScalarArrowIdx.src] at hv2
            rcases v₂.2 with h1 | h1 <;> rw [h1] at hv2 <;> cases hv2
          | extraOut a₂ w₂ =>
            dsimp only [ScalarArrowIdx.src, ScalarArrowIdx.tgt] at huv hvw hv2 ⊢
            have ha : b.a = a₂ := by cases hv2; rfl
            refine ⟨.longLineTest I0 (Sum.inr (.testK (.exOut_b a₂ w₂ b ha))),
              .common h₁, .common (hZero m₀_pos), ?_⟩
            subst ha
            dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, MatrixTest.assign, MatrixTest.relation,
            ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
            simp only [hz, ↓reduceDIte, ↓reduceIte]
            rw [Equiv.symm_apply_apply]
        | inFam f _ =>
          dsimp only [KUnitClass.src, KUnitClass.tgt] at hv2
          rcases f.base.v.2 with h1 | h1 <;> rw [h1] at hv2 <;> cases hv2
        | outFam c h₂ =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at huv hvw hv2 ⊢
          have ha : b.a = c.a := Vertex.line.inj hv2.symm
          refine ⟨.longLineTest I0 (Sum.inr (.testK (.c_b c b ha))), .common h₁, .common h₂, ?_⟩
          rcases b with ⟨bb, ba⟩; rcases c with ⟨ca, cb⟩
          dsimp only at ha huv hvw hv2 ⊢; subst ha
          dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, MatrixTest.assign, MatrixTest.relation,
            ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
          simp only [↓reduceDIte, ↓reduceIte]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      | outFam f h =>
        cases c₂ with
        | scalar s₂ =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at huv hvw hv2 ⊢
          refine ⟨.longLineTest I0 (Sum.inr (.testK (.d_c s₂ f hv2.symm))),
            .common (hZero m₀_pos), .common h, ?_⟩
          dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, MatrixTest.assign, MatrixTest.relation,
            ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
          simp only [hz, ↓reduceDIte, ↓reduceIte]
          rw [Equiv.symm_apply_apply]
          exact kComp_single_eq k hv2 huv hvw _ _ (s₂.toKUnit m₀) (f.toKUnit m₀ h)
        | inFam g _ =>
          dsimp only [KUnitClass.src, KUnitClass.tgt] at hv2
          rcases f.base.w.2 with h1 | h1 <;> rcases g.base.v.2 with h2 | h2 <;> rw [h1, h2] at hv2 <;> cases hv2
        | outFam g _ =>
          dsimp only [KUnitClass.src, KUnitClass.tgt] at hv2
          rcases f.base.w.2 with h1 | h1 <;> rw [h1] at hv2 <;> cases hv2
    | stepExtraIn a v y =>
      refine ⟨.longLineTest I0 (Sum.inr (.testStepExtraIn a v)),
        .common (hZero m₀_pos), .common ((hIdxEquivPos m₀).symm (slotOnlyPosVec a y)), ?_⟩
      have hne : slotPos1 a ≠ slotPos2 a := slotPos1_ne_slotPos2 a a
      have hcond : (∀ p ∈ (StepInterval.singleton a).activePos, posZero m₀_pos p = ⟨0, m₀_pos⟩) ∧
          (∀ p ∉ (StepInterval.singleton a).activePos, slotOnlyPosVec a y p = posZero m₀_pos p) :=
        ⟨fun _ _ ↦ rfl, fun p hp ↦ slotOnlyPosVec_apply_off a y hp⟩
      have htag : (slotOnlyPosVec a y (slotPos1 a), slotOnlyPosVec a y (slotPos2 a)) = y := by
        apply Prod.ext <;> simp [slotOnlyPosVec, hne]
      dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
      simp only [hz, ↓reduceDIte]
      rw [Equiv.apply_symm_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), htag]
    | stepExtraOut a w y =>
      refine ⟨.longLineTest I0 (Sum.inr (.testStepExtraOut a w)),
        .common (hZero m₀_pos), .common ((hIdxEquivPos m₀).symm (slotOnlyPosVec a y)), ?_⟩
      have hne : slotPos1 a ≠ slotPos2 a := slotPos1_ne_slotPos2 a a
      have hcond : (∀ p ∈ (StepInterval.singleton a).activePos, posZero m₀_pos p = ⟨0, m₀_pos⟩) ∧
          (∀ p ∉ (StepInterval.singleton a).activePos, slotOnlyPosVec a y p = posZero m₀_pos p) :=
        ⟨fun _ _ ↦ rfl, fun p hp ↦ slotOnlyPosVec_apply_off a y hp⟩
      have htag : (slotOnlyPosVec a y (slotPos1 a), slotOnlyPosVec a y (slotPos2 a)) = y := by
        apply Prod.ext <;> simp [slotOnlyPosVec, hne]
      dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
      simp only [hz, ↓reduceDIte]
      rw [Equiv.apply_symm_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), htag]
    | constActionEq a base h κ =>
      refine ⟨.longLineTest I0 (Sum.inl (a, base, κ.1)), .common h, .common (hZero m₀_pos), ?_⟩
      dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
      simp only [κ.2, hz, ↓reduceDIte, ↓reduceIte]
      rw [Equiv.symm_apply_apply]
    | shortLine I slot =>
      let row := shortLawEmb slot
      refine ⟨.longLineTest I0 (Sum.inr (.testLineBlock ⟨I.1, Or.inl I.2⟩ row.1)),
        .common (hZero m₀_pos), .common ((hIdxEquivPos m₀).symm (slotOnlyPosVec I.1.start row.2)), ?_⟩
      have hcond : lineBlockCond ⟨I.1, Or.inl I.2⟩ (posZero m₀_pos) (slotOnlyPosVec I.1.start row.2) := by
        refine ⟨fun _ _ ↦ rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · simp [slotOnlyPosVec, (slotPos1_ne_auxPos1 _).symm, (slotPos2_ne_auxPos1 _).symm, posZero]
        · simp [slotOnlyPosVec, (slotPos1_ne_auxPos2 _).symm, (slotPos2_ne_auxPos2 _).symm, posZero]
        · intro p hp
          have h1 : p ≠ slotPos1 I.1.start := fun h ↦ hp (by
            rw [h]; simp [StepInterval.activePos, slotPos1]; omega)
          have h2 : p ≠ slotPos2 I.1.start := fun h ↦ hp (by
            rw [h]; simp [StepInterval.activePos, slotPos2]; omega)
          simp [slotOnlyPosVec, h1, h2]
        · intro p _ h1 h2; simp [slotOnlyPosVec, h1, h2, posZero]
      have htag : rowTagOfPos ⟨I.1, Or.inl I.2⟩ (slotOnlyPosVec I.1.start row.2) = row.2 := by
        apply Prod.ext <;> simp [rowTagOfPos, slotOnlyPosVec, slotPos1_ne_slotPos2]
      dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
      simp only [hz, Equiv.apply_symm_apply, ↓reduceDIte, hcond, ↓reduceIte, I.2, htag]
      dsimp only [row]
      rw [decodeShortRow_shortLawEmb]
    | longLineStruct I slot =>
      let row := longLawEmb (Sum.inl slot)
      refine ⟨.longLineTest I0 (Sum.inr (.testLineBlock ⟨I.1, Or.inr I.2⟩ row.1)),
        .common (hZero m₀_pos), .common ((hIdxEquivPos m₀).symm (slotOnlyPosVec I.1.start row.2)), ?_⟩
      have hcond : lineBlockCond ⟨I.1, Or.inr I.2⟩ (posZero m₀_pos) (slotOnlyPosVec I.1.start row.2) := by
        refine ⟨fun _ _ ↦ rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · simp [slotOnlyPosVec, (slotPos1_ne_auxPos1 _).symm, (slotPos2_ne_auxPos1 _).symm, posZero]
        · simp [slotOnlyPosVec, (slotPos1_ne_auxPos2 _).symm, (slotPos2_ne_auxPos2 _).symm, posZero]
        · intro p hp
          have h1 : p ≠ slotPos1 I.1.start := fun h ↦ hp (by
            rw [h]; simp [StepInterval.activePos, slotPos1]; omega)
          have h2 : p ≠ slotPos2 I.1.start := fun h ↦ hp (by
            rw [h]; simp [StepInterval.activePos, slotPos2]; omega)
          simp [slotOnlyPosVec, h1, h2]
        · intro p _ h1 h2; simp [slotOnlyPosVec, h1, h2, posZero]
      have htag : rowTagOfPos ⟨I.1, Or.inr I.2⟩ (slotOnlyPosVec I.1.start row.2) = row.2 := by
        apply Prod.ext <;> simp [rowTagOfPos, slotOnlyPosVec, slotPos1_ne_slotPos2]
      have hne2 : I.1.len ≠ 2 := by rw [I.2]; decide
      dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, ARel.src, ARel.tgt, StructRel.src, StructRel.tgt]
      simp only [hz, Equiv.apply_symm_apply, ↓reduceDIte, hcond, ↓reduceIte, hne2, htag]
      dsimp only [row]
      rw [decodeLongRow_longLawEmb]
  | inr tr =>
    cases tr with
    | longLineTest I slot =>
      let row := longLawEmb (Sum.inr slot)
      refine ⟨.longLineTest I0 (Sum.inr (.testLineBlock ⟨I.1, Or.inr I.2⟩ row.1)),
        .common (hZero m₀_pos), .common ((hIdxEquivPos m₀).symm (slotOnlyPosVec I.1.start row.2)), ?_⟩
      have hcond : lineBlockCond ⟨I.1, Or.inr I.2⟩ (posZero m₀_pos) (slotOnlyPosVec I.1.start row.2) := by
        refine ⟨fun _ _ ↦ rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · simp [slotOnlyPosVec, (slotPos1_ne_auxPos1 _).symm, (slotPos2_ne_auxPos1 _).symm, posZero]
        · simp [slotOnlyPosVec, (slotPos1_ne_auxPos2 _).symm, (slotPos2_ne_auxPos2 _).symm, posZero]
        · intro p hp
          have h1 : p ≠ slotPos1 I.1.start := fun h ↦ hp (by
            rw [h]; simp [StepInterval.activePos, slotPos1]; omega)
          have h2 : p ≠ slotPos2 I.1.start := fun h ↦ hp (by
            rw [h]; simp [StepInterval.activePos, slotPos2]; omega)
          simp [slotOnlyPosVec, h1, h2]
        · intro p _ h1 h2; simp [slotOnlyPosVec, h1, h2, posZero]
      have htag : rowTagOfPos ⟨I.1, Or.inr I.2⟩ (slotOnlyPosVec I.1.start row.2) = row.2 := by
        apply Prod.ext <;> simp [rowTagOfPos, slotOnlyPosVec, slotPos1_ne_slotPos2]
      have hne2 : I.1.len ≠ 2 := by rw [I.2]; decide
      dsimp only [substRel, embedRelLineOp, relCommonOpOfTest, ARel.src, ARel.tgt, TestRel.src, TestRel.tgt]
      simp only [hz, Equiv.apply_symm_apply, ↓reduceDIte, hcond, ↓reduceIte, hne2, htag]
      dsimp only [row]
      rw [decodeLongRow_longLawEmb]

/-- Raw relation assignments `ARelAssign k X Y` (elements of `Q₂` in Part 2):
for each relation `r : ARel`, a linear map `X.X r.src →ₗ[k] Y.X r.tgt`. -/
abbrev ARelAssign (X Y : CRep k m₀) : Type u :=
  ∀ r : ARel, X.X r.src →ₗ[k] Y.X r.tgt

/-- Evaluate a `RelPoly k u w` along a raw assignment `Φ : ARelAssign k X Y`. -/
noncomputable def evalRelPoly {X Y : CRep k m₀} (Φ : ARelAssign k X Y)
    {u w : Vertex} (p : RelPoly k u w) : X.X u →ₗ[k] Y.X w :=
  p.sum fun ⟨r, hu, hw⟩ c ↦ c • (hu ▸ hw ▸ Φ r)

@[simp]
lemma evalRelPoly_single {X Y : CRep k m₀} (Φ : ARelAssign k X Y) (r : ARel) :
    evalRelPoly k Φ (RelPoly.single k r) = Φ r := by
  simp [evalRelPoly, RelPoly.single]

/-- Pullback of raw relation assignments along `substRel`:
`ARelAssign k X Y →ₗ[k] ARelAssign k (F'_obj k X).toCRep (F'_obj k Y).toCRep`. -/
noncomputable def substRelPullback (X Y : CRep k m₀) :
    ARelAssign k X Y →ₗ[k] ARelAssign k (F'_obj k X).toCRep (F'_obj k Y).toCRep where
  toFun Φ r :=
    (matrixLinearEquiv r.src r.tgt (L := X.X) (L' := Y.X) (m := m₀)).symm
      (fun i j α β ↦ evalRelPoly k Φ (substRel k r i j α β))
  map_add' Φ₁ Φ₂ := by
    funext r; apply LinearMap.ext; intro f; funext j β
    have hadd : ∀ {u w} (p : RelPoly k u w),
        evalRelPoly k (Φ₁ + Φ₂) p = evalRelPoly k Φ₁ p + evalRelPoly k Φ₂ p := fun p ↦ by
      unfold evalRelPoly
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases s with ⟨s', rfl, rfl⟩
      simp [Pi.add_apply, smul_add]
    change ∑ i, ∑ α, evalRelPoly k (Φ₁ + Φ₂) (substRel k r i j α β) (f i α) =
      (∑ i, ∑ α, evalRelPoly k Φ₁ (substRel k r i j α β) (f i α)) +
      (∑ i, ∑ α, evalRelPoly k Φ₂ (substRel k r i j α β) (f i α))
    simp only [hadd, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c Φ := by
    funext r; apply LinearMap.ext; intro f; funext j β
    have hsmul : ∀ {u w} (p : RelPoly k u w),
        evalRelPoly k (c • Φ) p = c • evalRelPoly k Φ p := fun p ↦ by
      unfold evalRelPoly
      rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases s with ⟨s', rfl, rfl⟩
      dsimp only
      rw [Pi.smul_apply, smul_comm]
    change ∑ i, ∑ α, evalRelPoly k (c • Φ) (substRel k r i j α β) (f i α) =
      c • ∑ i, ∑ α, evalRelPoly k Φ (substRel k r i j α β) (f i α)
    simp only [hsmul, LinearMap.smul_apply, Finset.smul_sum]

/-- **Injectivity on raw assignments:** `substRelPullback` is injective for arbitrary `X, Y`. -/
theorem substRelPullback_injective (X Y : CRep k m₀) :
    Function.Injective (substRelPullback k X Y) := by
  intro Φ₁ Φ₂ hEq
  funext r
  obtain ⟨t, α, β, hw⟩ := exists_unique_witness_in_substRel k r
  let e := matrixLinearEquiv t.src t.tgt (k := k) (m := m₀) (L := X.X) (L' := Y.X)
  have h := e.symm.injective (congrFun hEq (Sum.inr t))
  have hentry := congrFun (congrFun (congrFun (congrFun h r.src) r.tgt) α) β
  change evalRelPoly k Φ₁ (substRel k (Sum.inr t) r.src r.tgt α β) =
    evalRelPoly k Φ₂ (substRel k (Sum.inr t) r.src r.tgt α β) at hentry
  rwa [hw, evalRelPoly_single, evalRelPoly_single] at hentry

/-! #### Exactness, full faithfulness, and arbitrary-dimension recognition for `F : ARep k → ARep k` -/

/-- `F'(X)` satisfies all test relations iff `X` satisfies all structural and test relations
(i.e. `X` is an `A`-representation). -/
theorem F'_satisfies_tests_iff (X : CRep k m₀) :
    (∀ t : TestRel, (F'_obj k X).toCRep.evalPoly (testRelPoly k t) = 0) ↔
      (∀ r : ARel, X.evalPoly (aRelPoly k r) = 0) := by
  constructor
  · intro hT r
    obtain ⟨t, α, β, hw⟩ := exists_unique_witness_in_substRel k r
    apply LinearMap.ext; intro a
    have h0 := congrFun (congrFun (LinearMap.congr_fun (hT t)
      (MatrixSpace.single (k := k) t.src r.src α a)) r.tgt) β
    have h1 : ((F'_obj k X).toCRep.evalPoly (testRelPoly k t)
        (MatrixSpace.single (k := k) t.src r.src α a) : MatrixSpace m₀ X.X t.tgt) r.tgt β =
        X.evalPoly (substPoly k (aRelPoly k (Sum.inr t)) r.src r.tgt α β) a := by
      have hF : (F'_obj k X).toCRep.evalPoly (testRelPoly k t) = X.evalMat (substPoly k (testRelPoly k t)) :=
        F'_toCRep_evalPoly k X (testRelPoly k t)
      rw [hF]
      exact X.evalMat_single (substPoly k (testRelPoly k t)) r.src α a r.tgt β
    rw [← substRel_compat_diff k (Sum.inr t) r.src r.tgt α β, hw, relDiff_single] at h1
    rw [h1] at h0
    exact h0
  · intro hA t
    change (F'_toCRep k X).evalPoly (testRelPoly k t) = 0
    rw [F'_toCRep_evalPoly]
    apply LinearMap.ext; intro f; funext j β
    simp only [CRep.evalMat, LinearMap.coe_mk, AddHom.coe_mk]
    change ∑ i, ∑ α, X.evalPoly (substPoly k (testRelPoly k t) i j α β) (f i α) = 0
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro α _
    have hsub := (substRel_compat_diff k (Sum.inr t) i j α β).symm
    dsimp only [aRelPoly] at hsub
    rw [hsub]
    have hzero : X.evalPoly (relDiff k (substRel k (Sum.inr t) i j α β)) = 0 := by
      unfold relDiff
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, CRep.evalPoly_sum,
        CRep.evalPoly_smul]
      apply Finset.sum_eq_zero; intro r _
      rcases r with ⟨r', rfl, rfl⟩
      simp [hA r']
    rw [hzero, LinearMap.zero_apply]

/-- Matrix substitution functor `F : ARep k → ARep k` on objects. -/
noncomputable def F_obj (X : ARep k) : ARep k where
  toA'Rep := F'_obj k X.toCRep
  test_rel := (F'_satisfies_tests_iff k X.toCRep).mpr fun r ↦ by
    cases r with
    | inl sr => exact X.struct_rel sr
    | inr tr => exact X.test_rel tr

/-- Matrix substitution functor `F` on morphisms `ARepHom X Y → ARepHom (F X) (F Y)`. -/
noncomputable def F_map {X Y : ARep k} (f : ARepHom X Y) : ARepHom (F_obj k X) (F_obj k Y) :=
  F'_map k f

/-- **Exactness of `F`:** vertexwise exactness of `X → Y → Z` is equivalent to vertexwise
exactness of `F(X) → F(Y) → F(Z)`. -/
theorem F_exact {X Y Z : ARep k} (f : ARepHom X Y) (g : ARepHom Y Z) :
    (∀ v : Vertex, Function.Exact (f.toFun v) (g.toFun v)) ↔
      (∀ v : Vertex, Function.Exact ((F_map k f).toFun v) ((F_map k g).toFun v)) :=
  F'_exact k f g

/-- **Full faithfulness of `F`:** `F` induces a `k`-linear isomorphism
`ARepHom X Y ≃ₗ[k] ARepHom (F X) (F Y)` (in arbitrary dimensions). -/
noncomputable def F_fullFaithful (X Y : ARep k) :
    ARepHom X Y ≃ₗ[k] ARepHom (F_obj k X) (F_obj k Y) :=
  F'_fullFaithful k X.toCRep Y.toCRep

/-- **Recognition theorem for `F` (arbitrary dimensions):** an `A`-representation `Y` is
isomorphic to `F(X)` for some `A`-representation `X` iff its `K`-restriction satisfies
`RecognitionCond Y.toKRep`. -/
theorem F_recognition_iff (Y : ARep k) :
    (∃ X : ARep k, Nonempty (ARepIso (F_obj k X) Y)) ↔ RecognitionCond Y.toKRep := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact (F'_recognition_iff k Y.toA'Rep).mp ⟨X.toCRep, ⟨e⟩⟩
  · intro hRec
    obtain ⟨X0, ⟨e⟩⟩ := (F'_recognition_iff k Y.toA'Rep).mpr hRec
    have hTests : ∀ t : TestRel, (F'_obj k X0).toCRep.evalPoly (testRelPoly k t) = 0 := fun t ↦ by
      have hcomm := e.toHom.comm_evalPoly (testRelPoly k t)
      rw [Y.test_rel t, LinearMap.zero_comp] at hcomm
      apply LinearMap.ext; intro x
      exact (e.equiv _).injective (by simpa [CRepIso.toHom] using LinearMap.congr_fun hcomm x)
    have hAll := (F'_satisfies_tests_iff k X0).mp hTests
    let X : ARep k :=
      { toCRep := X0
        struct_rel := fun sr ↦ hAll (Sum.inl sr)
        test_rel := fun tr ↦ hAll (Sum.inr tr) }
    exact ⟨X, ⟨e⟩⟩

/-- If a vertex space of `F(X)` is zero, then all vertex spaces of `X` are zero.
Every label has a common coordinate at every output vertex. -/
theorem subsingleton_of_F_obj_vertex (X : ARep k) (v : Vertex)
    (h : Subsingleton ((F_obj k X).X v)) (i : Vertex) : Subsingleton (X.X i) := by
  let α := coordZero m₀_pos v i
  have hsingle := fun a b : X.X i ↦
    @Subsingleton.elim ((F_obj k X).X v) h
      (MatrixSpace.single (k := k) v i α a) (MatrixSpace.single (k := k) v i α b)
  refine ⟨fun a b ↦ ?_⟩
  simpa only [MatrixSpace.single_apply_same] using
    congrArg (fun f : MatrixSpace m₀ X.X v ↦ f i α) (hsingle a b)

/-- No nonzero representation supported at one vertex can be in the image of
the ordinary matrix substitution, even with arbitrary-dimensional inputs. -/
theorem F_omits_single_vertex (X Y : ARep k) (s : Vertex)
    (hs : Nontrivial (Y.X s)) (hy : ∀ v ≠ s, Subsingleton (Y.X v)) :
    IsEmpty (ARepIso (F_obj k X) Y) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : Vertex, v ≠ s := by
    by_cases h : Vertex.p = s
    · exact ⟨.t, by rw [← h]; decide⟩
    · exact ⟨.p, h⟩
  have hv' : Subsingleton ((F_obj k X).X v) :=
    ⟨fun a b ↦ (e.equiv v).injective (@Subsingleton.elim _ (hy v hv) _ _)⟩
  let (i : Vertex) : Subsingleton (X.X i) := subsingleton_of_F_obj_vertex k X v hv' i
  have hFs : Subsingleton ((F_obj k X).X s) :=
    inferInstanceAs (Subsingleton (MatrixSpace m₀ X.X s))
  have hYs : Subsingleton (Y.X s) :=
    ⟨fun a b ↦ (e.equiv s).symm.injective (@Subsingleton.elim _ hFs _ _)⟩
  obtain ⟨a, b, hab⟩ := hs.exists_pair_ne
  exact hab (@Subsingleton.elim _ hYs a b)

end RelationSubstitution

end GorensteinSymmetry.Part1
