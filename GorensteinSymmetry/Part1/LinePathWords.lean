module

public import GorensteinSymmetry.Part1.LineExtraBlockIdentityRead
public import Mathlib.Data.List.OfFn

/-! # Word coordinates of arbitrary paths between line vertices -/

public noncomputable section

namespace GorensteinSymmetry.Part1

set_option maxRecDepth 12000

theorem CPath.level_le {m : ℕ} {u v : Vertex} (p : CPath m u v) : u.level ≤ v.level := by
  induction p with
  | nil => exact le_rfl
  | cons α _ ih =>
    apply le_trans ih
    cases α with
    | kUnit h _ => exact le_of_lt h
    | step a _ hs ht =>
      rw [hs, ht]
      rfl

/-- The tags of the step arrows, in chronological order. -/
@[expose] def CPath.stepTags {m : ℕ} {u : Vertex} : {v : Vertex} → CPath m u v → List (Tag m)
  | _, .nil => []
  | _, .cons (.kUnit _ _) p => p.stepTags
  | _, .cons (.step _ y _ _) p => p.stepTags ++ [y]

theorem CPath.stepTags_comp {m : ℕ} {u v w : Vertex} (q : CPath m v w) (p : CPath m u v) :
    (q.comp p).stepTags = p.stepTags ++ q.stepTags := by
  induction q with
  | nil => simp [CPath.stepTags]
  | cons α q ih =>
    cases α <;> simp [CPath.comp, CPath.stepTags, ih, List.append_assoc]

theorem StepInterval.wordPathAux_stepTags {m : ℕ} (s n : ℕ) (hb : s + n ≤ 12)
    (w : Fin n → Tag m) : (StepInterval.wordPathAux s n hb w).stepTags = List.ofFn w := by
  induction n with
  | zero => simp [StepInterval.wordPathAux, CPath.stepTags]
  | succ n ih =>
    rw [StepInterval.wordPathAux, CPath.stepTags, ih, List.ofFn_succ']
    change (List.ofFn fun i : Fin n ↦ w i.castSucc) ++ [w ⟨n, Nat.lt_succ_self n⟩] =
      (List.ofFn fun i : Fin n ↦ w i.castSucc).concat (w (Fin.last n))
    exact List.concat_eq_append.symm

theorem StepInterval.wordPath_stepTags {m : ℕ} (J : StepInterval) (w : Fin J.len → Tag m) :
    (J.wordPath w).stepTags = List.ofFn w := StepInterval.wordPathAux_stepTags J.start.val J.len J.hbound w

/-- Any path between line vertices follows a chronological step word,
including the empty path at a single vertex. -/
theorem CPath.exists_lineWord {m : ℕ} (a : Fin 13) {v : Vertex} (p : CPath m (.line a) v)
    (b : Fin 13) (hb : v = .line b) :
    ∃ (n : ℕ) (h : a.val + n = b.val) (w : Fin n → Tag m),
      HEq p (StepInterval.wordPathAux a.val n (by omega) w) := by
  induction p generalizing b with
  | nil =>
    have he := Vertex.line.inj hb
    subst b
    exact ⟨0, Nat.add_zero _, Fin.elim0, HEq.rfl⟩
  | cons α p ih =>
    cases α with
    | kUnit h e =>
      rw [hb] at h
      exact False.elim ((not_lt_of_ge p.level_le) (show _ < (.line a : Vertex).level from h))
    | step c y hs ht =>
      obtain ⟨n, hn, w, hw⟩ := ih c.castSucc hs
      have hc := Vertex.line.inj (ht.symm.trans hb)
      subst b
      have hlen : a.val + (n + 1) = c.succ.val := by
        change a.val + n = c.val at hn
        change a.val + (n + 1) = c.val + 1
        omega
      refine ⟨n + 1, hlen, Fin.lastCases y w, ?_⟩
      have hword : (fun i : Fin n ↦ Fin.lastCases y w i.castSucc) = w := by
        funext i
        exact Fin.lastCases_castSucc i
      have hy : Fin.lastCases y w (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = y :=
        Fin.lastCases_last
      rw [StepInterval.wordPathAux, hword, hy]
      have hh : (⟨a.val + n, by omega⟩ : Fin 12) = c := Fin.ext hn
      have hcons {u₁ u₂ v₁ v₂ : Vertex} (h₁ : u₁ = u₂) (h₂ : v₁ = v₂)
          {p₁ : CPath m (.line a) u₁} {p₂ : CPath m (.line a) u₂}
          {α₁ : CArrow m u₁ v₁} {α₂ : CArrow m u₂ v₂}
          (hp : HEq p₁ p₂) (ha : HEq α₁ α₂) :
          HEq (CPath.cons α₁ p₁) (CPath.cons α₂ p₂) := by
        cases h₁
        cases h₂
        rw [eq_of_heq hp, eq_of_heq ha]
      have hstep {u₁ v₁ u₂ v₂ : Vertex} (c₁ c₂ : Fin 12) (he : c₁ = c₂) (y' : Tag m)
          (hs₁ : u₁ = .line c₁.castSucc) (ht₁ : v₁ = .line c₁.succ)
          (hs₂ : u₂ = .line c₂.castSucc) (ht₂ : v₂ = .line c₂.succ) :
          HEq (CArrow.step c₁ y' hs₁ ht₁) (CArrow.step c₂ y' hs₂ ht₂) := by
        subst c₂ u₁ v₁ u₂ v₂
        exact HEq.rfl
      exact hcons (hs.trans (congrArg (fun f : Fin 12 ↦ Vertex.line f.castSucc) hh.symm))
        (ht.trans (congrArg (fun f : Fin 12 ↦ Vertex.line f.succ) hh.symm)) hw
        (hstep c _ hh.symm y hs ht _ _)

theorem CPath.stepTags_heq {m : ℕ} {u v u' v' : Vertex} {p : CPath m u v} {p' : CPath m u' v'}
    (hu : u = u') (hv : v = v') (h : HEq p p') : p.stepTags = p'.stepTags := by
  subst u' v'
  rw [eq_of_heq h]

/-- The word of a path between line vertices has one tag for each step
between its endpoints. -/
theorem CPath.line_stepTags_length {m : ℕ} {a b : Fin 13} (p : CPath m (.line a) (.line b)) :
    p.stepTags.length = b.val - a.val := by
  obtain ⟨n, hn, w, he⟩ := p.exists_lineWord a b rfl
  have ht : p.stepTags = List.ofFn w := by
    have hs : Vertex.line a = .line (⟨a.val, by have := a.isLt; omega⟩ : Fin 13) := rfl
    have ht : Vertex.line b = .line (⟨a.val + n, by omega⟩ : Fin 13) :=
      congrArg Vertex.line (Fin.ext hn.symm)
    rw [CPath.stepTags_heq hs ht he, StepInterval.wordPathAux_stepTags]
  rw [ht, List.length_ofFn]
  omega

theorem CPath.line_start_le {m : ℕ} {a b : Fin 13} (p : CPath m (.line a) (.line b)) :
    a.val ≤ b.val := by
  obtain ⟨n, hn, _, _⟩ := p.exists_lineWord a b rfl
  omega

/-- Two paths between fixed line vertices with the same step tags agree. -/
theorem CPath.line_stepTags_injective {m : ℕ} {a b : Fin 13} :
    Function.Injective (CPath.stepTags : CPath m (.line a) (.line b) → List (Tag m)) := by
  intro p q hpq
  obtain ⟨n, hn, wp, hp⟩ := p.exists_lineWord a b rfl
  obtain ⟨n', hn', wq, hq⟩ := q.exists_lineWord a b rfl
  have he : n' = n := by omega
  subst n'
  have hs : Vertex.line a = .line (⟨a.val, by have := a.isLt; omega⟩ : Fin 13) := rfl
  have ht : Vertex.line b = .line (⟨a.val + n, by omega⟩ : Fin 13) :=
    congrArg Vertex.line (Fin.ext hn.symm)
  rw [CPath.stepTags_heq hs ht hp, CPath.stepTags_heq hs ht hq,
    StepInterval.wordPathAux_stepTags, StepInterval.wordPathAux_stepTags] at hpq
  have hw := List.ofFn_injective hpq
  subst wq
  exact eq_of_heq (hp.trans hq.symm)

end GorensteinSymmetry.Part1
