module

public import GorensteinSymmetry.Part1.LineTags

/-! # Matrix units and closure of the scalar arrows -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-- Exact disjoint classification of every `K`-arrow `KUnit m₀ u w` into scalar, incoming `H`-family,
or outgoing `H`-family. -/
inductive KUnitClass : Type
  | scalar (s : ScalarArrowIdx)
  | inFam (f : InFamIdx) (h : HIdx m₀)
  | outFam (f : OutFamIdx) (h : HIdx m₀)

namespace KUnitClass

def src : KUnitClass → Vertex
  | .scalar s => s.src
  | .inFam f _ => f.base.v.1
  | .outFam f _ => .line f.a

def tgt : KUnitClass → Vertex
  | .scalar s => s.tgt
  | .inFam f _ => .line f.a
  | .outFam f _ => f.base.w.1

lemma level_lt (c : KUnitClass) : level c.src < level c.tgt := by
  cases c with
  | scalar s => exact s.level_lt
  | inFam f _ => exact f.base.v.level_lt_line f.a
  | outFam f _ => exact f.base.w.line_lt_level f.a

noncomputable def toKUnit : (c : KUnitClass) → KUnit m₀ c.src c.tgt
  | .scalar s => s.toKUnit m₀
  | .inFam f h => f.toKUnit m₀ h
  | .outFam f h => f.toKUnit m₀ h

/-- Classify any `KUnit m₀ u w` (with `level u < level w`) into `KUnitClass`. -/
noncomputable def ofKUnit {u w : Vertex} (huw : level u < level w) (e : KUnit m₀ u w) : KUnitClass :=
  match u, w, huw, e with
  | .p, .o, huw, ⟨i, α, β⟩ =>
      .scalar (.outside ⟨.p, rfl⟩ ⟨.o, rfl⟩ huw i ((outsideCoordEquiv m₀ rfl i).symm α)
        ((outsideCoordEquiv m₀ rfl i).symm β))
  | .p, .q, huw, ⟨i, α, β⟩ =>
      .scalar (.outside ⟨.p, rfl⟩ ⟨.q, rfl⟩ huw i ((outsideCoordEquiv m₀ rfl i).symm α)
        ((outsideCoordEquiv m₀ rfl i).symm β))
  | .p, .t, huw, ⟨i, α, β⟩ =>
      .scalar (.outside ⟨.p, rfl⟩ ⟨.t, rfl⟩ huw i ((outsideCoordEquiv m₀ rfl i).symm α)
        ((outsideCoordEquiv m₀ rfl i).symm β))
  | .o, .q, huw, ⟨i, α, β⟩ =>
      .scalar (.outside ⟨.o, rfl⟩ ⟨.q, rfl⟩ huw i ((outsideCoordEquiv m₀ rfl i).symm α)
        ((outsideCoordEquiv m₀ rfl i).symm β))
  | .o, .t, huw, ⟨i, α, β⟩ =>
      .scalar (.outside ⟨.o, rfl⟩ ⟨.t, rfl⟩ huw i ((outsideCoordEquiv m₀ rfl i).symm α)
        ((outsideCoordEquiv m₀ rfl i).symm β))
  | .q, .t, huw, ⟨i, α, β⟩ =>
      .scalar (.outside ⟨.q, rfl⟩ ⟨.t, rfl⟩ huw i ((outsideCoordEquiv m₀ rfl i).symm α)
        ((outsideCoordEquiv m₀ rfl i).symm β))
  | .p, .line a, _, ⟨i, α, .common h⟩ =>
      .inFam ⟨⟨⟨.p, Or.inl rfl⟩, i, (outsideCoordEquiv m₀ rfl i).symm α⟩, a⟩ h
  | .p, .line a, _, ⟨_, _, .extra _ _⟩ =>
      .scalar (.extraIn ⟨.p, Or.inl rfl⟩ a)
  | .o, .line a, _, ⟨i, α, .common h⟩ =>
      .inFam ⟨⟨⟨.o, Or.inr rfl⟩, i, (outsideCoordEquiv m₀ rfl i).symm α⟩, a⟩ h
  | .o, .line a, _, ⟨_, _, .extra _ _⟩ =>
      .scalar (.extraIn ⟨.o, Or.inr rfl⟩ a)
  | .line a, .q, _, ⟨i, .common h, β⟩ =>
      .outFam ⟨a, ⟨⟨.q, Or.inl rfl⟩, i, (outsideCoordEquiv m₀ rfl i).symm β⟩⟩ h
  | .line a, .q, _, ⟨_, .extra _ _, _⟩ =>
      .scalar (.extraOut a ⟨.q, Or.inl rfl⟩)
  | .line a, .t, _, ⟨i, .common h, β⟩ =>
      .outFam ⟨a, ⟨⟨.t, Or.inr rfl⟩, i, (outsideCoordEquiv m₀ rfl i).symm β⟩⟩ h
  | .line a, .t, _, ⟨_, .extra _ _, _⟩ =>
      .scalar (.extraOut a ⟨.t, Or.inr rfl⟩)
  | .p, .p, huw, _ => absurd huw (lt_irrefl _)
  | .o, .p, huw, _ => absurd huw (by decide)
  | .o, .o, huw, _ => absurd huw (lt_irrefl _)
  | .q, .p, huw, _ => absurd huw (by decide)
  | .q, .o, huw, _ => absurd huw (by decide)
  | .q, .q, huw, _ => absurd huw (lt_irrefl _)
  | .q, .line _, huw, _ => absurd huw (by simp [Vertex.level])
  | .t, .p, huw, _ => absurd huw (by decide)
  | .t, .o, huw, _ => absurd huw (by decide)
  | .t, .q, huw, _ => absurd huw (by decide)
  | .t, .t, huw, _ => absurd huw (lt_irrefl _)
  | .t, .line _, huw, _ => absurd huw (by simp [Vertex.level])
  | .line _, .p, huw, _ => absurd huw (by simp [Vertex.level])
  | .line _, .o, huw, _ => absurd huw (by simp [Vertex.level])
  | .line _, .line _, huw, _ => absurd huw (by simp [Vertex.level])

lemma ofKUnit_src {u w : Vertex} (huw : level u < level w) (e : KUnit m₀ u w) :
    (ofKUnit huw e).src = u := by
  cases u <;> cases w <;> try (simp [Vertex.level] at huw; done)
  all_goals rcases e with ⟨i, α, β⟩
  all_goals try rfl
  all_goals cases α <;> try rfl
  all_goals cases β <;> rfl

lemma ofKUnit_tgt {u w : Vertex} (huw : level u < level w) (e : KUnit m₀ u w) :
    (ofKUnit huw e).tgt = w := by
  cases u <;> cases w <;> try (simp [Vertex.level] at huw; done)
  all_goals rcases e with ⟨i, α, β⟩
  all_goals try rfl
  all_goals cases α <;> try rfl
  all_goals cases β <;> rfl

lemma ofKUnit_toKUnit {u w : Vertex} (huw : level u < level w) (e : KUnit m₀ u w) :
    HEq (ofKUnit huw e).toKUnit e := by
  cases u <;> cases w <;> try (simp [Vertex.level] at huw; done)
  all_goals rcases e with ⟨i, α, β⟩
  all_goals try (simp only [ofKUnit, toKUnit, ScalarArrowIdx.toKUnit, Equiv.apply_symm_apply]; exact HEq.rfl)
  · cases β with
    | common h =>
      simp only [ofKUnit, toKUnit, InFamIdx.toKUnit, Equiv.apply_symm_apply]
      exact HEq.rfl
    | extra h1 _ =>
      cases h1; cases α with
      | common u0 => cases u0; exact HEq.rfl
      | extra _ h3 => exact absurd rfl h3
  · cases β with
    | common h =>
      simp only [ofKUnit, toKUnit, InFamIdx.toKUnit, Equiv.apply_symm_apply]
      exact HEq.rfl
    | extra h1 _ =>
      cases h1; cases α with
      | common u0 => cases u0; exact HEq.rfl
      | extra h2 _ => cases h2
  · cases α with
    | common h =>
      simp only [ofKUnit, toKUnit, OutFamIdx.toKUnit, Equiv.apply_symm_apply]
      exact HEq.rfl
    | extra h1 _ =>
      cases h1; cases β with
      | common u0 => cases u0; exact HEq.rfl
      | extra h2 _ => cases h2
  · cases α with
    | common h =>
      simp only [ofKUnit, toKUnit, OutFamIdx.toKUnit, Equiv.apply_symm_apply]
      exact HEq.rfl
    | extra h1 _ =>
      cases h1; cases β with
      | common u0 => cases u0; exact HEq.rfl
      | extra h2 _ => cases h2

lemma ofKUnit_scalar (s : ScalarArrowIdx) :
    ofKUnit s.level_lt (s.toKUnit m₀) = .scalar s := by
  cases s with
  | outside v w hvw i α β =>
    rcases v with ⟨v, hv⟩; rcases w with ⟨w, hw⟩
    cases v <;> cases w <;> try (simp [Vertex.isOutside, Vertex.isLine] at hv hw; done)
    all_goals try (simp [Vertex.level] at hvw; done)
    all_goals
      dsimp only [ScalarArrowIdx.src, ScalarArrowIdx.tgt, ScalarArrowIdx.toKUnit, ofKUnit]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  | extraIn v a =>
    rcases v with ⟨v, hv⟩
    rcases hv with rfl | rfl <;> rfl
  | extraOut a w =>
    rcases w with ⟨w, hw⟩
    rcases hw with rfl | rfl <;> rfl

lemma ofKUnit_inFam (f : InFamIdx) (h : HIdx m₀) :
    ofKUnit (f.base.v.level_lt_line f.a) (f.toKUnit m₀ h) = .inFam f h := by
  rcases f with ⟨⟨⟨v, hv⟩, i, α⟩, a⟩
  rcases hv with rfl | rfl <;> simp [ofKUnit, InFamIdx.toKUnit]

lemma ofKUnit_outFam (f : OutFamIdx) (h : HIdx m₀) :
    ofKUnit (f.base.w.line_lt_level f.a) (f.toKUnit m₀ h) = .outFam f h := by
  rcases f with ⟨a, ⟨⟨w, hw⟩, i, β⟩⟩
  rcases hw with rfl | rfl <;> simp [ofKUnit, OutFamIdx.toKUnit]

end KUnitClass

/-- A coordinate is independent of the common line index if it is outside
the line or is the extra coordinate at a line vertex. -/
private def fixedCoord {v i} : CoordIdx m₀ v i → Prop
  | .common _ => v.isOutside = true
  | .extra _ _ => True

private lemma fixedOutside {v i} (hv : v.isOutside = true) (c : CoordIdx m₀ v i) :
    fixedCoord c := by
  cases c
  · exact hv
  · trivial

private lemma scalar_fixed (s : ScalarArrowIdx) :
    fixedCoord (s.toKUnit m₀).srcCoord ∧ fixedCoord (s.toKUnit m₀).dstCoord := by
  cases s with
  | outside v w _ _ _ _ => exact ⟨fixedOutside v.2 _, fixedOutside w.2 _⟩
  | extraIn v a => exact ⟨fixedOutside v.isOutside _, trivial⟩
  | extraOut a w => exact ⟨trivial, fixedOutside w.isOutside _⟩

/-- Products of scalar arrows are scalar whenever the product is nonzero.
Only the two outer coordinates of the composite matter. -/
lemma scalar_comp {s₁ s₂ : ScalarArrowIdx} (h : s₁.tgt = s₂.src)
    {e : KUnit m₀ s₁.src s₂.tgt}
    (he : (s₂.toKUnit m₀).comp? (h ▸ s₁.toKUnit m₀) = some e) :
    ∃ s, KUnitClass.ofKUnit (lt_trans (h ▸ s₁.level_lt) s₂.level_lt) e = .scalar s := by
  have compose {u v w : Vertex} (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
      (hu : fixedCoord e₁.srcCoord) (hw : fixedCoord e₂.dstCoord) {f : KUnit m₀ u w}
      (hf : e₂.comp? e₁ = some f) : fixedCoord f.srcCoord ∧ fixedCoord f.dstCoord := by
    rcases e₁ with ⟨i, α, β⟩
    rcases e₂ with ⟨j, γ, δ⟩
    by_cases hij : i = j
    · subst j
      simp only [KUnit.comp?, ↓reduceDIte] at hf
      split at hf
      · cases hf; exact ⟨hu, hw⟩
      · contradiction
    · simp [KUnit.comp?, hij] at hf
  have fixed {u w} (huw : level u < level w) (f : KUnit m₀ u w)
      (hf : fixedCoord f.srcCoord ∧ fixedCoord f.dstCoord) :
      ∃ s, KUnitClass.ofKUnit huw f = .scalar s := by
    have hs := KUnitClass.ofKUnit_src huw f
    have ht := KUnitClass.ofKUnit_tgt huw f
    have heq := KUnitClass.ofKUnit_toKUnit huw f
    generalize KUnitClass.ofKUnit huw f = c at *
    subst u w
    cases eq_of_heq heq
    cases c with
    | scalar s => exact ⟨s, rfl⟩
    | inFam _ _ => exact absurd hf.2 Bool.false_ne_true
    | outFam _ _ => exact absurd hf.1 Bool.false_ne_true
  have hu {v} (h : s₁.tgt = v) : fixedCoord (KUnit.srcCoord (h ▸ s₁.toKUnit m₀ : KUnit m₀ s₁.src v)) := by
    cases h
    exact (scalar_fixed s₁).1
  exact fixed _ e (compose _ _ (hu h) (scalar_fixed s₂).2 he)

lemma KUnitClass.ofKUnit_transport {a b c d : Vertex} (ha : a = c) (hb : b = d)
    (e : KUnit m₀ a b) (h₁ : a.level < b.level) (h₂ : c.level < d.level) :
    KUnitClass.ofKUnit h₂ (ha ▸ hb ▸ e) = KUnitClass.ofKUnit h₁ e := by
  cases ha; cases hb; rfl

/-- The scalar product test reads the actual product at the chosen multiplicity. -/
noncomputable def scalarTag? {u w : Vertex} (h : level u < level w) (e : KUnit m₀ u w) :
    Option (Tag m₀) :=
  match KUnitClass.ofKUnit h e with
  | .scalar s => some (tagScalar s)
  | _ => none

lemma scalarTag_comp {s₁ s₂ : ScalarArrowIdx} (h : s₁.tgt = s₂.src)
    {e : KUnit m₀ s₁.src s₂.tgt}
    (he : (s₂.toKUnit m₀).comp? (h ▸ s₁.toKUnit m₀) = some e) :
    ∃ s, scalarTag? (lt_trans (h ▸ s₁.level_lt) s₂.level_lt) e = some (tagScalar s) ∧
      ∃ (hu : s.src = s₁.src) (hw : s.tgt = s₂.tgt), e = hu ▸ hw ▸ s.toKUnit m₀ := by
  obtain ⟨s, hs⟩ := scalar_comp h he
  have hu := KUnitClass.ofKUnit_src (lt_trans (h ▸ s₁.level_lt) s₂.level_lt) e
  have hw := KUnitClass.ofKUnit_tgt (lt_trans (h ▸ s₁.level_lt) s₂.level_lt) e
  have heq := KUnitClass.ofKUnit_toKUnit (lt_trans (h ▸ s₁.level_lt) s₂.level_lt) e
  rw [hs] at hu hw heq
  refine ⟨s, by rw [scalarTag?, hs], hu, hw, ?_⟩
  have cast_eq {a b c d : Vertex} (ha : a = c) (hb : b = d)
      (e : KUnit m₀ a b) (f : KUnit m₀ c d) (h : HEq e f) : f = ha ▸ hb ▸ e := by
    cases ha; cases hb; exact (eq_of_heq h).symm
  exact cast_eq hu hw _ e heq

end GorensteinSymmetry.Part1
