module

public import GorensteinSymmetry.Part1.LineLaws

/-! # Products of matrix-unit letters

For each test, the optional result letter encodes the product of the
corresponding matrix units. The same computations govern both the
differential of a substituted relation and the overlap of two tests. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part1

theorem testKLeftTags_second_ne_padding (t : TestKIdx) : (testKLeftTags t).2 ≠ tagU := by
  rw [tagU, ← namedTagEmb_u]
  cases t <;> intro h <;> cases namedTagEmb.injective h

/-- The classification of a named matrix unit recovers the class we started from. -/
theorem KUnitClass.of_toKUnit (c : KUnitClass) : ofKUnit c.level_lt c.toKUnit = c := by
  cases c with
  | scalar s =>
    cases s with
    | outside v w h i α β =>
      rcases v with ⟨v, hv⟩
      rcases w with ⟨w, hw⟩
      cases v <;> cases w <;> try (simp [Vertex.isOutside, Vertex.isLine] at hv hw; done)
      all_goals try (simp [Vertex.level] at h; done)
      all_goals simp [ofKUnit, src, tgt, toKUnit, ScalarArrowIdx.src, ScalarArrowIdx.tgt, ScalarArrowIdx.toKUnit]
    | extraIn v a =>
      rcases v with ⟨v, hv⟩
      rcases hv with rfl | rfl <;> rfl
    | extraOut a w =>
      rcases w with ⟨w, hw⟩
      rcases hw with rfl | rfl <;> rfl
  | inFam f h =>
    rcases f with ⟨⟨⟨v, hv⟩, i, α⟩, a⟩
    rcases hv with rfl | rfl <;>
      simp [ofKUnit, toKUnit, src, tgt, InFamIdx.toKUnit]
  | outFam f h =>
    rcases f with ⟨a, ⟨⟨w, hw⟩, i, β⟩⟩
    rcases hw with rfl | rfl <;>
      simp [ofKUnit, toKUnit, src, tgt, OutFamIdx.toKUnit]

/-- A named unit with the vertices and coordinates of a class has that class. -/
theorem KUnitClass.ofKUnit_of_heq {u w : Vertex} (h : level u < level w) (e : KUnit m₀ u w)
    (c : KUnitClass) (hu : c.src = u) (hw : c.tgt = w) (he : HEq e c.toKUnit) :
    KUnitClass.ofKUnit h e = c := by
  subst hu hw
  rw [eq_of_heq he]
  exact KUnitClass.of_toKUnit c

/-! ### Result tags of the product tests and ordinary unit products -/

theorem KUnit.heq_rec₂ {a b c d : Vertex} (h₁ : a = c) (h₂ : b = d) (x : KUnit m₀ a b)
    (y : KUnit m₀ c d) (hy : y = h₁ ▸ h₂ ▸ x) : HEq y x := by
  subst h₁ h₂ hy
  rfl

theorem KUnit.heq_recTgt {a b c : Vertex} (h : b = c) (x : KUnit m₀ a b)
    (y : KUnit m₀ a c) (hy : y = h ▸ x) : HEq y x := by
  subst h hy
  rfl

/-- An optional result tag is the scalar letter of an optional ordinary
product. -/
def ScalarResult (r : Option (Tag m₀)) {u w : Vertex} (e : Option (KUnit m₀ u w)) : Prop :=
  (r = none ∧ e = none) ∨
    ∃ (s : ScalarArrowIdx) (e' : KUnit m₀ u w), r = some (tagScalar s) ∧ e = some e' ∧
      s.src = u ∧ s.tgt = w ∧ HEq e' (s.toKUnit m₀)

theorem ScalarResult.unique {r r' : Option (Tag m₀)} {u w : Vertex} {e : Option (KUnit m₀ u w)}
    (h : ScalarResult r e) (h' : ScalarResult r' e) : r = r' := by
  rcases h with ⟨hr, he⟩ | ⟨s, e₁, hr, he, hs, ht, hh⟩ <;>
    rcases h' with ⟨hr', he'⟩ | ⟨s', e₁', hr', he', hs', ht', hh'⟩
  · rw [hr, hr']
  · rw [he] at he'; cases he'
  · rw [he] at he'; cases he'
  · rw [he] at he'
    cases Option.some.inj he'
    have hu : u.level < w.level := by rw [← hs, ← ht]; exact s.level_lt
    have h₁ := KUnitClass.ofKUnit_of_heq hu e₁ (.scalar s) hs ht hh
    have h₂ := KUnitClass.ofKUnit_of_heq hu e₁ (.scalar s') hs' ht' hh'
    rw [h₁] at h₂
    rw [hr, hr', KUnitClass.scalar.inj h₂]

/-- When both reductions of a triple end in scalar results, associativity of
ordinary unit products makes the two final tags agree. -/
theorem result_eq_of_assoc {u v w z : Vertex} (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w)
    (e₁ : KUnit m₀ u v) (L R : Option TestKIdx)
    (hL : ScalarResult (L.bind testKResultTag?) ((e₃.comp? e₂).bind (fun e ↦ e.comp? e₁)))
    (hR : ScalarResult (R.bind testKResultTag?) ((e₂.comp? e₁).bind (fun e ↦ e₃.comp? e))) :
    L.bind testKResultTag? = R.bind testKResultTag? := by
  rw [KUnit.comp?_assoc] at hL
  exact hL.unique hR

/-- The scalar product test records the ordinary product of two scalar units. -/
theorem dd_scalarResult (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src) {u v w : Vertex}
    (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (hu : s₁.src = u) (hv : s₂.src = v)
    (hw : s₂.tgt = w) (he₁ : HEq e₁ (s₁.toKUnit m₀)) (he₂ : HEq e₂ (s₂.toKUnit m₀)) :
    ScalarResult (testKResultTag? (.dd s₂ s₁ h)) (e₂.comp? e₁) := by
  subst hu hv hw
  cases eq_of_heq he₂
  have he₁' : e₁ = h ▸ s₁.toKUnit m₀ :=
    eq_of_heq (he₁.trans (KUnit.heq_recTgt h _ _ rfl).symm)
  subst he₁'
  simp only [testKResultTag?]
  cases he : (s₂.toKUnit m₀).comp? (h ▸ s₁.toKUnit m₀) with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some e =>
    obtain ⟨s, hdec, hs', ht', hp⟩ := scalarTag_comp h he
    exact Or.inr ⟨s, _, hdec, rfl, hs', ht', KUnit.heq_rec₂ hs' ht' _ _ hp⟩

/-- The column-row test records the ordinary product of the two family
units, which vanishes unless the two common indices agree. -/
theorem c_b_scalarResult (c : OutFamIdx) (f : InFamIdx) (h : f.a = c.a) (a b : HIdx m₀)
    {u v w : Vertex} (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (hu : f.base.v.1 = u)
    (hv : Vertex.line f.a = v) (hw : c.base.w.1 = w)
    (he₁ : HEq e₁ (f.toKUnit m₀ a)) (he₂ : HEq e₂ (c.toKUnit m₀ b)) :
    ScalarResult (if a = b then testKResultTag? (.c_b c f h) else none) (e₂.comp? e₁) := by
  rcases c with ⟨ca, ⟨⟨cw, hcw⟩, cl, cβ⟩⟩
  rcases f with ⟨⟨⟨fv, hfv⟩, fl, fα⟩, fa⟩
  dsimp only at h hu hv hw he₁ he₂ ⊢
  subst h hu hv hw
  cases eq_of_heq he₁
  cases eq_of_heq he₂
  by_cases hl : fl = cl
  · subst hl
    by_cases hab : a = b
    · subst hab
      let σ : ScalarArrowIdx := .outside ⟨fv, InOutsideVertex.isOutside ⟨fv, hfv⟩⟩
        ⟨cw, OutOutsideVertex.isOutside ⟨cw, hcw⟩⟩
        (lt_trans (InOutsideVertex.level_lt_line ⟨fv, hfv⟩ fa)
          (OutOutsideVertex.line_lt_level fa ⟨cw, hcw⟩)) fl fα cβ
      refine Or.inr ⟨σ, σ.toKUnit m₀, ?_, ?_, rfl, rfl, HEq.rfl⟩
      · simp only [testKResultTag?, ite_true, dite_true]
        rfl
      · simp [KUnit.comp?, InFamIdx.toKUnit, OutFamIdx.toKUnit, ScalarArrowIdx.toKUnit, σ]
    · refine Or.inl ⟨by simp [hab], ?_⟩
      unfold KUnit.comp?
      split
      · split
        · rename_i h2
          exact absurd (CoordIdx.common.inj h2) hab
        · rfl
      · rfl
  · refine Or.inl ⟨?_, ?_⟩
    · split_ifs <;> simp [testKResultTag?, hl]
    · simp [KUnit.comp?, InFamIdx.toKUnit, OutFamIdx.toKUnit, hl]

theorem Vertex.in_of_lt_in {v w : Vertex} (hv : v.isOutside = true) (hw : w = .p ∨ w = .o)
    (h : v.level < w.level) : v = .p ∨ v = .o := by
  revert h hv
  rcases hw with rfl | rfl <;> cases v <;> first | decide | simp [Vertex.isOutside, Vertex.isLine]

theorem Vertex.out_of_out_lt {v w : Vertex} (hw : w.isOutside = true) (hv : v = .q ∨ v = .t)
    (h : v.level < w.level) : w = .q ∨ w = .t := by
  revert h hw
  rcases hv with rfl | rfl <;> cases w <;> first | decide | simp [Vertex.isOutside, Vertex.isLine]

/-- The row-scalar test records the ordinary product of a scalar and a row
unit, which is again a row unit with the same common index. -/
theorem b_d_rowResult (f : InFamIdx) (s : ScalarArrowIdx) (h : s.tgt = f.base.v.1) (a : HIdx m₀)
    {u v w : Vertex} (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (hu : s.src = u)
    (hv : f.base.v.1 = v) (hw : Vertex.line f.a = w)
    (he₁ : HEq e₁ (s.toKUnit m₀)) (he₂ : HEq e₂ (f.toKUnit m₀ a)) :
    (testKResultTag? (.b_d f s h) = none ∧ e₂.comp? e₁ = none) ∨
      ∃ (f' : InFamIdx) (e' : KUnit m₀ u w), testKResultTag? (.b_d f s h) = some (tagRow f') ∧
        e₂.comp? e₁ = some e' ∧ f'.a = f.a ∧ f'.base.v.1 = u ∧ HEq e' (f'.toKUnit m₀ a) := by
  rcases f with ⟨⟨⟨fv, hfv⟩, fl, fα⟩, fa⟩
  cases s with
  | extraIn sv sa =>
    exfalso
    change Vertex.line sa = fv at h
    rcases hfv with rfl | rfl <;> cases h
  | extraOut sa sw =>
    exfalso
    change sw.1 = fv at h
    rcases sw with ⟨sw, hsw⟩
    dsimp only at h
    subst h
    rcases hfv with rfl | rfl <;> rcases hsw with h' | h' <;> cases h'
  | outside sv sw hlt i α β =>
    rcases sv with ⟨sv, hsv⟩
    rcases sw with ⟨sw, hsw⟩
    change sw = fv at h
    dsimp only at hu hv hw he₁ he₂ ⊢
    subst h hu hv hw
    cases eq_of_heq he₁
    cases eq_of_heq he₂
    by_cases hi : i = fl
    · subst hi
      by_cases hβ : β = fα
      · subst hβ
        have hvIn : sv = .p ∨ sv = .o := Vertex.in_of_lt_in hsv hfv hlt
        refine Or.inr ⟨⟨⟨⟨sv, hvIn⟩, i, α⟩, fa⟩, _, ?_, ?_, rfl, rfl, HEq.rfl⟩
        · simp [testKResultTag?]
        · unfold KUnit.comp?
          simp [ScalarArrowIdx.toKUnit, InFamIdx.toKUnit]
      · refine Or.inl ⟨?_, ?_⟩
        · simp [testKResultTag?, hβ]
        · unfold KUnit.comp?
          simp [ScalarArrowIdx.toKUnit, InFamIdx.toKUnit, hβ]
    · refine Or.inl ⟨?_, ?_⟩
      · simp [testKResultTag?, hi]
      · unfold KUnit.comp?
        simp [ScalarArrowIdx.toKUnit, InFamIdx.toKUnit, hi]

/-- The scalar-column test records the ordinary product of a column and a
scalar unit, which is again a column unit with the same common index. -/
theorem d_c_colResult (s : ScalarArrowIdx) (f : OutFamIdx) (h : f.base.w.1 = s.src) (b : HIdx m₀)
    {u v w : Vertex} (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (hu : Vertex.line f.a = u)
    (hv : f.base.w.1 = v) (hw : s.tgt = w)
    (he₁ : HEq e₁ (f.toKUnit m₀ b)) (he₂ : HEq e₂ (s.toKUnit m₀)) :
    (testKResultTag? (.d_c s f h) = none ∧ e₂.comp? e₁ = none) ∨
      ∃ (f' : OutFamIdx) (e' : KUnit m₀ u w), testKResultTag? (.d_c s f h) = some (tagCol f') ∧
        e₂.comp? e₁ = some e' ∧ f'.a = f.a ∧ f'.base.w.1 = w ∧ HEq e' (f'.toKUnit m₀ b) := by
  rcases f with ⟨fa, ⟨⟨fw, hfw⟩, fl, fβ⟩⟩
  cases s with
  | extraIn sv sa =>
    exfalso
    change fw = sv.1 at h
    rcases sv with ⟨sv, hsv⟩
    dsimp only at h
    subst h
    rcases hfw with rfl | rfl <;> rcases hsv with h' | h' <;> cases h'
  | extraOut sa sw =>
    exfalso
    change fw = Vertex.line sa at h
    rcases hfw with rfl | rfl <;> cases h
  | outside sv sw hlt i α β =>
    rcases sv with ⟨sv, hsv⟩
    rcases sw with ⟨sw, hsw⟩
    change fw = sv at h
    dsimp only at hu hv hw he₁ he₂ ⊢
    subst h hu hv hw
    cases eq_of_heq he₁
    cases eq_of_heq he₂
    by_cases hi : fl = i
    · subst hi
      by_cases hα : fβ = α
      · subst hα
        have hwOut : sw = .q ∨ sw = .t := Vertex.out_of_out_lt hsw hfw hlt
        refine Or.inr ⟨⟨fa, ⟨⟨sw, hwOut⟩, fl, β⟩⟩, _, ?_, ?_, rfl, rfl, HEq.rfl⟩
        · simp [testKResultTag?]
        · unfold KUnit.comp?
          simp [ScalarArrowIdx.toKUnit, OutFamIdx.toKUnit]
      · refine Or.inl ⟨?_, ?_⟩
        · simp [testKResultTag?, hα]
        · unfold KUnit.comp?
          simp [ScalarArrowIdx.toKUnit, OutFamIdx.toKUnit, hα]
    · refine Or.inl ⟨?_, ?_⟩
      · simp [testKResultTag?, hi]
      · unfold KUnit.comp?
        simp [ScalarArrowIdx.toKUnit, OutFamIdx.toKUnit, hi]

/-- A column never composes with an incoming extra arrow. -/
theorem c_exIn_comp_none (c : OutFamIdx) (v : InOutsideVertex) (a : Fin 13) (ha : a = c.a)
    (b : HIdx m₀) {u x w : Vertex} (e₂ : KUnit m₀ x w) (e₁ : KUnit m₀ u x) (hu : v.1 = u)
    (hx : Vertex.line a = x) (hw : c.base.w.1 = w)
    (he₁ : HEq e₁ ((ScalarArrowIdx.extraIn v a).toKUnit m₀)) (he₂ : HEq e₂ (c.toKUnit m₀ b)) :
    e₂.comp? e₁ = none := by
  rcases c with ⟨ca, ⟨⟨cw, hcw⟩, cl, cβ⟩⟩
  dsimp only at ha hw he₂
  subst ha hu hx hw
  cases eq_of_heq he₁
  cases eq_of_heq he₂
  unfold KUnit.comp?
  split
  · rename_i hl
    rw [ite_eq_right]
    intro hc
    have hl' : Vertex.line a = cl := hl
    subst hl'
    cases hl
    cases hc
  · rfl

theorem ScalarResult.none_of_comp {u w : Vertex} {e : Option (KUnit m₀ u w)} (h : e = none) :
    ScalarResult none e := Or.inl ⟨rfl, h⟩

/-- An outgoing extra arrow never composes with a row. -/
theorem exOut_b_comp_none (a : Fin 13) (w : OutOutsideVertex) (f : InFamIdx) (ha : f.a = a)
    (h : HIdx m₀) {u x z : Vertex} (e₂ : KUnit m₀ x z) (e₁ : KUnit m₀ u x) (hu : f.base.v.1 = u)
    (hx : Vertex.line a = x) (hz : w.1 = z)
    (he₁ : HEq e₁ (f.toKUnit m₀ h)) (he₂ : HEq e₂ ((ScalarArrowIdx.extraOut a w).toKUnit m₀)) :
    e₂.comp? e₁ = none := by
  rcases f with ⟨⟨⟨fv, hfv⟩, fl, fα⟩, fa⟩
  dsimp only at ha hu he₁
  subst ha hu hx hz
  cases eq_of_heq he₁
  cases eq_of_heq he₂
  unfold KUnit.comp?
  split
  · rename_i hl
    rw [ite_eq_right]
    intro hc
    have hl' : fl = Vertex.line fa := hl
    subst hl'
    cases hl
    cases hc
  · rfl

/-! ### Bookkeeping for the triple comparison -/

theorem tagScalar_injective : Function.Injective tagScalar := by
  intro s s' h
  have h' := namedTagEmb.injective h
  simpa using h'

theorem tagRow_injective : Function.Injective tagRow := by
  intro s s' h
  have h' := namedTagEmb.injective h
  simpa using h'

theorem tagCol_injective : Function.Injective tagCol := by
  intro s s' h
  have h' := namedTagEmb.injective h
  simpa using h'

theorem ScalarResult.eq_none {u w : Vertex} {e : Option (KUnit m₀ u w)}
    (h : ScalarResult none e) : e = none := by
  rcases h with ⟨_, he⟩ | ⟨_, _, hr, _⟩
  · exact he
  · cases hr

theorem ScalarResult.of_some {σ : ScalarArrowIdx} {u w : Vertex} {e : Option (KUnit m₀ u w)}
    (h : ScalarResult (some (tagScalar σ)) e) :
    ∃ e', e = some e' ∧ σ.src = u ∧ σ.tgt = w ∧ HEq e' (σ.toKUnit m₀) := by
  rcases h with ⟨hr, _⟩ | ⟨s, e', hr, he, hs, ht, hh⟩
  · cases hr
  · cases tagScalar_injective (Option.some.inj hr)
    exact ⟨e', he, hs, ht, hh⟩

theorem ScalarResult.some_of {σ : ScalarArrowIdx} {u w : Vertex} {e : Option (KUnit m₀ u w)}
    (e' : KUnit m₀ u w) (he : e = some e') (hs : σ.src = u) (ht : σ.tgt = w)
    (hh : HEq e' (σ.toKUnit m₀)) : ScalarResult (some (tagScalar σ)) e :=
  Or.inr ⟨σ, e', rfl, he, hs, ht, hh⟩

theorem dd_result_cases (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src) :
    testKResultTag? (.dd s₂ s₁ h) = none ∨
      ∃ σ : ScalarArrowIdx, testKResultTag? (.dd s₂ s₁ h) = some (tagScalar σ) := by
  simp only [testKResultTag?, scalarTag?]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

theorem c_b_result_cases (c : OutFamIdx) (f : InFamIdx) (h : f.a = c.a) :
    testKResultTag? (.c_b c f h) = none ∨
      ∃ σ : ScalarArrowIdx, testKResultTag? (.c_b c f h) = some (tagScalar σ) := by
  simp only [testKResultTag?]
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

end GorensteinSymmetry.Part1
