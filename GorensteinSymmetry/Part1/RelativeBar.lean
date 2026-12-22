module

public import GorensteinSymmetry.Part1.MatrixCategory

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! ## Section 4: Relative bar calculation (`Ext¹ = Ext² = 0` for matrix diagrams) -/

/-- A family of vertex-level `k`-linear maps between two matrix diagrams. -/
abbrev KVertexMap (k : Type u) [Field k] (m : ℕ) (L L' : Vertex → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)] : Type u :=
  ∀ v : Vertex, MatrixSpace m L v →ₗ[k] MatrixSpace m L' v

/-- An arrow-variation on the `K`-arrows between two matrix diagrams. -/
abbrev KVariation (k : Type u) [Field k] (m : ℕ) (L L' : Vertex → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)] : Type u :=
  ∀ (u v : Vertex), level u < level v → KUnit m u v →
    (MatrixSpace m L u →ₗ[k] MatrixSpace m L' v)

/-- A `K`-assignment on all composable pairs of `K`-arrows (including zero products). -/
abbrev KAssignment₂ (k : Type u) [Field k] (m : ℕ) (L L' : Vertex → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)] : Type u :=
  ∀ (u v w : Vertex), level u < level v → level v < level w →
    KUnit m v w → KUnit m u v → (MatrixSpace m L u →ₗ[k] MatrixSpace m L' w)

section KBarTheorems

variable {k : Type u} [Field k] {m : ℕ} {L L' : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]

/-- Evaluation of a `KVariation` on `Option (KUnit m u v)` sending `none` to `0`. -/
def KVariation.eval? (η : KVariation k m L L') {u v : Vertex} (huv : level u < level v) :
    Option (KUnit m u v) → (MatrixSpace m L u →ₗ[k] MatrixSpace m L' v)
  | some e => η u v huv e
  | none => 0

/-- Evaluation of a `KAssignment₂` on `Option (KUnit m v w)` in the left argument. -/
def KAssignment₂.evalL? (Φ : KAssignment₂ k m L L') {u v w : Vertex}
    (huv : level u < level v) (hvw : level v < level w) :
    Option (KUnit m v w) → KUnit m u v → (MatrixSpace m L u →ₗ[k] MatrixSpace m L' w)
  | some e₂, e₁ => Φ u v w huv hvw e₂ e₁
  | none, _ => 0

/-- Evaluation of a `KAssignment₂` on `Option (KUnit m u v)` in the right argument. -/
def KAssignment₂.evalR? (Φ : KAssignment₂ k m L L') {u v w : Vertex}
    (huv : level u < level v) (hvw : level v < level w) :
    KUnit m v w → Option (KUnit m u v) → (MatrixSpace m L u →ₗ[k] MatrixSpace m L' w)
  | e₂, some e₁ => Φ u v w huv hvw e₂ e₁
  | _, none => 0

/-- Coboundary `δ₀ g` of a vertex-map family `g`: `(δ₀ g)(e) = Y(e) ∘ g_u - g_v ∘ X(e)`. -/
def KVertexMap.coboundary (g : KVertexMap k m L L') : KVariation k m L L' :=
  fun u v _huv e ↦
    (matrixUnitMap (k := k) (L := L') e).comp (g u) -
    (g v).comp (matrixUnitMap (k := k) (L := L) e)

/-- Coboundary `δ₁ η` (variation of `K`-products) induced by an arrow-variation `η`:
`(δ₁ η)(e₂, e₁) = Y(e₂) ∘ η(e₁) + η(e₂) ∘ X(e₁) - η(e₂ ∘ e₁)`. -/
def KVariation.coboundary (η : KVariation k m L L') : KAssignment₂ k m L L' :=
  fun u v w huv hvw e₂ e₁ ↦
    (matrixUnitMap (k := k) (L := L') e₂).comp (η u v huv e₁) +
    (η v w hvw e₂).comp (matrixUnitMap (k := k) (L := L) e₁) -
    KVariation.eval? η (lt_trans huv hvw) (e₂.comp? e₁)

/-- A `K`-assignment `Φ` respects associativity on all composable triples `u < v < w < z`. -/
def KAssignment₂.RespectsAssoc (Φ : KAssignment₂ k m L L') : Prop :=
  ∀ {u v w z : Vertex} (huv : level u < level v) (hvw : level v < level w)
    (hwz : level w < level z) (e₃ : KUnit m w z) (e₂ : KUnit m v w) (e₁ : KUnit m u v),
    (matrixUnitMap (k := k) (L := L') e₃).comp (Φ u v w huv hvw e₂ e₁) -
    KAssignment₂.evalL? Φ huv (lt_trans hvw hwz) (e₃.comp? e₂) e₁ +
    KAssignment₂.evalR? Φ (lt_trans huv hvw) hwz e₃ (e₂.comp? e₁) -
    (Φ v w z hvw hwz e₃ e₂).comp (matrixUnitMap (k := k) (L := L) e₁) = 0

/-! ### Dimension shifting at the last vertex

Fix a last vertex `z`. Maps indexed by the arrows `v ⟶ z` form another
matrix diagram on the preceding levels. The given diagram maps into it by
applying the arrows, with a retraction obtained by reading a single entry.
This splits the cocycle equations into those on the shorter diagram and a
residual equation of one lower degree. We use `z = t`, then `z = q`. -/

namespace LastVertex

variable {u v w z : Vertex}

/-- Coefficients for the matrix diagram of maps indexed by arrows into `z`. -/
abbrev Out (m : ℕ) (z : Vertex) (L' : Vertex → Type u) (i : Vertex) :=
  CoordIdx m z i → MatrixSpace m L' z

/-- A family on the arrows to `z` is a vector of this diagram. -/
def pack (f : KUnit m v z → MatrixSpace m L u →ₗ[k] MatrixSpace m L' z) :
    MatrixSpace m L u →ₗ[k] MatrixSpace m (Out m z L') v where
  toFun x i α β := f ⟨i, α, β⟩ x
  map_add' _ _ := by funext i α β; exact map_add _ _ _
  map_smul' _ _ := by funext i α β; exact map_smul _ _ _

/-- Read the component of an arrow in such a family. -/
def read (e : KUnit m v z) :
    MatrixSpace m (Out m z L') v →ₗ[k] MatrixSpace m L' z :=
  { toFun := fun x ↦ x e.label e.srcCoord e.dstCoord
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma ext {f g : MatrixSpace m L u →ₗ[k] MatrixSpace m (Out m z L') v}
    (h : ∀ e : KUnit m v z, (read e).comp f = (read e).comp g) : f = g := by
  apply LinearMap.ext
  intro x
  funext i α β
  exact LinearMap.congr_fun (h ⟨i, α, β⟩) x

lemma read_pack (f : KUnit m v z → MatrixSpace m L u →ₗ[k] MatrixSpace m L' z)
    (e : KUnit m v z) : (read e).comp (pack f) = f e := rfl

/-- The action on these families is precomposition of the indexing arrows. -/
lemma read_comp (e : KUnit m v z) (a : KUnit m u v) :
    (read (k := k) (L' := L') e).comp (matrixUnitMap a) =
      match e.comp? a with
      | some b => read b
      | none => 0 := by
  rcases a with ⟨i, α, β⟩
  rcases e with ⟨j, γ, δ⟩
  apply LinearMap.ext
  intro x
  by_cases hij : i = j
  · subst j
    by_cases h : β = γ <;> simp [KUnit.comp?, read, matrixUnitMap, h]
  · simp [KUnit.comp?, read, matrixUnitMap, hij]

/-- Each label vector embeds by putting it at every possible output coordinate. -/
def incl (m : ℕ) (z : Vertex) (L' : Vertex → Type u)
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)] (i : Vertex) :
    L' i →ₗ[k] Out m z L' i :=
  LinearMap.pi fun β ↦ MatrixSpace.single z i β

def retract (hm : 0 < m) (z : Vertex) (L' : Vertex → Type u)
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)] (i : Vertex) :
    Out m z L' i →ₗ[k] L' i :=
  let β := coordZero hm z i
  { toFun := fun x ↦ x β i β
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma read_incl (e : KUnit m v z) :
    (read (k := k) e).comp ((matrixDiagMap (incl m z L')).toFun v) =
      matrixUnitMap (L := L') e := rfl

lemma retract_incl (hm : 0 < m) (z v : Vertex) :
    ((matrixDiagMap (m := m) (k := k) (retract hm z L')).toFun v).comp
      ((matrixDiagMap (incl m z L')).toFun v) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i α
  exact MatrixSpace.single_apply_same (k := k) z i (coordZero hm z i) (x i α)

/-! Postcomposition by a map of coefficients commutes with both coboundaries. -/
variable {N : Vertex → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]

def post₀ (f : ∀ i, L' i →ₗ[k] N i) (g : KVertexMap k m L L') : KVertexMap k m L N :=
  fun v ↦ ((matrixDiagMap f).toFun v).comp (g v)

def post₁ (f : ∀ i, L' i →ₗ[k] N i) (η : KVariation k m L L') : KVariation k m L N :=
  fun u v huv e ↦ ((matrixDiagMap f).toFun v).comp (η u v huv e)

lemma post₀_diff (f : ∀ i, L' i →ₗ[k] N i) (g : KVertexMap k m L L')
    (h : level u < level v) (e : KUnit m u v) :
    KVertexMap.coboundary (post₀ f g) u v h e =
      ((matrixDiagMap f).toFun v).comp (KVertexMap.coboundary g u v h e) := by
  simp only [post₀, KVertexMap.coboundary, LinearMap.comp_sub, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc (g u), ← LinearMap.comp_assoc (g u), (matrixDiagMap f).comm h]

lemma post₁_diff (f : ∀ i, L' i →ₗ[k] N i) (η : KVariation k m L L')
    (h : level u < level v) (h' : level v < level w) (a : KUnit m v w) (e : KUnit m u v) :
    KVariation.coboundary (post₁ f η) u v w h h' a e =
      ((matrixDiagMap f).toFun w).comp (KVariation.coboundary η u v w h h' a e) := by
  simp only [post₁, KVariation.coboundary, LinearMap.comp_sub, LinearMap.comp_add,
    LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc (η u v h e), ← LinearMap.comp_assoc (η u v h e),
    (matrixDiagMap f).comm h']
  cases a.comp? e <;> simp [KVariation.eval?, post₁]

/-- Sections on the last vertex that are natural below it come from a single
map on that vertex. To see this, use the diagonal blocks determined at `p`. -/
lemma descend (hoz : level .o < level z) (g : KVertexMap k m L (Out m z L'))
    (hg : ∀ u v (huv : level u < level v), level v < level z → ∀ e : KUnit m u v,
      KVertexMap.coboundary g u v huv e = 0) :
    ∃ f : MatrixSpace m L z →ₗ[k] MatrixSpace m L' z,
      ∀ v, level v < level z → ∀ e : KUnit m v z,
        f.comp (matrixUnitMap e) = (read e).comp (g v) := by
  let d := matrixDiagPart (g .p)
  let f : MatrixSpace m L z →ₗ[k] MatrixSpace m L' z :=
    { toFun := fun x ↦ ∑ i, ∑ β, d i (x i β) β
      map_add' := by intros; simp [map_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [map_smul, Finset.smul_sum] }
  refine ⟨f, fun v hv e ↦ ?_⟩
  have h : (matrixDiagMap d).toFun v = g v := by
    apply matrixDiagPart_apply
    intro w hw hpw a
    have hwz : level w < level z := hw.elim (fun h ↦ h.symm ▸ hoz) (fun h ↦ h.symm ▸ hv)
    exact (sub_eq_zero.mp (hg _ _ hpw hwz a)).symm
  rw [← h]
  apply LinearMap.ext
  intro x
  rcases e with ⟨i, α, β⟩
  change (∑ j, ∑ γ, d j (MatrixSpace.single (k := k) z i β (x i α) j γ) γ) =
    d i (x i α) β
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hγ
      simp [MatrixSpace.single_apply_eq_ite, Ne.symm hγ]
    · simp
  · intro j _ hj
    simp [MatrixSpace.single_apply_ne_label _ (Ne.symm hj)]
  · simp

/-- Pack the values of a one-cochain on arrows into `z`. -/
def atLast₁ (z : Vertex) (η : KVariation k m L L') : KVertexMap k m L (Out m z L') :=
  fun v ↦ if h : level v < level z then pack (η v z h) else 0

lemma read_atLast₁ (η : KVariation k m L L') (h : level v < level z) (e : KUnit m v z) :
    (read e).comp (atLast₁ z η v) = η v z h e := by
  rw [atLast₁, dite_eq_left h, read_pack]

lemma diff_atLast₁ (η : KVariation k m L L') (huv : level u < level v)
    (hvz : level v < level z) (a : KUnit m u v)
    (hη : ∀ e, KVariation.coboundary η u v z huv hvz e a = 0) :
    KVertexMap.coboundary (atLast₁ z η) u v huv a =
      ((matrixDiagMap (incl m z L')).toFun v).comp (η u v huv a) := by
  apply ext
  intro e
  rw [KVertexMap.coboundary, LinearMap.comp_sub, ← LinearMap.comp_assoc, read_comp,
    ← LinearMap.comp_assoc (matrixUnitMap a), read_atLast₁ η hvz,
    ← LinearMap.comp_assoc, read_incl]
  have h := hη e
  rw [KVariation.coboundary, sub_eq_zero] at h
  have he : ((match e.comp? a with
      | some b => read (k := k) (L' := L') b
      | none => 0) : MatrixSpace m (Out m z L') u →ₗ[k] MatrixSpace m L' z).comp
      (atLast₁ z η u) = KVariation.eval? η (lt_trans huv hvz) (e.comp? a) := by
    cases e.comp? a
    · exact LinearMap.zero_comp _
    · exact read_atLast₁ η (lt_trans huv hvz) _
  rw [he, ← h, add_sub_cancel_right]

/-- Degree one on an initial segment ending at a single vertex `z`. It suffices
to test the cocycle on pairs whose composite would end at `z`. -/
lemma solve₁ (hm : 0 < m) (hoz : level .o < level z) (η : KVariation k m L L')
    (hη : ∀ {u v} (huv : level u < level v) (hvz : level v < level z) e a,
      KVariation.coboundary η u v z huv hvz e a = 0) :
    ∃ g : KVertexMap k m L L', ∀ u v (huv : level u < level v),
      level v < level z ∨ v = z → ∀ e, KVertexMap.coboundary g u v huv e = η u v huv e := by
  let G := atLast₁ z η
  let g := post₀ (retract hm z L') G
  have hG (u v) (huv : level u < level v) (hvz : level v < level z) (a : KUnit m u v) :
      KVertexMap.coboundary G u v huv a =
        ((matrixDiagMap (incl m z L')).toFun v).comp (η u v huv a) :=
    diff_atLast₁ η huv hvz a (fun e ↦ hη huv hvz e a)
  have hg (u v) (huv : level u < level v) (hvz : level v < level z) (a : KUnit m u v) :
      KVertexMap.coboundary g u v huv a = η u v huv a := by
    rw [post₀_diff, hG u v huv hvz, ← LinearMap.comp_assoc, retract_incl, LinearMap.id_comp]
  obtain ⟨f, hf⟩ := descend hoz (post₀ (incl m z L') g - G) (by
    intro u v huv hvz a
    have h := post₀_diff (incl m z L') g huv a
    rw [hg u v huv hvz, ← hG u v huv hvz] at h
    simp only [KVertexMap.coboundary, Pi.sub_apply, LinearMap.comp_sub, LinearMap.sub_comp]
    rw [sub_sub_sub_comm, sub_eq_zero]
    exact h)
  refine ⟨Function.update g z f, ?_⟩
  intro u v huv hv e
  have huz : u ≠ z := fun h ↦ (ne_of_lt (hv.elim (lt_trans huv) (fun h' ↦ h' ▸ huv))) (congrArg level h)
  rcases hv with hv | rfl
  · simpa only [KVertexMap.coboundary, Function.update_of_ne huz, Function.update_of_ne (ne_of_apply_ne level (ne_of_lt hv))] using hg u v huv hv e
  · have h := hf u huv e
    rw [Pi.sub_apply, LinearMap.comp_sub, post₀, ← LinearMap.comp_assoc, read_incl,
      read_atLast₁ η huv] at h
    rw [KVertexMap.coboundary, Function.update_of_ne huz, Function.update_self, h, sub_sub_cancel]

/-- Pack a two-cochain with last vertex fixed. -/
def atLast₂ (z : Vertex) (Φ : KAssignment₂ k m L L') : KVariation k m L (Out m z L') :=
  fun u v huv a ↦ if hv : level v < level z then pack (fun e ↦ Φ u v z huv hv e a) else 0

lemma read_atLast₂ (Φ : KAssignment₂ k m L L') (huv : level u < level v)
    (hvz : level v < level z) (e : KUnit m v z) (a : KUnit m u v) :
    (read e).comp (atLast₂ z Φ u v huv a) = Φ u v z huv hvz e a := by
  rw [atLast₂, dite_eq_left hvz, read_pack]

/-- The triple identity is exactly the coboundary equation in the larger diagram. -/
lemma diff_atLast₂ (Φ : KAssignment₂ k m L L') (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z) (b : KUnit m v w) (a : KUnit m u v)
    (hΦ : KAssignment₂.RespectsAssoc Φ) :
    KVariation.coboundary (atLast₂ z Φ) u v w huv hvw b a =
      ((matrixDiagMap (incl m z L')).toFun w).comp (Φ u v w huv hvw b a) := by
  apply ext
  intro e
  rw [KVariation.coboundary, LinearMap.comp_sub, LinearMap.comp_add, ← LinearMap.comp_assoc,
    read_comp, ← LinearMap.comp_assoc (matrixUnitMap a), read_atLast₂ Φ hvw hwz,
    ← LinearMap.comp_assoc, read_incl]
  have he : ((match e.comp? b with
      | some c => read (k := k) (L' := L') c
      | none => 0) : MatrixSpace m (Out m z L') v →ₗ[k] MatrixSpace m L' z).comp
        (atLast₂ z Φ u v huv a) =
      KAssignment₂.evalL? Φ huv (lt_trans hvw hwz) (e.comp? b) a := by
    cases e.comp? b
    · exact LinearMap.zero_comp _
    · exact read_atLast₂ Φ huv (lt_trans hvw hwz) _ _
  have ha : (read e).comp (KVariation.eval? (atLast₂ z Φ) (lt_trans huv hvw) (b.comp? a)) =
      KAssignment₂.evalR? Φ (lt_trans huv hvw) hwz e (b.comp? a) := by
    cases b.comp? a
    · exact LinearMap.comp_zero _
    · exact read_atLast₂ Φ _ hwz _ _
  rw [he, ha, ← sub_eq_zero, ← neg_eq_zero]
  convert hΦ huv hvw hwz e b a using 1
  abel

def difference (ξ η : KVariation k m L L') : KVariation k m L L' :=
  fun u v h e ↦ ξ u v h e - η u v h e

lemma diff_difference (ξ η : KVariation k m L L') (huv : level u < level v)
    (hvw : level v < level w) (b : KUnit m v w) (a : KUnit m u v)
    (h : KVariation.coboundary ξ u v w huv hvw b a = KVariation.coboundary η u v w huv hvw b a) :
    KVariation.coboundary (difference ξ η) u v w huv hvw b a = 0 := by
  simp only [KVariation.coboundary, difference, LinearMap.comp_sub, LinearMap.sub_comp]
  rw [sub_add_sub_comm]
  simp only [KVariation.coboundary] at h
  cases hh : b.comp? a <;> simp only [hh, KVariation.eval?, difference] at h ⊢
  · simpa using sub_eq_zero.mpr h
  · rw [sub_sub_sub_comm, sub_eq_zero]
    exact h

/-- Use a vertex map to fill in the missing arrows ending at `z`. -/
def extend (η : KVariation k m L L') (g : KVertexMap k m L (Out m z L')) :
    KVariation k m L L' :=
  fun u ↦ Function.update (η u) z (fun _ e ↦ (read e).comp (g u))

lemma extend_below (η : KVariation k m L L') (g : KVertexMap k m L (Out m z L'))
    (huv : level u < level v) (hvw : level v < level w) (hw : level w < level z)
    (b : KUnit m v w) (a : KUnit m u v) :
    KVariation.coboundary (extend η g) u v w huv hvw b a =
      KVariation.coboundary η u v w huv hvw b a := by
  have hvz := ne_of_apply_ne level (ne_of_lt (lt_trans hvw hw))
  have hwz := ne_of_apply_ne level (ne_of_lt hw)
  unfold KVariation.coboundary
  cases b.comp? a <;> simp only [KVariation.eval?, extend, Function.update_of_ne hvz,
    Function.update_of_ne hwz]

lemma extend_last (Φ : KAssignment₂ k m L L') (η : KVariation k m L L')
    (g : KVertexMap k m L (Out m z L')) (huv : level u < level v) (hvz : level v < level z)
    (e : KUnit m v z) (a : KUnit m u v) (hg : KVertexMap.coboundary g u v huv a =
      (difference (post₁ (incl m z L') η) (atLast₂ z Φ)) u v huv a) :
    KVariation.coboundary (extend η g) u v z huv hvz e a = Φ u v z huv hvz e a := by
  have h := congrArg ((read e).comp) hg
  simp only [KVertexMap.coboundary, difference, post₁, LinearMap.comp_sub] at h
  rw [← LinearMap.comp_assoc, read_comp, ← LinearMap.comp_assoc (η u v huv a), read_incl,
    read_atLast₂ Φ huv hvz] at h
  have hv := ne_of_apply_ne level (ne_of_lt hvz)
  rw [KVariation.coboundary]
  cases hh : e.comp? a <;> simp only [hh, KVariation.eval?, extend, Function.update_of_ne hv,
    Function.update_self, LinearMap.zero_comp, LinearMap.comp_assoc] at h ⊢
  all_goals
    calc
      _ = (matrixUnitMap (k := k) e).comp (η u v huv a) -
            ((matrixUnitMap (k := k) e).comp (η u v huv a) - Φ u v z huv hvz e a) := by rw [← h]; abel
      _ = _ := sub_sub_cancel _ _

end LastVertex

open LastVertex

/-- **Relative bar vanishing in degree 1 (`Ext¹_K = 0`)**: every 1-cocycle `η` on `K`-arrows
between matrix diagrams is the coboundary `δ₀ g` of a family of vertex maps `g`. -/
theorem exists_vertexMap_of_K_cocycle₁ (hm : 0 < m)
    (η : KVariation k m L L')
    (hη : ∀ {u v w : Vertex} (huv : level u < level v) (hvw : level v < level w)
      (e₂ : KUnit m v w) (e₁ : KUnit m u v), KVariation.coboundary η u v w huv hvw e₂ e₁ = 0) :
    ∃ g : KVertexMap k m L L', KVertexMap.coboundary g = η := by
  obtain ⟨g, hg⟩ := solve₁ hm (by decide : level .o < level .t) η
    (fun h h' e a ↦ hη h h' e a)
  refine ⟨g, ?_⟩
  funext u v huv e
  exact hg u v huv ((em (v = .t)).symm.imp_left Vertex.level_lt_t_iff.mpr) e

/-- **Relative bar vanishing in degree 2 (`Ext²_K = 0`)**: every `K`-product assignment `Φ`
between matrix diagrams respecting associativity on triples is killed by an arrow variation `η`. -/
theorem exists_variation_of_K_assignment (hm : 0 < m)
    (Φ : KAssignment₂ k m L L') (hΦ : KAssignment₂.RespectsAssoc Φ) :
    ∃ η : KVariation k m L L', KVariation.coboundary η = Φ := by
  let Γ := atLast₂ .t Φ
  let η := post₁ (retract hm .t L') Γ
  have hh (u v w) (huv : level u < level v) (hvw : level v < level w)
      (hw : level w < level .t) (b : KUnit m v w) (a : KUnit m u v) :
      KVariation.coboundary η u v w huv hvw b a = Φ u v w huv hvw b a := by
    rw [post₁_diff, diff_atLast₂ Φ huv hvw hw b a hΦ, ← LinearMap.comp_assoc, retract_incl,
      LinearMap.id_comp]
  -- The discrepancy between Γ and its diagonal projection is a one-cocycle below t.
  let ξ := difference (post₁ (incl m .t L') η) Γ
  obtain ⟨g, hg⟩ := solve₁ hm (by decide : level .o < level .q) ξ (by
    intro u v huv hvq b a
    have hqt : level .q < level .t := by decide
    apply diff_difference
    rw [post₁_diff, hh u v .q huv hvq hqt, diff_atLast₂ Φ huv hvq hqt b a hΦ])
  refine ⟨extend η g, ?_⟩
  funext u v w huv hvw e a
  by_cases hw : w = .t
  · subst w
    apply extend_last Φ η g huv hvw e a
    have hv : level v < level .q ∨ v = .q := by
      cases v <;> simp [Vertex.level] at hvw ⊢
    exact hg u v huv hv a
  · have ht := Vertex.level_lt_t_iff.mpr hw
    rw [extend_below η g huv hvw ht, hh u v w huv hvw ht]

end KBarTheorems

end GorensteinSymmetry.Part1
