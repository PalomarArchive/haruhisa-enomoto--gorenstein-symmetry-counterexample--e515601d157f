module

public import GorensteinSymmetry.Part23.GradedPaths

/-! # Right ideals of the degree-zero path algebra

Let `A₀` be the degree-zero part of a free graded path algebra. Its degree-zero
arrows are directed, so `A₀` is a finite-dimensional path algebra of an acyclic
quiver. Every right `A₀`-submodule of a finite sum of the modules `e_v A₀` has a
basis of elements `x_j = x_j e_{w_j}`: each element is uniquely a sum
`∑ x_j a_j` with `a_j ∈ e_{w_j} A₀`. The proof splits off the first letter of
a path. This is the hereditary property of `A₀` in the form used below.
-/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

universe u

namespace PathAlg

variable {k : Type u} [Field k] {Q : FreeGradedQuiver}

/-! ### Removing the first letter -/

/-- Remove a prescribed first letter from a path word. -/
def stripWord (g : Q.G) : PathWord Q → PathAlg k Q
  | ⟨_, _, .nil _⟩ => 0
  | ⟨_, _, .cons g' p⟩ => if g' = g then ofPath p else 0

/-- Remove a prescribed first letter from every path. -/
def strip (g : Q.G) : PathAlg k Q →ₗ[k] PathAlg k Q := liftWord (stripWord g)

lemma strip_ofPath_nil (g : Q.G) (v : Q.V) : strip (k := k) g (ofPath (.nil v)) = 0 := by
  simp [strip, ofPath, stripWord]

lemma strip_ofPath_cons (g g' : Q.G) {w : Q.V} (p : GPath Q (Q.tgt g') w) :
    strip (k := k) g (ofPath (.cons g' p)) = if g' = g then ofPath p else 0 := by
  simp [strip, ofPath, stripWord]

lemma strip_e (g : Q.G) (v : Q.V) : strip (k := k) g (e v) = 0 :=
  strip_ofPath_nil g v

lemma ofWord_eq_ofPath (w : PathWord Q) : ofWord (k := k) w = ofPath w.path := rfl

lemma pathWord_ne_of_length {w₁ w₂ : PathWord Q} (h : w₁.path.length ≠ w₂.path.length) :
    w₁ ≠ w₂ := fun he ↦ h (by rw [he])

lemma coeff_ofWord (w w' : PathWord Q) :
    (ofWord (k := k) w).coeff w' = if w = w' then 1 else 0 := by
  by_cases h : w = w'
  · subst h; simp [ofWord]
  · rw [ite_eq_right h]; exact coeff_single_of_ne h 1

/-- Every element is its vertex part plus its parts beginning with a letter. -/
lemma eq_vertex_add_strip (x : PathAlg k Q) :
    x = ∑ v : Q.V, x.coeff (PathWord.nilWord v) • e v + ∑ g : Q.G, gen g * strip g x := by
  refine induction_linear (P := fun x ↦
    x = ∑ v : Q.V, x.coeff (PathWord.nilWord v) • e v + ∑ g : Q.G, gen g * strip g x) x
    (by simp) (fun a b ha hb ↦ ?_) fun w c ↦ ?_
  · conv_lhs => rw [ha, hb]
    simp only [coeff_add, add_smul, Finset.sum_add_distrib, map_add, mul_add]
    abel
  · rw [single_eq_smul_ofWord]
    simp only [coeff_smul, map_smul, mul_smul_comm, ← smul_smul, ← Finset.smul_sum, ← smul_add]
    congr 1
    rcases w with ⟨u, w, p⟩
    cases p with
    | nil =>
      have h1 : ∀ v' : Q.V, (ofWord (k := k) ⟨u, u, .nil u⟩).coeff (PathWord.nilWord v') =
          if u = v' then 1 else 0 := fun v' ↦ by
        rw [coeff_ofWord]
        by_cases h : u = v'
        · subst h; simp [PathWord.nilWord]
        · rw [ite_eq_right h, ite_eq_right]
          intro he
          exact h (congrArg PathWord.src he)
      simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change ofPath (GPath.nil u) = e u + ∑ x, gen x * strip x (ofPath (GPath.nil u))
      simp only [strip_ofPath_nil, mul_zero, Finset.sum_const_zero, add_zero]
      rfl
    | cons g' q =>
      have h1 : ∀ v' : Q.V,
          (ofWord (k := k) ⟨Q.src g', w, .cons g' q⟩).coeff (PathWord.nilWord v') = 0 :=
        fun v' ↦ by
          rw [coeff_ofWord, ite_eq_right]
          exact pathWord_ne_of_length (by simp [PathWord.nilWord, GPath.length])
      simp only [h1, zero_smul, Finset.sum_const_zero, zero_add]
      rw [ofWord_eq_ofPath]
      simp only [strip_ofPath_cons, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), gen_mul_ofPath]

lemma strip_gen_mul (g g' : Q.G) (y : PathAlg k Q) :
    strip g (gen (k := k) g' * y) = if g' = g then e (Q.tgt g) * y else 0 := by
  refine induction_linear (P := fun y ↦
    strip g (gen (k := k) g' * y) = if g' = g then e (Q.tgt g) * y else 0) y
    (by simp) (fun a b ha hb ↦ ?_) fun w c ↦ ?_
  · rw [mul_add, map_add, ha, hb]
    split_ifs <;> simp [mul_add]
  · rw [single_eq_smul_ofWord, mul_smul_comm, map_smul, mul_smul_comm]
    rcases w with ⟨u, w, p⟩
    by_cases hu : Q.tgt g' = u
    · subst hu
      rw [ofWord_eq_ofPath, gen_mul_ofPath, strip_ofPath_cons]
      by_cases hg : g' = g
      · subst hg
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact (congrArg _ (e_mul_of_mem_corner (ofPath_mem_corner p))).symm
      · simp [hg]
    · have h0 : gen (k := k) g' * ofWord ⟨u, w, p⟩ = 0 :=
        ofWord_mul_ofWord_of_ne (w₁ := PathWord.genWord g') (by simpa [PathWord.genWord] using hu)
      rw [h0, map_zero, smul_zero]
      by_cases hg : g' = g
      · subst hg
        rw [ite_eq_left rfl, e_mul_ofWord, ite_eq_right (by simpa using hu), smul_zero]
      · simp [hg]

lemma coeff_nil_gen_mul (g : Q.G) (y : PathAlg k Q) (v : Q.V) :
    (gen (k := k) g * y).coeff (PathWord.nilWord v) = 0 := by
  refine induction_linear (P := fun y ↦ (gen (k := k) g * y).coeff (PathWord.nilWord v) = 0) y
    (by simp) (fun a b ha hb ↦ by rw [mul_add, coeff_add, ha, hb, add_zero]) fun w c ↦ ?_
  rw [single_eq_smul_ofWord, mul_smul_comm, coeff_smul]
  rcases w with ⟨u, w, p⟩
  by_cases hu : Q.tgt g = u
  · subst hu
    rw [ofWord_eq_ofPath, gen_mul_ofPath, ofPath, coeff_ofWord, ite_eq_right, mul_zero]
    exact pathWord_ne_of_length (by simp [PathWord.nilWord, GPath.length])
  · have h0 : gen (k := k) g * ofWord ⟨u, w, p⟩ = 0 :=
      ofWord_mul_ofWord_of_ne (w₁ := PathWord.genWord g) (by simpa [PathWord.genWord] using hu)
    rw [h0, coeff_zero, mul_zero]

lemma strip_ofWord_mem_grading (g : Q.G) (w : PathWord Q) :
    strip (k := k) g (ofWord w) ∈ grading (w.path.deg - Q.deg g) := by
  rcases w with ⟨u, w, p⟩
  cases p with
  | nil v => rw [ofWord_eq_ofPath, strip_ofPath_nil]; exact Submodule.zero_mem _
  | cons g' q =>
    rw [ofWord_eq_ofPath, strip_ofPath_cons]
    by_cases hg : g' = g
    · subst hg
      rw [ite_eq_left rfl]
      have h := ofPath_mem_grading (k := k) q
      simpa using h
    · rw [ite_eq_right hg]; exact Submodule.zero_mem _

lemma strip_mem_grading (g : Q.G) {n : ℤ} {x : PathAlg k Q} (hx : x ∈ grading n) :
    strip g x ∈ grading (n - Q.deg g) := by
  rw [← sum_coeff_smul_ofWord x, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h := hx w (Finsupp.mem_support_iff.mp hw)
  rw [← h]
  exact strip_ofWord_mem_grading g w

lemma strip_eq_zero_of_deg_ne (g : Q.G) (hg : Q.deg g ≠ 0) {x : PathAlg k Q}
    (hx : x ∈ grading 0) : strip g x = 0 := by
  have h := strip_mem_grading g hx
  have hpos : 0 < 0 - Q.deg g := by have := Q.deg_nonpos g; omega
  rw [grading_eq_bot_of_pos hpos] at h
  exact h

lemma e_tgt_mul_strip (g : Q.G) (x : PathAlg k Q) :
    e (Q.tgt g) * strip (k := k) g x = strip g x := by
  rw [← sum_coeff_smul_ofWord x, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, mul_smul_comm]
  congr 1
  rcases w with ⟨u, w, p⟩
  cases p with
  | nil v => rw [ofWord_eq_ofPath, strip_ofPath_nil, mul_zero]
  | cons g' q =>
    rw [ofWord_eq_ofPath, strip_ofPath_cons]
    by_cases hg : g' = g
    · subst hg
      rw [ite_eq_left rfl]
      exact e_mul_of_mem_corner (ofPath_mem_corner q)
    · rw [ite_eq_right hg, mul_zero]

lemma strip_e_mul (g : Q.G) (v : Q.V) (x : PathAlg k Q) :
    strip (k := k) g (e v * x) = if Q.src g = v then strip g x else 0 := by
  have key : ∀ w : PathWord Q, strip (k := k) g (e v * ofWord w) =
      if Q.src g = v then strip g (ofWord w) else 0 := by
    rintro ⟨u, w, p⟩
    rw [e_mul_ofWord]
    cases p with
    | nil =>
      simp only [ofWord_eq_ofPath]
      split_ifs <;> simp [strip_ofPath_nil]
    | cons g' q =>
      simp only [ofWord_eq_ofPath]
      by_cases hv : v = Q.src g'
      · subst hv
        rw [ite_eq_left rfl, strip_ofPath_cons]
        by_cases hg : g' = g
        · subst hg; simp
        · simp [hg]
      · rw [ite_eq_right hv, map_zero, strip_ofPath_cons]
        by_cases hg : g' = g
        · subst hg; rw [ite_eq_right (Ne.symm hv)]
        · simp [hg]
  rw [← sum_coeff_smul_ofWord x, Finset.mul_sum, map_sum, map_sum]
  simp only [mul_smul_comm, map_smul, key, smul_ite, smul_zero]
  split_ifs <;> simp

/-- Removing the first letter commutes with right multiplication away from the
vertex part. -/
lemma strip_mul_of_vertex_free (g : Q.G) {x : PathAlg k Q}
    (hx : ∀ v : Q.V, x.coeff (PathWord.nilWord v) = 0) (a : PathAlg k Q) :
    strip g (x * a) = strip g x * a := by
  have hdec := eq_vertex_add_strip x
  simp only [hx, zero_smul, Finset.sum_const_zero, zero_add] at hdec
  conv_lhs => rw [hdec, Finset.sum_mul]
  simp only [map_sum, mul_assoc, strip_gen_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, e_tgt_mul_strip]

lemma coeff_mul_e (z : PathAlg k Q) (v : Q.V) (w : PathWord Q) :
    (z * e v).coeff w = if w.tgt = v then z.coeff w else 0 := by
  refine induction_linear (P := fun z ↦ (z * e v).coeff w = if w.tgt = v then z.coeff w else 0) z
    (by simp) (fun a b ha hb ↦ ?_) fun w' c ↦ ?_
  · rw [add_mul, coeff_add, ha, hb]; split_ifs <;> simp
  · rw [single_eq_smul_ofWord, smul_mul_assoc, coeff_smul, coeff_smul, ofWord_mul_e]
    by_cases h : w' = w
    · subst h; split_ifs <;> simp
    · have h1 : (ofWord (k := k) w').coeff w = 0 := by rw [coeff_ofWord, ite_eq_right h]
      split_ifs <;> simp [h1]

lemma coeff_e_mul (z : PathAlg k Q) (v : Q.V) (w : PathWord Q) :
    (e v * z).coeff w = if w.src = v then z.coeff w else 0 := by
  refine induction_linear (P := fun z ↦ (e v * z).coeff w = if w.src = v then z.coeff w else 0) z
    (by simp) (fun a b ha hb ↦ ?_) fun w' c ↦ ?_
  · rw [mul_add, coeff_add, ha, hb]; split_ifs <;> simp
  · rw [single_eq_smul_ofWord, mul_smul_comm, coeff_smul, coeff_smul, e_mul_ofWord]
    by_cases h : w' = w
    · subst h; split_ifs with h1 h2 h2 <;> simp_all
    · have h1 : (ofWord (k := k) w').coeff w = 0 := by rw [coeff_ofWord, ite_eq_right h]
      split_ifs <;> simp [h1]

lemma coeff_sum {α : Type*} (s : Finset α) (f : α → PathAlg k Q) (w : PathWord Q) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w :=
  Finsupp.finsetSum_apply _ _ _

lemma e_ne_zero (v : Q.V) : e (k := k) v ≠ 0 := fun h ↦ by
  have := congrArg (fun x : PathAlg k Q ↦ x.coeff (PathWord.nilWord v)) h
  simp [e, ofWord] at this

lemma gen_mem_corner (g : Q.G) : gen (k := k) g ∈ corner (Q.src g) (Q.tgt g) :=
  ofPath_mem_corner (GPath.single g)

/-! ### Degree-zero paths at one vertex -/

lemma GPath.ord_le_of_deg_zero {u w : Q.V} (p : GPath Q u w) (hp : p.deg = 0) :
    Q.ord u ≤ Q.ord w ∧ (Q.ord u = Q.ord w → p.length = 0) := by
  induction p with
  | nil v => exact ⟨le_rfl, fun _ ↦ rfl⟩
  | cons g p ih =>
    simp only [GPath.deg_cons] at hp
    have hg := Q.deg_nonpos g
    have hp' := p.deg_nonpos
    have hg0 : Q.deg g = 0 := by omega
    have hlt := Q.directed_zero g hg0
    obtain ⟨h1, _⟩ := ih (by omega)
    exact ⟨by omega, fun h ↦ by omega⟩

lemma word_eq_nilWord {w : PathWord Q} (hdeg : w.path.deg = 0) (hst : w.src = w.tgt) :
    w = PathWord.nilWord w.src := by
  rcases w with ⟨u, w, p⟩
  have hlen := (GPath.ord_le_of_deg_zero p hdeg).2 (by simp only at hst; rw [hst])
  cases p with
  | nil v => rfl
  | cons g q => simp [GPath.length] at hlen

/-- A degree-zero element of the corner at one vertex is a scalar multiple of
its idempotent. -/
lemma eq_smul_e_of_corner {x : PathAlg k Q} {v : Q.V} (hx : x ∈ grading 0)
    (hc : e v * x * e v = x) : x = x.coeff (PathWord.nilWord v) • e v := by
  classical
  have hsum : e v * x * e v = ∑ w ∈ x.toFinsupp.support,
      x.coeff w • (if w = PathWord.nilWord v then ofWord (k := k) w else 0) := by
    conv_lhs => rw [← sum_coeff_smul_ofWord x]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, e_mul_ofWord]
    congr 1
    have hdeg := hx w (Finsupp.mem_support_iff.mp hw)
    by_cases hs : v = w.src
    · rw [ite_eq_left hs, ofWord_mul_e]
      by_cases ht : w.tgt = v
      · rw [ite_eq_left ht, ite_eq_left]
        rw [word_eq_nilWord hdeg (hs.symm.trans ht.symm), ← hs]
      · rw [ite_eq_right ht, ite_eq_right]
        rintro rfl
        exact ht rfl
    · rw [ite_eq_right hs, zero_mul, ite_eq_right]
      rintro rfl
      exact hs rfl
  rw [hc] at hsum
  conv_lhs => rw [hsum]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · have h0 : x.coeff (PathWord.nilWord v) = 0 := not_not.mp h
    rw [h0, zero_smul]

/-! ### Right submodules of sums of `e_v A₀` -/

variable {ι : Type}

/-- The finite sum of the right modules `e_{v i} A₀`. -/
def freeRight (v : ι → Q.V) : Submodule k (ι → PathAlg k Q) where
  carrier := {x | ∀ i, x i ∈ grading 0 ∧ e (v i) * x i = x i}
  add_mem' {x y} hx hy i := ⟨Submodule.add_mem _ (hx i).1 (hy i).1, by
    rw [Pi.add_apply, mul_add, (hx i).2, (hy i).2]⟩
  zero_mem' i := ⟨Submodule.zero_mem _, mul_zero _⟩
  smul_mem' c x hx i := ⟨Submodule.smul_mem _ c (hx i).1, by
    rw [Pi.smul_apply, mul_smul_comm, (hx i).2]⟩

/-- Closure under right multiplication by degree-zero elements. -/
def RightClosed (N : Submodule k (ι → PathAlg k Q)) : Prop :=
  ∀ x ∈ N, ∀ a ∈ grading (k := k) (Q := Q) 0, (fun i ↦ x i * a) ∈ N

lemma freeRight_rightClosed (v : ι → Q.V) : RightClosed (freeRight (k := k) v) := by
  intro x hx a ha i
  refine ⟨?_, by rw [← mul_assoc, (hx i).2]⟩
  have := SetLike.mul_mem_graded (hx i).1 ha
  rwa [add_zero] at this

/-- A basis of a right submodule by elements `x_j = x_j e_{w_j}`. -/
structure RightBasis (N : Submodule k (ι → PathAlg k Q)) where
  J : Type
  fintypeJ : Fintype J
  w : J → Q.V
  x : J → ι → PathAlg k Q
  mem : ∀ j, x j ∈ N
  mul_e : ∀ j i, x j i * e (w j) = x j i
  span : ∀ n ∈ N, ∃ a : J → PathAlg k Q, (∀ j, a j ∈ grading 0 ∧ e (w j) * a j = a j) ∧
    n = ∑ j, fun i ↦ x j i * a j
  indep : ∀ a : J → PathAlg k Q, (∀ j, a j ∈ grading 0 ∧ e (w j) * a j = a j) →
    (∑ j, fun i ↦ x j i * a j) = 0 → ∀ j, a j = 0

attribute [instance] RightBasis.fintypeJ

instance freeRight_finiteDimensional [Fintype ι] (v : ι → Q.V) : FiniteDimensional k (freeRight (k := k) v) := by
  let f : freeRight (k := k) v →ₗ[k] (ι → grading (k := k) (Q := Q) 0) :=
    { toFun := fun x i ↦ ⟨x.1 i, (x.2 i).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective f fun x y h ↦ Subtype.ext (funext fun i ↦ ?_)
  exact congrArg Subtype.val (congrFun h i)

lemma finrank_lt_of_embedding [Fintype ι] {ι' : Type} [Fintype ι'] (v : ι → Q.V)
    (v' : ι' → Q.V) (f : (ι' → PathAlg k Q) →ₗ[k] (ι → PathAlg k Q))
    (hf : ∀ y ∈ freeRight (k := k) v', f y ∈ freeRight v)
    (hinj : ∀ y ∈ freeRight (k := k) v', f y = 0 → y = 0)
    (z : ι → PathAlg k Q) (hz : z ∈ freeRight (k := k) v)
    (hnot : ∀ y ∈ freeRight (k := k) v', f y ≠ z) :
    Module.finrank k (freeRight (k := k) v') < Module.finrank k (freeRight (k := k) v) := by
  let F : freeRight (k := k) v' →ₗ[k] freeRight (k := k) v :=
    { toFun := fun y ↦ ⟨f y.1, hf y.1 y.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add f a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul f c a.1) }
  have hFinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact Subtype.ext (hinj y.1 y.2 (congrArg Subtype.val hy))
  have hlt : LinearMap.range F < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : (⟨z, hz⟩ : freeRight (k := k) v) ∈ LinearMap.range F := htop ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := this
    exact hnot y.1 y.2 (congrArg Subtype.val hy)
  rw [← LinearMap.finrank_range_of_inj hFinj]
  exact Submodule.finrank_lt hlt.ne

/-- Every right-closed submodule of a finite sum of the modules `e_v A₀` has a
right basis. The proof is by induction on the dimension of the ambient sum. -/
theorem nonempty_rightBasis : ∀ (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Q.V),
    Module.finrank k (freeRight (k := k) v) = n →
    ∀ N : Submodule k (ι → PathAlg k Q), N ≤ freeRight v → RightClosed N →
      Nonempty (RightBasis N) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ v hn N hNF hNR
  classical
  by_cases hbot : N = ⊥
  · subst hbot
    refine ⟨{
      J := Empty
      fintypeJ := inferInstance
      w := fun j ↦ j.elim
      x := fun j ↦ j.elim
      mem := fun j ↦ j.elim
      mul_e := fun j ↦ j.elim
      span := ?_
      indep := fun _ _ _ j ↦ j.elim }⟩
    intro m hm
    rw [Submodule.mem_bot] at hm
    exact ⟨Empty.elim, fun j ↦ j.elim, by rw [hm]; simp⟩
  by_cases htop : ∃ m ∈ N, ∃ i₀, (m i₀).coeff (PathWord.nilWord (v i₀)) ≠ 0
  · obtain ⟨m, hm, i₀, hc⟩ := htop
    set c := (m i₀).coeff (PathWord.nilWord (v i₀)) with hc_def
    let x₀ : ι → PathAlg k Q := fun i ↦ m i * (c⁻¹ • e (v i₀))
    have hx₀N : x₀ ∈ N := hNR m hm _ (Submodule.smul_mem _ _ (e_mem_grading_zero _))
    have hx₀i₀ : x₀ i₀ = e (v i₀) := by
      have hy0 : m i₀ * e (v i₀) ∈ grading (k := k) (Q := Q) 0 := by
        have := SetLike.mul_mem_graded (hNF hm i₀).1 (e_mem_grading_zero (k := k) (v i₀))
        rwa [add_zero] at this
      have hy := eq_smul_e_of_corner hy0
        (by rw [← mul_assoc, (hNF hm i₀).2, mul_assoc, e_mul_e, ite_eq_left rfl])
      have hcoef : (m i₀ * e (v i₀)).coeff (PathWord.nilWord (v i₀)) = c := by
        rw [coeff_mul_e]; exact ite_eq_left rfl
      rw [hcoef] at hy
      change m i₀ * (c⁻¹ • e (v i₀)) = e (v i₀)
      rw [mul_smul_comm, hy, smul_smul, inv_mul_cancel₀ hc, one_smul]
    let ι' := {i // i ≠ i₀}
    let v' : ι' → Q.V := fun i ↦ v i.1
    let ext0 : (ι' → PathAlg k Q) →ₗ[k] (ι → PathAlg k Q) :=
      { toFun := fun y i ↦ if h : i = i₀ then 0 else y ⟨i, h⟩
        map_add' := fun a b ↦ funext fun i ↦ by
          by_cases h : i = i₀ <;> simp [h]
        map_smul' := fun c a ↦ funext fun i ↦ by
          by_cases h : i = i₀ <;> simp [h] }
    have hext0_ne : ∀ y i (h : i ≠ i₀), ext0 y i = y ⟨i, h⟩ := fun y i h ↦ by
      simp [ext0, h]
    have hext0_eq : ∀ y, ext0 y i₀ = 0 := fun y ↦ by simp [ext0]
    have hext0_mul : ∀ y (a : PathAlg k Q), ext0 (fun i ↦ y i * a) = fun i ↦ ext0 y i * a :=
      fun y a ↦ funext fun i ↦ by by_cases h : i = i₀ <;> simp [ext0, h]
    let N' := N.comap ext0
    have hN'F : N' ≤ freeRight v' := fun y hy ⟨i, h⟩ ↦ by
      have := hNF hy i
      rwa [hext0_ne y i h] at this
    have hN'R : RightClosed N' := fun y hy a ha ↦ by
      change ext0 _ ∈ N
      rw [hext0_mul]
      exact hNR _ hy a ha
    have hlt : Module.finrank k (freeRight (k := k) v') < n := by
      rw [← hn]
      refine finrank_lt_of_embedding v v' ext0 ?_ ?_ (fun i ↦ if i = i₀ then e (v i₀) else 0) ?_ ?_
      · intro y hy i
        by_cases h : i = i₀
        · subst h; rw [hext0_eq]; exact ⟨Submodule.zero_mem _, mul_zero _⟩
        · rw [hext0_ne y i h]; exact hy ⟨i, h⟩
      · intro y _ hy
        funext ⟨i, h⟩
        have := congrFun hy i
        rwa [hext0_ne y i h] at this
      · intro i
        by_cases h : i = i₀
        · subst h; simp only [↓reduceIte]
          exact ⟨e_mem_grading_zero _, by rw [e_mul_e, ite_eq_left rfl]⟩
        · simp only [h, ↓reduceIte]; exact ⟨Submodule.zero_mem _, mul_zero _⟩
      · intro y _ hy
        have := congrFun hy i₀
        rw [hext0_eq, ite_eq_left rfl] at this
        exact e_ne_zero _ this.symm
    obtain ⟨B'⟩ := ih _ hlt v' rfl N' hN'F hN'R
    refine ⟨{
      J := Option B'.J
      fintypeJ := inferInstance
      w := fun j ↦ j.elim (v i₀) B'.w
      x := fun j ↦ j.elim x₀ (fun j' ↦ ext0 (B'.x j'))
      mem := ?_
      mul_e := ?_
      span := ?_
      indep := ?_ }⟩
    · rintro (_ | j)
      · exact hx₀N
      · exact B'.mem j
    · rintro (_ | j) i
      · change m i * (c⁻¹ • e (v i₀)) * e (v i₀) = m i * (c⁻¹ • e (v i₀))
        rw [mul_assoc, smul_mul_assoc, e_mul_e, ite_eq_left rfl]
      · change ext0 (B'.x j) i * e (B'.w j) = ext0 (B'.x j) i
        by_cases h : i = i₀
        · subst h; rw [hext0_eq, zero_mul]
        · rw [hext0_ne _ i h]; exact B'.mul_e j ⟨i, h⟩
    · intro z hz
      let a₀ := z i₀
      let z' : ι → PathAlg k Q := z - fun i ↦ x₀ i * a₀
      have hz' : z' ∈ N := Submodule.sub_mem _ hz (hNR x₀ hx₀N a₀ (hNF hz i₀).1)
      have hz'i₀ : z' i₀ = 0 := by
        change z i₀ - x₀ i₀ * z i₀ = 0
        rw [hx₀i₀, (hNF hz i₀).2, sub_self]
      have hz'ext : ext0 (fun i ↦ z' i.1) = z' := funext fun i ↦ by
        by_cases h : i = i₀
        · subst h; rw [hext0_eq, hz'i₀]
        · rw [hext0_ne _ i h]
      have hres : (fun i : ι' ↦ z' i.1) ∈ N' := by
        change ext0 _ ∈ N
        rw [hz'ext]; exact hz'
      obtain ⟨a', ha', hsum⟩ := B'.span _ hres
      refine ⟨fun j ↦ j.elim a₀ a', ?_, ?_⟩
      · rintro (_ | j)
        · exact hNF hz i₀
        · exact ha' j
      · funext i
        simp only [Finset.sum_apply, Fintype.sum_option, Option.elim]
        by_cases h : i = i₀
        · subst h
          simp only [hext0_eq, zero_mul, Finset.sum_const_zero, add_zero, hx₀i₀]
          exact ((hNF hz i).2).symm
        · simp only [hext0_ne _ i h]
          have := congrFun hsum ⟨i, h⟩
          simp only [Finset.sum_apply] at this
          rw [← this]
          change z i = x₀ i * a₀ + (z i - x₀ i * a₀)
          abel
    · intro a ha hsum
      have h0 : a none = 0 := by
        have := congrFun hsum i₀
        simp only [Finset.sum_apply, Fintype.sum_option, Option.elim, hext0_eq, zero_mul,
          Finset.sum_const_zero, add_zero, hx₀i₀, Pi.zero_apply] at this
        have h2 : e (v i₀) * a none = a none := (ha none).2
        rwa [h2] at this
      have hrest := B'.indep (fun j ↦ a (some j)) (fun j ↦ ha (some j)) (by
        funext ⟨i, h⟩
        have := congrFun hsum i
        simp only [Finset.sum_apply, Fintype.sum_option, Option.elim, h0, mul_zero, zero_add,
          hext0_ne _ i h, Pi.zero_apply] at this
        simpa only [Finset.sum_apply, Pi.zero_apply] using this)
      rintro (_ | j)
      · exact h0
      · exact hrest j
  · push Not at htop
    have hvf : ∀ m ∈ N, ∀ i, ∀ u : Q.V, (m i).coeff (PathWord.nilWord u) = 0 := by
      intro m hm i u
      have h := coeff_e_mul (m i) (v i) (PathWord.nilWord u)
      rw [(hNF hm i).2] at h
      rw [h]
      by_cases hu : u = v i
      · subst hu; exact (ite_eq_left rfl).trans (htop m hm i)
      · exact ite_eq_right hu
    let S : ι → Type := fun i ↦ {g : Q.G // Q.src g = v i ∧ Q.deg g = 0}
    let ι'' := Σ i : ι, S i
    let v'' : ι'' → Q.V := fun p ↦ Q.tgt p.2.1
    let σ : (ι → PathAlg k Q) →ₗ[k] (ι'' → PathAlg k Q) :=
      { toFun := fun x p ↦ strip p.2.1 (x p.1)
        map_add' := fun a b ↦ funext fun p ↦ map_add (strip p.2.1) (a p.1) (b p.1)
        map_smul' := fun c a ↦ funext fun p ↦ map_smul (strip p.2.1) c (a p.1) }
    let τ : (ι'' → PathAlg k Q) →ₗ[k] (ι → PathAlg k Q) :=
      { toFun := fun y i ↦ ∑ g : S i, gen g.1 * y ⟨i, g⟩
        map_add' := fun a b ↦ funext fun i ↦ by
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ funext fun i ↦ by
          simp [Finset.smul_sum] }
    have hτσ : ∀ z ∈ N, τ (σ z) = z := fun z hz ↦ funext fun i ↦ by
      change ∑ g : S i, gen g.1 * strip g.1 (z i) = z i
      have hdec := eq_vertex_add_strip (z i)
      simp only [hvf z hz i, zero_smul, Finset.sum_const_zero, zero_add] at hdec
      conv_rhs => rw [hdec]
      rw [← Finset.sum_subtype (Finset.univ.filter fun g ↦ Q.src g = v i ∧ Q.deg g = 0)
        (by simp) (fun g ↦ gen (k := k) g * strip g (z i))]
      refine Finset.sum_filter_of_ne fun g _ hne ↦ ?_
      by_contra hg
      apply hne
      by_cases hs : Q.src g = v i
      · rw [strip_eq_zero_of_deg_ne g (fun h ↦ hg ⟨hs, h⟩) (hNF hz i).1, mul_zero]
      · rw [← (hNF hz i).2, strip_e_mul, ite_eq_right hs, mul_zero]
    have hστ : ∀ y ∈ freeRight (k := k) v'', σ (τ y) = y := fun y hy ↦ funext fun p ↦ by
      change strip p.2.1 (∑ g : S p.1, gen g.1 * y ⟨p.1, g⟩) = y p
      simp only [map_sum, strip_gen_mul]
      have : ∀ g : S p.1, (if g.1 = p.2.1 then e (Q.tgt p.2.1) * y ⟨p.1, g⟩ else 0) =
          if g = p.2 then e (Q.tgt p.2.1) * y ⟨p.1, p.2⟩ else 0 := fun g ↦ by
        by_cases h : g = p.2
        · subst h; simp
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (Subtype.ext h'))]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hy p).2
    have hσN : ∀ z ∈ N, σ z ∈ freeRight (k := k) v'' := fun z hz p ↦ by
      refine ⟨?_, e_tgt_mul_strip _ _⟩
      have := strip_mem_grading p.2.1 (hNF hz p.1).1
      rwa [p.2.2.2, sub_zero] at this
    have hσmul : ∀ z ∈ N, ∀ a : PathAlg k Q, σ (fun i ↦ z i * a) = fun p ↦ σ z p * a :=
      fun z hz a ↦ funext fun p ↦ strip_mul_of_vertex_free _ (hvf z hz p.1) a
    have hτmul : ∀ y (a : PathAlg k Q), τ (fun p ↦ y p * a) = fun i ↦ τ y i * a :=
      fun y a ↦ funext fun i ↦ by
        change ∑ g : S i, gen g.1 * (y ⟨i, g⟩ * a) = (∑ g : S i, gen g.1 * y ⟨i, g⟩) * a
        rw [Finset.sum_mul]
        simp only [mul_assoc]
    have hτF : ∀ y ∈ freeRight (k := k) v'', τ y ∈ freeRight v := fun y hy i ↦ by
      refine ⟨Submodule.sum_mem _ fun g _ ↦ ?_, ?_⟩
      · have := SetLike.mul_mem_graded (gen_mem_grading (k := k) g.1) (hy ⟨i, g⟩).1
        rwa [g.2.2, add_zero] at this
      · change e (v i) * ∑ g : S i, gen g.1 * y ⟨i, g⟩ = ∑ g : S i, gen g.1 * y ⟨i, g⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hg : e (v i) * gen (k := k) g.1 = gen g.1 := by
          have := e_mul_of_mem_corner (k := k) (gen_mem_corner g.1)
          rwa [g.2.1] at this
        rw [← mul_assoc, hg]
    let N'' := N.map σ
    have hN''F : N'' ≤ freeRight v'' := by
      rintro y ⟨z, hz, rfl⟩
      exact hσN z hz
    have hN''R : RightClosed N'' := by
      rintro y ⟨z, hz, rfl⟩ a ha
      exact ⟨_, hNR z hz a ha, hσmul z hz a⟩
    obtain ⟨m₁, hm₁, hm₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hm₁0
    have hlt : Module.finrank k (freeRight (k := k) v'') < n := by
      rw [← hn]
      refine finrank_lt_of_embedding v v'' τ hτF ?_ (fun i ↦ if i = i₁ then e (v i₁) else 0) ?_ ?_
      · intro y hy h0
        rw [← hστ y hy, h0, map_zero]
      · intro i
        by_cases h : i = i₁
        · subst h; simp only [↓reduceIte]
          exact ⟨e_mem_grading_zero _, by rw [e_mul_e, ite_eq_left rfl]⟩
        · simp only [h, ↓reduceIte]; exact ⟨Submodule.zero_mem _, mul_zero _⟩
      · intro y _ hy
        have := congrArg (fun x : ι → PathAlg k Q ↦ (x i₁).coeff (PathWord.nilWord (v i₁))) hy
        simp only [↓reduceIte] at this
        change (∑ g : S i₁, gen g.1 * y ⟨i₁, g⟩).coeff _ = _ at this
        rw [show (∑ g : S i₁, gen (k := k) g.1 * y ⟨i₁, g⟩).coeff (PathWord.nilWord (v i₁)) = 0 by
          rw [coeff_sum]; exact Finset.sum_eq_zero fun g _ ↦ coeff_nil_gen_mul _ _ _] at this
        simp [e, ofWord] at this
    obtain ⟨B''⟩ := ih _ hlt v'' rfl N'' hN''F hN''R
    refine ⟨{
      J := B''.J
      fintypeJ := inferInstance
      w := B''.w
      x := fun j ↦ τ (B''.x j)
      mem := ?_
      mul_e := ?_
      span := ?_
      indep := ?_ }⟩
    · intro j
      obtain ⟨z, hz, hzx⟩ := B''.mem j
      rw [← hzx, hτσ z hz]
      exact hz
    · intro j i
      change (∑ g : S i, gen g.1 * B''.x j ⟨i, g⟩) * e (B''.w j) = ∑ g : S i, gen g.1 * B''.x j ⟨i, g⟩
      rw [Finset.sum_mul]
      simp only [mul_assoc, B''.mul_e]
    · intro z hz
      obtain ⟨a, ha, hs⟩ := B''.span (σ z) ⟨z, hz, rfl⟩
      refine ⟨a, ha, ?_⟩
      rw [← hτσ z hz, hs, map_sum]
      simp only [hτmul]
    · intro a ha hsum
      refine B''.indep a ha ?_
      have hY : (∑ j, fun p ↦ B''.x j p * a j) ∈ freeRight (k := k) v'' :=
        Submodule.sum_mem _ fun j _ ↦
          freeRight_rightClosed v'' _ (hN''F (B''.mem j)) _ (ha j).1
      rw [← hστ _ hY, map_sum]
      simp only [hτmul]
      rw [hsum, map_zero]

/-- A degree-zero right ideal has a right basis `x_j = x_j e_{w_j}`. -/
theorem exists_rightIdealBasis (I : Submodule k (PathAlg k Q)) (hI0 : I ≤ grading 0)
    (hIR : ∀ x ∈ I, ∀ a ∈ grading (k := k) (Q := Q) 0, x * a ∈ I) :
    ∃ (J : Type) (_ : Fintype J) (w : J → Q.V) (x : J → PathAlg k Q),
      (∀ j, x j ∈ I ∧ x j * e (w j) = x j) ∧
      (∀ y ∈ I, ∃ a : J → PathAlg k Q, (∀ j, a j ∈ grading 0 ∧ e (w j) * a j = a j) ∧
        y = ∑ j, x j * a j) ∧
      (∀ a : J → PathAlg k Q, (∀ j, a j ∈ grading 0 ∧ e (w j) * a j = a j) →
        ∑ j, x j * a j = 0 → ∀ j, a j = 0) := by
  classical
  let Φ : PathAlg k Q →ₗ[k] (Q.V → PathAlg k Q) :=
    { toFun := fun y v ↦ e v * y
      map_add' := fun a b ↦ funext fun v ↦ mul_add _ _ _
      map_smul' := fun c a ↦ funext fun v ↦ mul_smul_comm _ _ _ }
  let Ψ : (Q.V → PathAlg k Q) →ₗ[k] PathAlg k Q :=
    { toFun := fun z ↦ ∑ v, z v
      map_add' := fun a b ↦ Finset.sum_add_distrib
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum] }
  have hΨΦ : ∀ y, Ψ (Φ y) = y := fun y ↦ by
    change ∑ v, e v * y = y
    rw [← Finset.sum_mul, sum_e, one_mul]
  let N := I.map Φ
  have hNF : N ≤ freeRight (k := k) (id : Q.V → Q.V) := by
    rintro z ⟨y, hy, rfl⟩ v
    refine ⟨?_, ?_⟩
    · have := SetLike.mul_mem_graded (e_mem_grading_zero (k := k) v) (hI0 hy)
      rwa [add_zero] at this
    · change e v * (e v * y) = e v * y
      rw [← mul_assoc, e_mul_e, ite_eq_left rfl]
  have hΦmul : ∀ y (a : PathAlg k Q), Φ (y * a) = fun v ↦ Φ y v * a :=
    fun y a ↦ funext fun v ↦ (mul_assoc _ _ _).symm
  have hNR : RightClosed N := by
    rintro z ⟨y, hy, rfl⟩ a ha
    exact ⟨y * a, hIR y hy a ha, hΦmul y a⟩
  have hΦΨ : ∀ z ∈ N, Φ (Ψ z) = z := by
    rintro z ⟨y, _, rfl⟩
    rw [hΨΦ]
  obtain ⟨B⟩ := nonempty_rightBasis _ (id : Q.V → Q.V) rfl N hNF hNR
  have hΨmul : ∀ z (a : PathAlg k Q), Ψ (fun v ↦ z v * a) = Ψ z * a :=
    fun z a ↦ (Finset.sum_mul ..).symm
  refine ⟨B.J, inferInstance, B.w, fun j ↦ Ψ (B.x j), fun j ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := B.mem j
    change Ψ (B.x j) ∈ I
    rw [← hyx, hΨΦ]
    exact hy
  · rw [← hΨmul]
    exact congrArg Ψ (funext fun v ↦ B.mul_e j v)
  · intro y hy
    obtain ⟨a, ha, hs⟩ := B.span (Φ y) ⟨y, hy, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [← hΨΦ y, hs, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hΨmul _ _
  · intro a ha hsum
    refine B.indep a ha ?_
    have h : ∀ j, (fun i ↦ B.x j i * a j) = Φ (Ψ (B.x j) * a j) := fun j ↦ by
      rw [hΦmul, hΦΨ _ (B.mem j)]
    simp only [h, ← map_sum, hsum, map_zero]

end PathAlg

end GorensteinSymmetry.Part23
