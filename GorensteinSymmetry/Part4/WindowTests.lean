module

public import GorensteinSymmetry.Part4.WindowKernel
public import GorensteinSymmetry.Part4.CohomologyRep
public import GorensteinSymmetry.Part5.AmplitudeReduction

/-! # Three-term tests on the window

A three-term test is a diagram `P₂ ⟶ P₁ ⟶ P₀` of compact objects whose composite vanishes.
Its test object `T` is an iterated cone: `E = cone(P₁ ⟶ P₀)` and `T = cone(P₂[1] ⟶ E)`, where
the second map lifts `P₂ ⟶ P₁`. An object `Z` is right orthogonal to all shifts of `T` when the
induced sequences `Hom(P₀, Z[q]) ⟶ Hom(P₁, Z[q]) ⟶ Hom(P₂, Z[q])` are short exact, and
right orthogonality forces exactness in the middle (`midAt_of_hom_eq_zero`,
`hom_eq_zero_of_exact`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 DirectedStructure

universe u

/-! ### Exactness conditions on a three-term diagram -/

section Abstract

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

variable {P₀ P₁ P₂ : C} (a : P₁ ⟶ P₀) (b : P₂ ⟶ P₁)

/-- `Hom(P₀, Z) ⟶ Hom(P₁, Z)` is injective. -/
def InjAt (Z : C) : Prop := ∀ x : P₀ ⟶ Z, a ≫ x = 0 → x = 0

/-- `Hom(P₀, Z) ⟶ Hom(P₁, Z) ⟶ Hom(P₂, Z)` is exact in the middle. -/
def MidAt (Z : C) : Prop := ∀ y : P₁ ⟶ Z, b ≫ y = 0 → ∃ x : P₀ ⟶ Z, y = a ≫ x

/-- `Hom(P₁, Z) ⟶ Hom(P₂, Z)` is surjective. -/
def SurjAt (Z : C) : Prop := ∀ z : P₂ ⟶ Z, ∃ y : P₁ ⟶ Z, z = b ≫ y

variable {a b}

lemma InjAt.shift {Z : C} (h : InjAt a (Z⟦(-1 : ℤ)⟧)) : InjAt (a⟦(1 : ℤ)⟧') Z := by
  intro x hx
  let adj := (shiftEquiv C (1 : ℤ)).toAdjunction
  have : a ≫ adj.homEquiv _ _ x = 0 := by
    rw [← adj.homEquiv_naturality_left]
    erw [hx]
    rw [Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]
  have h0 := h _ this
  simpa using congrArg (adj.homEquiv _ _).symm h0

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
lemma MidAt.shift {Z : C} (h : MidAt a b (Z⟦(-1 : ℤ)⟧)) : MidAt (a⟦(1 : ℤ)⟧') (b⟦(1 : ℤ)⟧') Z := by
  intro y hy
  let adj := (shiftEquiv C (1 : ℤ)).toAdjunction
  have : b ≫ adj.homEquiv _ _ y = 0 := by
    rw [← adj.homEquiv_naturality_left]
    erw [hy]
    rw [Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]
  obtain ⟨x, hx⟩ := h _ this
  refine ⟨(adj.homEquiv _ _).symm x, ?_⟩
  erw [← adj.homEquiv_naturality_left_symm]
  rw [← hx, Equiv.symm_apply_apply]

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
lemma SurjAt.shift {Z : C} (h : SurjAt b (Z⟦(-1 : ℤ)⟧)) : SurjAt (b⟦(1 : ℤ)⟧') Z := by
  intro z
  let adj := (shiftEquiv C (1 : ℤ)).toAdjunction
  obtain ⟨y, hy⟩ := h (adj.homEquiv _ _ z)
  refine ⟨(adj.homEquiv _ _).symm y, ?_⟩
  erw [← adj.homEquiv_naturality_left_symm]
  rw [← hy, Equiv.symm_apply_apply]

variable [HasZeroObject C] [Pretriangulated C]

/-- **Exact sequences of maps give orthogonality to the test object.** -/
theorem hom_eq_zero_of_exact {E T : C} {i : P₀ ⟶ E} {p : E ⟶ P₁⟦(1 : ℤ)⟧}
    {ψ : P₂⟦(1 : ℤ)⟧ ⟶ E} {j : E ⟶ T} {δ : T ⟶ P₂⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk a i p ∈ distTriang C) (hψ : ψ ≫ p = b⟦(1 : ℤ)⟧')
    (hT₂ : Triangle.mk ψ j δ ∈ distTriang C) {Z : C} (hinj : InjAt a Z)
    (hmid : MidAt a b (Z⟦(-1 : ℤ)⟧)) (hsurj : SurjAt b (Z⟦(-1 : ℤ)⟧⟦(-1 : ℤ)⟧))
    (f : T ⟶ Z) : f = 0 := by
  have hψe : ψ ≫ j ≫ f = 0 := by
    rw [← Category.assoc, show ψ ≫ j = 0 from comp_distTriang_mor_zero₁₂ _ hT₂, zero_comp]
  have hie : i ≫ j ≫ f = 0 := hinj _ (by
    rw [← Category.assoc, show a ≫ i = 0 from comp_distTriang_mor_zero₁₂ _ hT₁, zero_comp])
  obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₃ _ hT₁ (j ≫ f) hie
  obtain ⟨x', hx'⟩ := hmid.shift g' (by
    change j ≫ f = p ≫ g' at hg'
    rw [← hψ, Category.assoc, ← hg', hψe])
  have he : j ≫ f = 0 := by
    change j ≫ f = p ≫ g' at hg'
    rw [hg', hx', ← Category.assoc,
      show p ≫ a⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT₁, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT₂ f he
  obtain ⟨y, hy⟩ := hsurj.shift.shift g
  change f = δ ≫ g at hg
  rw [hg, hy, ← hψ, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  rw [show δ ≫ ψ⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT₂, zero_comp, zero_comp]

/-- **Orthogonality to the test object gives exactness in the middle.** -/
theorem midAt_of_hom_eq_zero {E T : C} {i : P₀ ⟶ E} {p : E ⟶ P₁⟦(1 : ℤ)⟧}
    {ψ : P₂⟦(1 : ℤ)⟧ ⟶ E} {j : E ⟶ T} {δ : T ⟶ P₂⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk a i p ∈ distTriang C) (hψ : ψ ≫ p = b⟦(1 : ℤ)⟧')
    (hT₂ : Triangle.mk ψ j δ ∈ distTriang C) {Z : C} (h : ∀ f : T ⟶ Z⟦(1 : ℤ)⟧, f = 0) :
    MidAt a b Z := by
  intro y hy
  have h1 : ψ ≫ p ≫ y⟦(1 : ℤ)⟧' = 0 := by
    rw [← Category.assoc, hψ, ← Functor.map_comp, hy, Functor.map_zero]
  obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ hT₂ (p ≫ y⟦(1 : ℤ)⟧') h1
  have h2 : p ≫ y⟦(1 : ℤ)⟧' = 0 := by
    change _ = j ≫ f at hf
    rw [hf, h f, comp_zero]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT₁) (y⟦(1 : ℤ)⟧') h2
  obtain ⟨x, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g
  refine ⟨-x, (shiftFunctor C (1 : ℤ)).map_injective ?_⟩
  change y⟦(1 : ℤ)⟧' = (-a⟦(1 : ℤ)⟧') ≫ x⟦(1 : ℤ)⟧' at hg
  rw [hg, Functor.map_comp, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]

omit [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]
  [Pretriangulated C] in
lemma InjAt.of_iso {Z Z' : C} (e : Z ≅ Z') (h : InjAt a Z) : InjAt a Z' := fun x hx ↦ by
  have := h (x ≫ e.inv) (by rw [← Category.assoc, hx, zero_comp])
  simpa using congrArg (· ≫ e.hom) this

omit [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]
  [Pretriangulated C] in
lemma MidAt.of_iso {Z Z' : C} (e : Z ≅ Z') (h : MidAt a b Z) : MidAt a b Z' := fun y hy ↦ by
  obtain ⟨x, hx⟩ := h (y ≫ e.inv) (by rw [← Category.assoc, hy, zero_comp])
  exact ⟨x ≫ e.hom, by simpa using congrArg (· ≫ e.hom) hx⟩

omit [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]
  [Pretriangulated C] in
lemma SurjAt.of_iso {Z Z' : C} (e : Z ≅ Z') (h : SurjAt b Z) : SurjAt b Z' := fun z ↦ by
  obtain ⟨y, hy⟩ := h (z ≫ e.inv)
  exact ⟨y ≫ e.hom, by simpa using congrArg (· ≫ e.hom) hy⟩

variable (a b) in
/-- **The test object of a three-term diagram**, given by two distinguished triangles
`P₁ ⟶ P₀ ⟶ E ⟶ P₁[1]` and `P₂[1] ⟶ E ⟶ T ⟶ P₂[2]`, where `P₂[1] ⟶ E` lifts `b[1]`. -/
structure TestTri where
  E : C
  T : C
  i : P₀ ⟶ E
  p : E ⟶ P₁⟦(1 : ℤ)⟧
  ψ : P₂⟦(1 : ℤ)⟧ ⟶ E
  j : E ⟶ T
  δ : T ⟶ P₂⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧
  hT₁ : Triangle.mk a i p ∈ distTriang C
  hψ : ψ ≫ p = b⟦(1 : ℤ)⟧'
  hT₂ : Triangle.mk ψ j δ ∈ distTriang C

lemma TestTri.nonempty (hba : b ≫ a = 0) : Nonempty (TestTri a b) := by
  obtain ⟨E, i, p, hT₁⟩ := distinguished_cocone_triangle a
  obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₃ _ (rot_of_distTriang _ hT₁) (b⟦(1 : ℤ)⟧') (by
    change b⟦(1 : ℤ)⟧' ≫ (-a⟦(1 : ℤ)⟧') = 0
    rw [Preadditive.comp_neg, ← Functor.map_comp, hba, Functor.map_zero, neg_zero])
  obtain ⟨T, j, δ, hT₂⟩ := distinguished_cocone_triangle ψ
  exact ⟨⟨E, T, i, p, ψ, j, δ, hT₁, hψ.symm, hT₂⟩⟩

/-- A chosen test object. -/
def TestTri.ofComp (hba : b ≫ a = 0) : TestTri a b := (TestTri.nonempty hba).some

/-- Orthogonality to all shifts of the test object gives middle exactness in every degree. -/
lemma TestTri.midAt (D : TestTri a b) {Z : C} (hZ : ∀ n : ℤ, Subsingleton (D.T⟦n⟧ ⟶ Z))
    (q : ℤ) : MidAt a b (Z⟦q⟧) := by
  refine midAt_of_hom_eq_zero D.hT₁ D.hψ D.hT₂ fun f ↦ ?_
  have : Subsingleton (D.T ⟶ Z⟦q⟧⟦(1 : ℤ)⟧) := by
    rw [subsingleton_hom_shift_shift _ _ q 1 (q + 1) rfl]
    have := (subsingleton_shift_hom_iff D.T Z (-(q + 1))).1 (hZ _)
    rwa [neg_neg] at this
  exact Subsingleton.elim _ _

/-- Exactness in every degree gives orthogonality to all shifts of the test object. -/
lemma TestTri.orth (D : TestTri a b) {Z : C}
    (hZ : ∀ q : ℤ, InjAt a (Z⟦q⟧) ∧ MidAt a b (Z⟦q⟧) ∧ SurjAt b (Z⟦q⟧)) (n : ℤ) :
    Subsingleton (D.T⟦n⟧ ⟶ Z) := by
  rw [subsingleton_shift_hom_iff]
  refine ⟨fun f g ↦ (hom_eq_zero_of_exact D.hT₁ D.hψ D.hT₂ (hZ (-n)).1 ?_ ?_ f).trans
    (hom_eq_zero_of_exact D.hT₁ D.hψ D.hT₂ (hZ (-n)).1 ?_ ?_ g).symm⟩
  all_goals first
    | exact (hZ (-n - 1)).2.1.of_iso ((shiftFunctorAdd' C (-n) (-1) (-n - 1) (by omega)).app Z)
    | exact (hZ (-n - 1 - 1)).2.2.of_iso
        ((shiftFunctorAdd' C (-n - 1) (-1) (-n - 1 - 1) (by omega)).app Z ≪≫
          (shiftFunctor C (-1 : ℤ)).mapIso
            ((shiftFunctorAdd' C (-n) (-1) (-n - 1) (by omega)).app Z))

end Abstract

variable {k : Type u} [Field k]


/-! ### Short exactness along isomorphisms of `K`-representations -/

section ShortExactIso

open Part1

variable {m : ℕ} (T : ThreeTermKTest k m) {Y X : KRep k m} (e : KRepIso Y X)

lemma ThreeTermKTest.eval₁_iso (x : ∀ a, Y.X (T.v₀ a)) :
    (fun b ↦ e.equiv (T.v₁ b) (T.eval₁ Y x b)) = T.eval₁ X (fun a ↦ e.equiv (T.v₀ a) (x a)) := by
  funext b
  change e.equiv (T.v₁ b) (∑ a : T.I₀, KLinMap.eval Y (T.f₁ a b) (x a)) =
    ∑ a : T.I₀, KLinMap.eval X (T.f₁ a b) (e.equiv (T.v₀ a) (x a))
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  have hc := LinearMap.congr_fun (KLinMap.eval_comm_of_iso e (T.f₁ a b)) (x a)
  simpa [LinearMap.comp_apply] using hc

lemma ThreeTermKTest.eval₂_iso (y : ∀ b, Y.X (T.v₁ b)) :
    (fun c ↦ e.equiv (T.v₂ c) (T.eval₂ Y y c)) = T.eval₂ X (fun b ↦ e.equiv (T.v₁ b) (y b)) := by
  funext c
  change e.equiv (T.v₂ c) (∑ b : T.I₁, KLinMap.eval Y (T.f₂ b c) (y b)) =
    ∑ b : T.I₁, KLinMap.eval X (T.f₂ b c) (e.equiv (T.v₁ b) (y b))
  rw [map_sum]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  have hc := LinearMap.congr_fun (KLinMap.eval_comm_of_iso e (T.f₂ b c)) (y b)
  simpa [LinearMap.comp_apply] using hc

include e in
/-- Short exactness is preserved along any `K`-representation isomorphism. -/
lemma isShortExact_of_iso (hY : T.IsShortExact Y) : T.IsShortExact X := by
  refine ⟨fun x x' h ↦ ?_, fun z ↦ ?_, T.isExactAtMid_of_iso e hY.2.2⟩
  · have hx : ∀ x : ∀ a, X.X (T.v₀ a), x = fun a ↦ e.equiv (T.v₀ a) ((e.equiv (T.v₀ a)).symm (x a)) :=
      fun x ↦ funext fun a ↦ ((e.equiv (T.v₀ a)).apply_symm_apply (x a)).symm
    rw [hx x, hx x', ← T.eval₁_iso, ← T.eval₁_iso] at h
    have h' := hY.1 (funext fun b ↦ (e.equiv (T.v₁ b)).injective (congrFun h b))
    rw [hx x, hx x']
    exact funext fun a ↦ congrArg (e.equiv (T.v₀ a)) (congrFun h' a)
  · obtain ⟨y, hy⟩ := hY.2.1 fun c ↦ (e.equiv (T.v₂ c)).symm (z c)
    refine ⟨fun b ↦ e.equiv (T.v₁ b) (y b), ?_⟩
    rw [← T.eval₂_iso, hy]
    exact funext fun c ↦ (e.equiv (T.v₂ c)).apply_symm_apply (z c)

end ShortExactIso


/-! ### Maps between window summands -/

section IdemMul

open Window

variable {L : DifferentialGradedAlgebra.{u, u} k}

/-- Left multiplication by `c ∈ ε B ε'`, a map `ε' B ⟶ ε B`. -/
def idemMul (ε ε' : DGIdem (dga L)) (c : (dga L).A) (hc : c ∈ (dga L).grading 0)
    (hd : (dga L).d c = 0) (hεc : ε.val * c = c) : idemObj ε' ⟶ idemObj ε where
  toFun :=
    { toFun := fun x ↦ ⟨c * x.1, by rw [mem_idemObj_iff, ← mul_assoc, hεc]⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (mul_smul_comm a _ x.1) }
  map_smul x a := Subtype.ext (by
    change _ * (x.1 * a) = _ * x.1 * a
    rw [mul_assoc])
  map_grading n x hx := by
    have := SetLike.mul_mem_graded hc hx
    rw [zero_add] at this
    exact this
  map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (lmul c hc hd).map_d x.1)

variable {X : DifferentialGradedModule.{u, u, u} (dga L)}

lemma op_smul_mem_zero {c : (dga L).A} (hc : c ∈ (dga L).grading 0) {x : X.M}
    (hx : x ∈ X.grading 0) : MulOpposite.op c • x ∈ X.grading 0 := by
  simpa using X.smul_mem 0 0 x c hx hc

lemma d_op_smul {c : (dga L).A} (hdc : (dga L).d c = 0) {x : X.M}
    (hx : x ∈ X.grading 0) (hd : X.d x = 0) : X.d (MulOpposite.op c • x) = 0 := by
  rw [d_smul_of_mem X hx, hd, hdc, smul_zero, MulOpposite.op_zero, zero_smul, smul_zero,
    add_zero]

lemma idemMul_comp_idemHom {ε ε' : DGIdem (dga L)} {c : (dga L).A} (hc : c ∈ (dga L).grading 0)
    (hd hεc) (x : X.M) (hx hdx) :
    idemMul ε ε' c hc hd hεc ≫ idemHom ε x hx hdx =
      idemHom ε' (MulOpposite.op c • x) (op_smul_mem_zero hc hx) (d_op_smul hd hx hdx) :=
  Hom.ext (LinearMap.ext fun p ↦ by
    change MulOpposite.op (c * p.1) • x = MulOpposite.op p.1 • MulOpposite.op c • x
    rw [MulOpposite.op_mul, mul_smul])

lemma idemHom_add (ε : DGIdem (dga L)) (x x' : X.M) (hx hd hx' hd') :
    idemHom ε x hx hd + idemHom ε x' hx' hd' =
      idemHom ε (x + x') (add_mem hx hx') (by rw [map_add, hd, hd', add_zero]) :=
  Hom.ext (LinearMap.ext fun p ↦ by
    change MulOpposite.op p.1 • x + MulOpposite.op p.1 • x' = MulOpposite.op p.1 • (x + x')
    rw [smul_add])

variable (ε : DGIdem (dga L))

/-- A cycle representing a map out of `ε B`. -/
def idemRep (α : (toDerivedCategory' (dga L)).obj (idemObj ε) ⟶ (toDerivedCategory' (dga L)).obj X) :
    X.M :=
  Classical.choose (exists_idemHom ε α)

variable {ε}

lemma idemRep_spec (α : (toDerivedCategory' (dga L)).obj (idemObj ε) ⟶
    (toDerivedCategory' (dga L)).obj X) :
    ∃ (hx : idemRep ε α ∈ X.grading 0) (hd : X.d (idemRep ε α) = 0)
      (_ : MulOpposite.op ε.val • idemRep ε α = idemRep ε α),
      α = (toDerivedCategory' (dga L)).map (idemHom ε _ hx hd) :=
  Classical.choose_spec (exists_idemHom ε α)

lemma d_mul_of_mem_neg_one {h : (dga L).A} (hh : h ∈ (dga L).grading (-1)) (x : (dga L).A) :
    (dga L).d (h * x) = (dga L).d h * x - h * (dga L).d x := by
  induction x using DirectSum.Decomposition.inductionOn (dga L).grading with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add, mul_add]; abel
  | @homogeneous n x =>
    rw [(dga L).leibniz (-1) n _ _ hh x.2]
    simp [sub_eq_add_neg]

/-- Left multiplication by a boundary is zero in `D(B)`. -/
lemma map_idemMul_d (ε ε' : DGIdem (dga L)) {h : (dga L).A} (hh : h ∈ (dga L).grading (-1))
    (hεh : ε.val * h = h) (hc hd hεc) :
    (toDerivedCategory' (dga L)).map (idemMul ε ε' ((dga L).d h) hc hd hεc) = 0 := by
  let H : Homotopy (idemMul ε ε' ((dga L).d h) hc hd hεc) 0 :=
    { toLinearMap :=
        { toFun := fun p ↦ ⟨h * p.1, by rw [mem_idemObj_iff, ← mul_assoc, hεh]⟩
          map_add' := fun p q ↦ Subtype.ext (mul_add _ p.1 q.1)
          map_smul' := fun a p ↦ Subtype.ext (by
            change h * (p.1 * a.unop) = h * p.1 * a.unop
            rw [mul_assoc]) }
      map_grading := fun n p hp ↦ by
        have := SetLike.mul_mem_graded hh hp
        change h * p.1 ∈ (dga L).grading (n - 1)
        rwa [show -1 + n = n - 1 by omega] at this
      homotopy_eq := fun p ↦ Subtype.ext (by
        change (dga L).d h * p.1 - 0 = (dga L).d (h * p.1) + h * (dga L).d p.1
        rw [d_mul_of_mem_neg_one hh, sub_zero, sub_add_cancel]) }
  have : (toHomotopyCategory (dga L)).map (idemMul ε ε' ((dga L).d h) hc hd hεc) =
      (toHomotopyCategory (dga L)).map 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).2 ⟨H⟩
  change (quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map _) = 0
  rw [this, Functor.map_zero, Functor.map_zero]

lemma idemMul_comp_idemMul {ε ε' ε'' : DGIdem (dga L)} {c c' : (dga L).A} (hc hd hεc)
    (hc' hd' hεc') (h₁ h₂ h₃) :
    idemMul ε' ε'' c' hc' hd' hεc' ≫ idemMul ε ε' c hc hd hεc = idemMul ε ε'' (c * c') h₁ h₂ h₃ :=
  Hom.ext (LinearMap.ext fun p ↦ Subtype.ext (by
    change c * (c' * p.1) = c * c' * p.1
    rw [mul_assoc]))

lemma idemMul_add {ε ε' : DGIdem (dga L)} {c c' : (dga L).A} (hc hd hεc) (hc' hd' hεc')
    (h₁ h₂ h₃) :
    idemMul ε ε' c hc hd hεc + idemMul ε ε' c' hc' hd' hεc' = idemMul ε ε' (c + c') h₁ h₂ h₃ :=
  Hom.ext (LinearMap.ext fun p ↦ Subtype.ext (by
    change c * p.1 + c' * p.1 = (c + c') * p.1
    rw [add_mul]))

lemma idemMul_congr {ε ε' : DGIdem (dga L)} {c c' : (dga L).A} (h : c = c') (hc hd hεc hc' hd' hεc') :
    idemMul ε ε' c hc hd hεc = idemMul ε ε' c' hc' hd' hεc' := by
  subst h; rfl

lemma idemMul_zero {ε ε' : DGIdem (dga L)} (h₁ h₂ h₃) : idemMul ε ε' 0 h₁ h₂ h₃ = 0 :=
  Hom.ext (LinearMap.ext fun p ↦ Subtype.ext (zero_mul p.1))

lemma idemMul_sum {ε ε' : DGIdem (dga L)} {ι : Type*} (s : Finset ι) (c : ι → (dga L).A)
    (hc : ∀ i, c i ∈ (dga L).grading 0) (hd : ∀ i, (dga L).d (c i) = 0)
    (hεc : ∀ i, ε.val * c i = c i) (h₁ h₂ h₃) :
    ∑ i ∈ s, idemMul ε ε' (c i) (hc i) (hd i) (hεc i) = idemMul ε ε' (∑ i ∈ s, c i) h₁ h₂ h₃ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (idemMul_zero _ _ _).symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,
      ih (sum_mem fun i _ ↦ hc i) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ hd i)
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hεc i), idemMul_add]
    · exact idemMul_congr (Finset.sum_insert hi).symm _ _ _ _ _ _
    · exact add_mem (hc i) (sum_mem fun i _ ↦ hc i)
    · rw [map_add, hd i, map_sum, Finset.sum_eq_zero fun i _ ↦ hd i, add_zero]
    · rw [mul_add, hεc i, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hεc i]

end IdemMul

/-! ### Maps out of a vertex summand into a row module -/

section VertexHom

open Window

variable {L : DifferentialGradedAlgebra.{u, u} k} (M : DifferentialGradedModule.{u, u, u} L)
  (q : ℤ) (r : Fin 3) (e : DGIdem L)

/-- The target `(rows M)[q]`. -/
abbrev rowsShift : DifferentialGradedModule.{u, u, u} (dga L) := (rowsMod M).shift q

/-- The vertex summand `E_rr(e) B`. -/
abbrev vtxObj : derivedCategory' (dga L) := (toDerivedCategory' (dga L)).obj (idemObj (idem r e))

variable {M q r e}

lemma idem_smul_apply (x : (rowsShift M q).M) (h : Fin 3) :
    (MulOpposite.op (idem r e).val • x : (rowsShift M q).M) h =
      if h = r then MulOpposite.op e.val • x r else 0 := by
  change ∑ i, MulOpposite.op (Matrix.single r r e.val i h) • x i = _
  rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [Ne.symm hi])
    (by simp)]
  by_cases hh : h = r
  · subst hh; simp
  · simp [Ne.symm hh, hh]

lemma eq_single_of_fix {x : (rowsShift M q).M}
    (hx : MulOpposite.op (idem r e).val • x = x) :
    x = Pi.single r (x r) ∧ MulOpposite.op e.val • x r = x r := by
  have h := fun h ↦ congrFun hx h
  simp only [idem_smul_apply] at h
  refine ⟨funext fun h' ↦ ?_, by simpa using h r⟩
  by_cases hh : h' = r
  · subst hh; simp
  · rw [Pi.single_eq_of_ne hh]; have := h h'; simp only [hh, ↓reduceIte] at this; exact this.symm

lemma row_mem {x : (rowsShift M q).M} (hx : x ∈ (rowsShift M q).grading 0) :
    x r ∈ M.grading q := by
  have := hx r
  rwa [zero_add] at this

lemma row_d {x : (rowsShift M q).M} (hd : (rowsShift M q).d x = 0) : M.d (x r) = 0 := by
  have h : (q.negOnePow : ℤ) • M.d (x r) = 0 := congrFun hd r
  have h' := congrArg (fun y ↦ (q.negOnePow : ℤ) • y) h
  simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    smul_zero] at h'
  exact h'

variable (M q r e)

/-- The cohomology class of a map out of a vertex summand. -/
def vtxClass (α : vtxObj r e ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) : Hq M q :=
  Hq.mk M q (idemRep (idem r e) α r) (row_mem (r := r) (idemRep_spec α).fst)
    (row_d (r := r) (idemRep_spec α).snd.fst)

variable {M q r e}

lemma vtxClass_spec (x : (rowsShift M q).M) (hx hd)
    (he : MulOpposite.op (idem r e).val • x = x) :
    vtxClass M q r e ((toDerivedCategory' (dga L)).map (idemHom (idem r e) x hx hd)) =
      Hq.mk M q (x r) (row_mem hx) (row_d hd) := by
  set α := (toDerivedCategory' (dga L)).map (idemHom (idem r e) x hx hd)
  obtain ⟨hx₀, hd₀, he₀, hα⟩ := idemRep_spec α
  obtain ⟨y, hy, -, hxy⟩ := (idemHom_eq_iff (idem r e) _ x hx₀ hd₀ hx hd he₀ he).1 hα.symm
  refine (Hq.mk_eq_iff M q _ _ (row_mem hx₀) (row_d hd₀) (row_mem hx) (row_d hd)).2
    ⟨(q.negOnePow : ℤ) • y r, ?_, ?_⟩
  · have := hy r
    rw [show (-1 : ℤ) + q = q - 1 by omega] at this
    exact zsmul_mem this _
  · have := congrFun hxy r
    change idemRep (idem r e) α r - x r = (q.negOnePow : ℤ) • M.d (y r) at this
    rw [map_zsmul, ← this]

lemma vtxClass_add (α β : vtxObj r e ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) :
    vtxClass M q r e (α + β) = vtxClass M q r e α + vtxClass M q r e β := by
  obtain ⟨hx, hd, he, hα⟩ := idemRep_spec α
  obtain ⟨hx', hd', he', hβ⟩ := idemRep_spec β
  generalize idemRep (idem r e) α = x at hx hd he hα
  generalize idemRep (idem r e) β = x' at hx' hd' he' hβ
  subst hα hβ
  rw [← Functor.map_add, idemHom_add, vtxClass_spec _ _ _ (by rw [smul_add, he, he']),
    vtxClass_spec _ _ _ he, vtxClass_spec _ _ _ he', ← Submodule.Quotient.mk_add]
  rfl

lemma vtxClass_injective : Function.Injective (vtxClass M q r e) := by
  intro α β h
  obtain ⟨hx, hd, he, hα⟩ := idemRep_spec α
  obtain ⟨hx', hd', he', hβ⟩ := idemRep_spec β
  generalize idemRep (idem r e) α = x at hx hd he hα
  generalize idemRep (idem r e) β = x' at hx' hd' he' hβ
  subst hα hβ
  have h' := h
  rw [vtxClass_spec _ _ _ he, vtxClass_spec _ _ _ he'] at h'
  obtain ⟨w, hw, hdw⟩ := (Hq.mk_eq_iff M q _ _ _ _ _ _).1 h'
  obtain ⟨hxs, hxe⟩ := eq_single_of_fix he
  obtain ⟨hxs', hxe'⟩ := eq_single_of_fix he'
  set u := q.negOnePow
  have hwe : M.d (MulOpposite.op e.val • w) = x r - x' r := by
    rw [M.leibniz (q - 1) 0 w e.val hw e.mem_zero, e.d_eq_zero, MulOpposite.op_zero, zero_smul,
      smul_zero, add_zero, hdw, smul_sub, hxe, hxe']
  let y : (rowsShift M q).M := Pi.single r (u • MulOpposite.op e.val • w)
  refine (idemHom_eq_iff (idem r e) x x' hx hd hx' hd' he he').2
    ⟨y, fun i ↦ ?_, funext fun h ↦ ?_, funext fun h ↦ ?_⟩
  · have hm : u • MulOpposite.op e.val • w ∈ M.grading (-1 + q) := by
      rw [show (-1 : ℤ) + q = q - 1 by omega, Units.smul_def]
      exact zsmul_mem (by simpa using M.smul_mem (q - 1) 0 w e.val hw e.mem_zero) _
    by_cases hi : i = r
    · subst hi; simpa [y] using hm
    · simp [y, hi]
  · rw [idem_smul_apply]
    by_cases hh : h = r
    · subst hh
      simp only [y, ↓reduceIte, Pi.single_eq_same]
      rw [smul_comm, ← mul_smul, ← MulOpposite.op_mul, e.idem]
    · simp [y, hh]
  · change x h - x' h = u • M.d (y h)
    by_cases hh : h = r
    · subst hh
      simp only [y, Pi.single_eq_same]
      rw [Units.smul_def, Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul, hwe]
    · simp only [y, Pi.single_eq_of_ne hh, map_zero, smul_zero]
      rw [hxs, hxs', Pi.single_eq_of_ne hh, Pi.single_eq_of_ne hh, sub_zero]

variable (e) in
/-- The action of the idempotent `e` on `H^q(M)`. -/
abbrev idemAct : Hq M q →ₗ[k] Hq M q := cohAct M q e.val e.mem_zero e.d_eq_zero

lemma idemAct_vtxClass (α : vtxObj r e ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) :
    idemAct e (vtxClass M q r e α) = vtxClass M q r e α := by
  obtain ⟨hx, hd, he, hα⟩ := idemRep_spec α
  generalize idemRep (idem r e) α = x at hx hd he hα
  subst hα
  rw [vtxClass_spec _ _ _ he, cohAct_mk]
  exact Hq.mk_congr M q (eq_single_of_fix he).2

lemma exists_vtxClass (c : Hq M q) (hc : idemAct e c = c) :
    ∃ α, vtxClass M q r e α = c := by
  induction c using Hq.induction with
  | h m hm hdm =>
    obtain ⟨hm', hdm'⟩ := smul_cocycle e.mem_zero e.d_eq_zero hm hdm
    let x : (rowsShift M q).M := Pi.single r (MulOpposite.op e.val • m)
    have hx : x ∈ (rowsShift M q).grading 0 := fun i ↦ by
      rw [zero_add]
      by_cases hi : i = r
      · subst hi; simpa [x] using hm'
      · simp [x, hi]
    have hd : (rowsShift M q).d x = 0 := funext fun i ↦ by
      change (q.negOnePow : ℤ) • M.d (x i) = 0
      by_cases hi : i = r
      · subst hi; simp [x, hdm']
      · simp [x, hi]
    have he : MulOpposite.op (idem r e).val • x = x := funext fun h ↦ by
      rw [idem_smul_apply]
      by_cases hh : h = r
      · subst hh; simp [x, ← mul_smul, ← MulOpposite.op_mul, e.idem]
      · simp [x, hh]
    refine ⟨(toDerivedCategory' (dga L)).map (idemHom (idem r e) x hx hd), ?_⟩
    rw [vtxClass_spec _ _ _ he, ← hc, cohAct_mk]
    exact Hq.mk_congr M q (by simp [x])

lemma vtxClass_idemMul {r' : Fin 3} {e' : DGIdem L} {c : (dga L).A} (hc : c ∈ (dga L).grading 0)
    (hd : (dga L).d c = 0) (hεc : (idem r e).val * c = c) (hcε : c * (idem r' e').val = c)
    (α : vtxObj r e ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) :
    vtxClass M q r' e' ((toDerivedCategory' (dga L)).map (idemMul _ _ c hc hd hεc) ≫ α) =
      cohAct M q (mat c r r') (mat_mem_grading hc r r') (by rw [← mat_d, hd]; rfl)
        (vtxClass M q r e α) := by
  obtain ⟨hx, hdx, he, hα⟩ := idemRep_spec α
  generalize idemRep (idem r e) α = x at hx hdx he hα
  subst hα
  have he' : MulOpposite.op (idem r' e').val • MulOpposite.op c • x = MulOpposite.op c • x := by
    rw [← mul_smul, ← MulOpposite.op_mul, hcε]
  rw [← Functor.map_comp, idemMul_comp_idemHom, vtxClass_spec _ _ _ he', vtxClass_spec _ _ _ he,
    cohAct_mk]
  refine Hq.mk_congr M q ?_
  change ∑ i, MulOpposite.op (mat c i r') • x i = _
  rw [Finset.sum_eq_single r (fun i _ hi ↦ by rw [(eq_single_of_fix he).1, Pi.single_eq_of_ne hi,
    smul_zero]) (by simp)]

variable (M q r e) in
/-- `vtxClass` as an additive map. -/
def vtxClassHom : (vtxObj r e ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) →+ Hq M q :=
  AddMonoidHom.mk' (vtxClass M q r e) vtxClass_add

@[simp]
lemma vtxClassHom_apply (α : vtxObj r e ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) :
    vtxClassHom M q r e α = vtxClass M q r e α := rfl

end VertexHom

lemma mat_sum {L : DifferentialGradedAlgebra.{u, u} k} {ι : Type*} (s : Finset ι)
    (f : ι → (Window.dga L).A) : Window.mat (∑ i ∈ s, f i) = ∑ i ∈ s, Window.mat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Window.mat_add, ih]

/-! ### The test objects -/

section TestObjects

open Window Part1

attribute [local instance] Part5.hasFiniteBiproducts_derivedCategory'

variable {L : DifferentialGradedAlgebra.{u, u} k} (hL : IsConnective L)
  {π : L.Hom (DifferentialGradedAlgebra.degreeZero k (RelationH0 k))} (hπ : IsH0Quotient π)
  (ev : Vertex → DGIdem L)

lemma isCompactObject_idemObj (ε : DGIdem (dga L)) :
    IsCompactObject.{u} ((toDerivedCategory' (dga L)).obj (idemObj ε)) :=
  isCompactObject_of_retract (inferInstance : IsCompactObject.{u}
      ((toDerivedCategory' (dga L)).obj (regularModule (dga L))))
    ((toDerivedCategory' (dga L)).map (𝟙 _ - idemLmul ε).kernelι)
    ((toDerivedCategory' (dga L)).map (fixRetr (idemLmul_idem ε)))
    (by rw [← Functor.map_comp, fix_retract, CategoryTheory.Functor.map_id])

/-- The sum `⨁_s E_rr(e_{v s}) B` of vertex summands in layer `r`. -/
abbrev testP (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex) : derivedCategory' (dga L) :=
  ⨁ fun s ↦ vtxObj r (ev (v s))

lemma isCompactObject_testP (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex) :
    IsCompactObject.{u} (testP ev r v) :=
  Part5.isCompactObject_biproduct _ fun _ ↦ isCompactObject_idemObj _

/-- A degree-zero lift of `kElem f`, cut down to the corner `e_u L e_w`. -/
def kLift {u w : Vertex} (f : KLinMap k m₀ u w) : L.A :=
  (ev u).val * h0Lift hπ (kElem k f) * (ev w).val

lemma kLift_mem {u w : Vertex} (f : KLinMap k m₀ u w) : kLift hπ ev f ∈ L.grading 0 := by
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (ev u).mem_zero (h0Lift_mem hπ (kElem k f)))
    (ev w).mem_zero
  simp only [add_zero] at h
  exact h

/-- The window element `E_{r r'}(kLift f)`. -/
def kMat (r r' : Fin 3) {u w : Vertex} (f : KLinMap k m₀ u w) : (dga L).A :=
  singleT r r' (kLift hπ ev f)

variable {hπ ev}

lemma mat_kMat (r r' : Fin 3) (hr : r ≤ r') {u w : Vertex} (f : KLinMap k m₀ u w) :
    mat (kMat hπ ev r r' f) = Matrix.single r r' (kLift hπ ev f) := by
  rw [kMat, mat_singleT, wtrunc_eq_self]
  exact mem_windowSub_of_mem (n := 0) (by have : (r : ℕ) ≤ r' := hr; omega) (kLift_mem hπ ev f)

lemma kMat_mem (r r' : Fin 3) (hr : r ≤ r') {u w : Vertex} (f : KLinMap k m₀ u w) :
    kMat hπ ev r r' f ∈ (dga L).grading 0 := fun i j ↦ by
  change mat (kMat hπ ev r r' f) i j ∈ L.grading 0
  rw [mat_kMat r r' hr, Matrix.single_apply]
  split_ifs
  · exact kLift_mem hπ ev f
  · exact zero_mem _

include hL in
lemma d_kMat (r r' : Fin 3) (hr : r ≤ r') {u w : Vertex} (f : KLinMap k m₀ u w) :
    (dga L).d (kMat hπ ev r r' f) = 0 := by
  apply Subtype.ext
  ext i j
  change L.d (mat (kMat hπ ev r r' f) i j) = 0
  rw [mat_kMat r r' hr, Matrix.single_apply]
  split_ifs
  · exact d_eq_zero_of_mem_zero hL (kLift_mem hπ ev f)
  · exact map_zero _

lemma idem_mul_kMat (r r' : Fin 3) (hr : r ≤ r') {u w : Vertex} (f : KLinMap k m₀ u w) :
    (idem r (ev u)).val * kMat hπ ev r r' f = kMat hπ ev r r' f := by
  apply Subtype.ext
  change mat (idem r (ev u)).val * mat (kMat hπ ev r r' f) = mat (kMat hπ ev r r' f)
  rw [mat_idem, mat_kMat r r' hr, Matrix.single_mul_single_same, kLift, ← mul_assoc, ← mul_assoc,
    (ev u).idem]

lemma kMat_mul_idem (r r' : Fin 3) (hr : r ≤ r') {u w : Vertex} (f : KLinMap k m₀ u w) :
    kMat hπ ev r r' f * (idem r' (ev w)).val = kMat hπ ev r r' f := by
  apply Subtype.ext
  change mat (kMat hπ ev r r' f) * mat (idem r' (ev w)).val = mat (kMat hπ ev r r' f)
  rw [mat_idem, mat_kMat r r' hr, Matrix.single_mul_single_same, kLift, mul_assoc, (ev w).idem]

variable (hπ ev)

/-- The map `E_{r r'}(kLift f) · - : E_{r'r'}(e_w) B ⟶ E_rr(e_u) B` in `D(B)`. -/
def kMap (r r' : Fin 3) (hr : r ≤ r') {u w : Vertex} (f : KLinMap k m₀ u w) :
    vtxObj r' (ev w) ⟶ vtxObj r (ev u) :=
  (toDerivedCategory' (dga L)).map (idemMul _ _ (kMat hπ ev r r' f) (kMat_mem r r' hr f)
    (d_kMat hL r r' hr f) (idem_mul_kMat r r' hr f))

variable {hπ ev} in
lemma π_kLift (hev : ∀ v, π.toAlgebraHom (ev v).val = relationVertex k v) {u w : Vertex}
    (f : KLinMap k m₀ u w) : π.toAlgebraHom (kLift hπ ev f) = kElem k f := by
  rw [kLift, map_mul, map_mul, hev, hev, π_h0Lift, relationVertex_mul_kElem,
    kElem_mul_relationVertex]

variable (T : ThreeTermKTest k m₀)

/-- The first map `P₁ ⟶ P₀` of a test. -/
def testA : testP ev 1 T.v₁ ⟶ testP ev 0 T.v₀ :=
  biproduct.matrix fun b a ↦ kMap hL hπ ev 0 1 (by decide) (T.f₁ a b)

/-- The second map `P₂ ⟶ P₁` of a test. -/
def testB : testP ev 2 T.v₂ ⟶ testP ev 1 T.v₁ :=
  biproduct.matrix fun c b ↦ kMap hL hπ ev 1 2 (by decide) (T.f₂ b c)

variable {hπ ev} in
include hL in
lemma testB_comp_testA (hev : ∀ v, π.toAlgebraHom (ev v).val = relationVertex k v) :
    testB hL hπ ev T ≫ testA hL hπ ev T = 0 := by
  classical
  refine biproduct.hom_ext' _ _ fun c ↦ biproduct.hom_ext _ _ fun a ↦ ?_
  simp only [Category.assoc, comp_zero, zero_comp, testB, testA, biproduct.ι_matrix_assoc,
    biproduct.matrix_π, biproduct.lift_desc]
  -- the composite is left multiplication by a boundary
  let t : L.A := ∑ b, kLift hπ ev (T.f₁ a b) * kLift hπ ev (T.f₂ b c)
  have ht : t ∈ L.grading 0 := sum_mem fun b _ ↦ by
    simpa using SetLike.mul_mem_graded (kLift_mem hπ ev (T.f₁ a b)) (kLift_mem hπ ev (T.f₂ b c))
  have hπt : π.toAlgebraHom t = 0 := by
    simp only [t, map_sum, map_mul, π_kLift hev]
    exact sum_kElem_mul_eq_zero T a c
  obtain ⟨s, hs, hst⟩ := hπ.ker_zero t ht hπt
  have hte : (ev (T.v₀ a)).val * t * (ev (T.v₂ c)).val = t := by
    simp only [t, Finset.mul_sum, Finset.sum_mul, kLift]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [← mul_assoc, (ev (T.v₀ a)).idem]
    rw [mul_assoc _ _ (ev (T.v₂ c)).val, (ev (T.v₂ c)).idem]
  let s' := (ev (T.v₀ a)).val * s * (ev (T.v₂ c)).val
  have hs' : s' ∈ L.grading (-1) := by
    simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (ev (T.v₀ a)).mem_zero hs)
      (ev (T.v₂ c)).mem_zero
  have hds' : L.d s' = t := by
    have h1 : L.d ((ev (T.v₀ a)).val * s) = (ev (T.v₀ a)).val * L.d s := by
      rw [L.leibniz 0 (-1) _ _ (ev (T.v₀ a)).mem_zero hs, (ev (T.v₀ a)).d_eq_zero]; simp
    have h2 := L.leibniz (0 + -1) 0 _ _
      (SetLike.mul_mem_graded (ev (T.v₀ a)).mem_zero hs) (ev (T.v₂ c)).mem_zero
    rw [(ev (T.v₂ c)).d_eq_zero, mul_zero, smul_zero, add_zero, h1, hst] at h2
    exact h2.trans hte
  have hwin : s' ∈ windowSub L (((2 : Fin 3) : ℤ) - ((0 : Fin 3) : ℤ)) :=
    mem_windowSub_of_mem (n := -1) (by simp) hs'
  let S : (dga L).A := singleW 0 2 hwin
  have hS : S ∈ (dga L).grading (-1) := fun i j ↦ by
    change Matrix.single (0 : Fin 3) 2 s' i j ∈ L.grading (-1)
    rw [Matrix.single_apply]; split_ifs
    · exact hs'
    · exact zero_mem _
  have hεS : (idem 0 (ev (T.v₀ a))).val * S = S := by
    apply Subtype.ext
    change Matrix.single 0 0 (ev (T.v₀ a)).val * Matrix.single (0 : Fin 3) 2 s' =
      Matrix.single (0 : Fin 3) 2 s'
    rw [Matrix.single_mul_single_same]
    simp only [s', ← mul_assoc, (ev (T.v₀ a)).idem]
  have hsum : ∑ b, kMat hπ ev 0 1 (T.f₁ a b) * kMat hπ ev 1 2 (T.f₂ b c) = (dga L).d S := by
    apply Subtype.ext
    ext i j
    change mat (∑ b, kMat hπ ev 0 1 (T.f₁ a b) * kMat hπ ev 1 2 (T.f₂ b c)) i j =
      L.d (Matrix.single (0 : Fin 3) 2 s' i j)
    have hm : mat (∑ b, kMat hπ ev 0 1 (T.f₁ a b) * kMat hπ ev 1 2 (T.f₂ b c)) =
        ∑ b, mat (kMat hπ ev 0 1 (T.f₁ a b)) * mat (kMat hπ ev 1 2 (T.f₂ b c)) := by
      rw [mat_sum]
      simp only [mat_mul]
    rw [hm]
    simp only [mat_kMat 0 1 (by decide), mat_kMat 1 2 (by decide), Matrix.single_mul_single_same,
      Matrix.sum_apply, Matrix.single_apply]
    split_ifs
    · rw [hds']
    · simp_all
  have h1 : ∀ b, kMat hπ ev 0 1 (T.f₁ a b) * kMat hπ ev 1 2 (T.f₂ b c) ∈ (dga L).grading 0 :=
    fun b ↦ by
      simpa using SetLike.mul_mem_graded (kMat_mem 0 1 (by decide) (T.f₁ a b))
        (kMat_mem 1 2 (by decide) (T.f₂ b c))
  have h2 : ∀ b, (dga L).d (kMat hπ ev 0 1 (T.f₁ a b) * kMat hπ ev 1 2 (T.f₂ b c)) = 0 := fun b ↦ by
    rw [(dga L).leibniz 0 0 _ _ (kMat_mem 0 1 (by decide) (T.f₁ a b))
      (kMat_mem 1 2 (by decide) (T.f₂ b c)), d_kMat hL 0 1 (by decide), d_kMat hL 1 2 (by decide)]
    simp
  have h3 : ∀ b, (idem 0 (ev (T.v₀ a))).val * (kMat hπ ev 0 1 (T.f₁ a b) *
      kMat hπ ev 1 2 (T.f₂ b c)) = kMat hπ ev 0 1 (T.f₁ a b) * kMat hπ ev 1 2 (T.f₂ b c) :=
    fun b ↦ by rw [← mul_assoc, idem_mul_kMat 0 1 (by decide)]
  have hcomp : ∀ b, kMap hL hπ ev 1 2 (by decide) (T.f₂ b c) ≫
      kMap hL hπ ev 0 1 (by decide) (T.f₁ a b) =
      (toDerivedCategory' (dga L)).map (idemMul (idem 0 (ev (T.v₀ a))) (idem 2 (ev (T.v₂ c)))
        _ (h1 b) (h2 b) (h3 b)) := fun b ↦ by
    rw [kMap, kMap, ← Functor.map_comp, idemMul_comp_idemMul]
  rw [Finset.sum_congr rfl fun b _ ↦ hcomp b, ← Functor.map_sum,
    idemMul_sum _ _ h1 h2 h3 (sum_mem fun b _ ↦ h1 b)
      (by rw [map_sum]; exact Finset.sum_eq_zero fun b _ ↦ h2 b)
      (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ h3 b),
    idemMul_congr hsum _ _ _ (by rw [← hsum]; exact sum_mem fun b _ ↦ h1 b)
      (by rw [← hsum]; rw [map_sum]; exact Finset.sum_eq_zero fun b _ ↦ h2 b)
      (by rw [← hsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ h3 b),
    map_idemMul_d _ _ hS hεS]

section Transport

variable {ev} (hev : ∀ v, π.toAlgebraHom (ev v).val = relationVertex k v)
  (M : DifferentialGradedModule.{u, u, u} L) (q : ℤ)

include hev in
lemma idemAct_ev (v : Vertex) : idemAct (M := M) (q := q) (ev v) =
    h0Act hL hπ M q (relationVertex k v) :=
  (h0Act_eq hL hπ M q _ (ev v).mem_zero (hev v)).symm

include hev in
/-- The cohomology classes of the components of a map out of `P_r`. -/
def testPhi (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex)
    (x : testP ev r v ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) :
    ∀ s, (cohARep hL hπ M q).X (v s) := fun s ↦
  cohARepMk (vtxClass M q r (ev (v s)) (biproduct.ι (fun s ↦ vtxObj r (ev (v s))) s ≫ x))
    (by rw [← idemAct_ev hL hπ hev]; exact idemAct_vtxClass _)

variable {hev M q}

lemma testPhi_apply (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex) (x) (s : I) :
    (testPhi hL hπ hev M q r v x s).1 =
      vtxClass M q r (ev (v s)) (biproduct.ι (fun s ↦ vtxObj r (ev (v s))) s ≫ x) := rfl

lemma testPhi_injective (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex) :
    Function.Injective (testPhi hL hπ hev M q r v) := fun _ _ h ↦
  biproduct.hom_ext' _ _ fun s ↦ vtxClass_injective (congrArg Subtype.val (congrFun h s))

lemma testPhi_surjective (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex) :
    Function.Surjective (testPhi hL hπ hev M q r v) := by
  intro z
  have hz : ∀ s, ∃ α, vtxClass M q r (ev (v s)) α = (z s).1 := fun s ↦
    exists_vtxClass _ (by rw [idemAct_ev hL hπ hev]; exact cohARep_fix (z s))
  choose α hα using hz
  exact ⟨biproduct.desc α, funext fun s ↦ cohARep_ext (by rw [testPhi_apply, biproduct.ι_desc, hα])⟩

lemma testPhi_add (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex) (x y) :
    testPhi hL hπ hev M q r v (x + y) = testPhi hL hπ hev M q r v x + testPhi hL hπ hev M q r v y :=
  funext fun s ↦ cohARep_ext (by
    rw [testPhi_apply, Preadditive.comp_add, vtxClass_add]
    rfl)

lemma testPhi_zero (r : Fin 3) {I : Type} [Fintype I] (v : I → Vertex) :
    testPhi hL hπ hev M q r v 0 = 0 := by
  have h := testPhi_add hL hπ (hev := hev) (M := M) (q := q) r v 0 0
  rw [add_zero] at h
  exact (left_eq_add.1 h)

lemma testPhi_matrix (r r' : Fin 3) (hr : r ≤ r') {I I' : Type} [Fintype I] [Fintype I']
    (v : I → Vertex) (v' : I' → Vertex) (F : ∀ a b, KLinMap k m₀ (v a) (v' b))
    (x : testP ev r v ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) (b : I') :
    testPhi hL hπ hev M q r' v' (biproduct.matrix (fun b a ↦ kMap hL hπ ev r r' hr (F a b)) ≫ x) b =
      ∑ a, KLinMap.eval (cohARep hL hπ M q).toKRep (F a b) (testPhi hL hπ hev M q r v x a) := by
  classical
  apply cohARep_ext
  have hx : x = biproduct.desc fun a ↦ biproduct.ι (fun s ↦ vtxObj r (ev (v s))) a ≫ x :=
    biproduct.hom_ext' _ _ fun a ↦ by rw [biproduct.ι_desc]
  rw [testPhi_apply, biproduct.ι_matrix_assoc]
  conv_lhs => rw [hx, biproduct.lift_desc]
  erw [Submodule.coe_sum]
  rw [← vtxClassHom_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [eval_cohARep, vtxClassHom_apply, kMap, vtxClass_idemMul _ _ _ (kMat_mul_idem r r' hr (F a b))]
  have hm : mat (kMat hπ ev r r' (F a b)) r r' = kLift hπ ev (F a b) := by
    rw [mat_kMat r r' hr, Matrix.single_apply]; simp
  have := h0Act_eq hL hπ M q (kElem k (F a b)) (kLift_mem hπ ev (F a b)) (π_kLift hev (F a b))
  rw [testPhi_apply]
  simp only [hm] at *
  rw [this]

lemma testPhi_testA (T : ThreeTermKTest k m₀)
    (x : testP ev 0 T.v₀ ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) :
    testPhi hL hπ hev M q 1 T.v₁ (testA hL hπ ev T ≫ x) =
      T.eval₁ (cohARep hL hπ M q).toKRep (testPhi hL hπ hev M q 0 T.v₀ x) :=
  funext fun b ↦ testPhi_matrix hL hπ 0 1 (by decide) T.v₀ T.v₁ T.f₁ x b

lemma testPhi_testB (T : ThreeTermKTest k m₀)
    (y : testP ev 1 T.v₁ ⟶ (toDerivedCategory' (dga L)).obj (rowsShift M q)) :
    testPhi hL hπ hev M q 2 T.v₂ (testB hL hπ ev T ≫ y) =
      T.eval₂ (cohARep hL hπ M q).toKRep (testPhi hL hπ hev M q 1 T.v₁ y) :=
  funext fun c ↦ testPhi_matrix hL hπ 1 2 (by decide) T.v₁ T.v₂ (fun b c ↦ T.f₂ b c) y c

variable (T : ThreeTermKTest k m₀)

include hev

lemma injAt_iff : InjAt (testA hL hπ ev T) ((toDerivedCategory' (dga L)).obj (rowsShift M q)) ↔
    Function.Injective (T.eval₁ (cohARep hL hπ M q).toKRep) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h z hz
    obtain ⟨x, rfl⟩ := testPhi_surjective hL hπ (hev := hev) (M := M) (q := q) 0 T.v₀ z
    have h1 := h x (testPhi_injective hL hπ 1 T.v₁ ((testPhi_testA hL hπ T x).trans
      (hz.trans (testPhi_zero hL hπ 1 T.v₁).symm)))
    exact (congrArg _ h1).trans (testPhi_zero hL hπ 0 T.v₀)
  · intro h x hx
    have h1 := h (testPhi hL hπ hev M q 0 T.v₀ x) ((testPhi_testA hL hπ T x).symm.trans
      ((congrArg _ hx).trans (testPhi_zero hL hπ 1 T.v₁)))
    exact testPhi_injective hL hπ 0 T.v₀ (h1.trans (testPhi_zero hL hπ 0 T.v₀).symm)

lemma midAt_iff : MidAt (testA hL hπ ev T) (testB hL hπ ev T)
      ((toDerivedCategory' (dga L)).obj (rowsShift M q)) ↔
    T.IsExactAtMid (cohARep hL hπ M q).toKRep := by
  constructor
  · intro h
    apply le_antisymm
    · rintro y ⟨z, rfl⟩
      rw [ LinearMap.mem_ker, ← LinearMap.comp_apply, T.eval₂_comp_eval₁, LinearMap.zero_apply]
    · intro y' hy'
      obtain ⟨y, rfl⟩ := testPhi_surjective hL hπ (hev := hev) (M := M) (q := q) 1 T.v₁ y'
      obtain ⟨x, rfl⟩ := h y (testPhi_injective hL hπ 2 T.v₂ ((testPhi_testB hL hπ T y).trans
        ((LinearMap.mem_ker.1 hy').trans (testPhi_zero hL hπ 2 T.v₂).symm)))
      exact ⟨_, (testPhi_testA hL hπ T x).symm⟩
  · intro h y hy
    have h1 := testPhi_testB hL hπ (hev := hev) T y
    rw [hy, testPhi_zero] at h1
    have hy' := (LinearMap.mem_ker (f := T.eval₂ (cohARep hL hπ M q).toKRep)
      (y := testPhi hL hπ hev M q 1 T.v₁ y)).2 h1.symm
    rw [← h] at hy'
    obtain ⟨z, hz⟩ := hy'
    obtain ⟨x, rfl⟩ := testPhi_surjective hL hπ (hev := hev) (M := M) (q := q) 0 T.v₀ z
    exact ⟨x, testPhi_injective hL hπ 1 T.v₁ ((testPhi_testA hL hπ T x).trans hz).symm⟩

lemma surjAt_iff : SurjAt (testB hL hπ ev T) ((toDerivedCategory' (dga L)).obj (rowsShift M q)) ↔
    Function.Surjective (T.eval₂ (cohARep hL hπ M q).toKRep) := by
  constructor
  · intro h w
    obtain ⟨z, rfl⟩ := testPhi_surjective hL hπ (hev := hev) (M := M) (q := q) 2 T.v₂ w
    obtain ⟨y, rfl⟩ := h z
    exact ⟨_, (testPhi_testB hL hπ T y).symm⟩
  · intro h z
    obtain ⟨y', hy'⟩ := h (testPhi hL hπ hev M q 2 T.v₂ z)
    obtain ⟨y, rfl⟩ := testPhi_surjective hL hπ (hev := hev) (M := M) (q := q) 1 T.v₁ y'
    exact ⟨y, testPhi_injective hL hπ 2 T.v₂ ((testPhi_testB hL hπ T y).trans hy').symm⟩

omit hev

end Transport

/-! ### The test objects and their right orthogonal -/

section Orth

variable {ev} (hev : ∀ v, π.toAlgebraHom (ev v).val = relationVertex k v)

/-- The test object of a three-term `K`-test. -/
def testTri (T : ThreeTermKTest k m₀) : TestTri (testA hL hπ ev T) (testB hL hπ ev T) :=
  TestTri.ofComp (testB_comp_testA hL T hev)

/-- The test object of the `t`-th test in `allKTests`. -/
abbrev testObj (t : KTestIdx) : derivedCategory' (dga L) :=
  (testTri hL hπ hev (allKTests k m₀ m₀_pos t)).T

lemma isCompactObject_testObj (t : KTestIdx) : IsCompactObject.{u} (testObj hL hπ hev t) := by
  let D := testTri hL hπ hev (allKTests k m₀ m₀_pos t)
  have hE : IsCompactObject.{u} D.E :=
    isCompactObject_obj₃ _ D.hT₁ (isCompactObject_testP ev 1 _) (isCompactObject_testP ev 0 _)
  exact isCompactObject_obj₃ _ D.hT₂ (isCompactObject_shift (isCompactObject_testP ev 2 _) 1) hE

/-- Objects isomorphic to a shift of a test object. -/
def testShifts : ObjectProperty (derivedCategory' (dga L)) := fun X ↦
  ∃ (t : KTestIdx) (n : ℤ), Nonempty (X ≅ (testObj hL hπ hev t)⟦n⟧)

instance : (testShifts hL hπ hev).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun _ ⟨t, n, ⟨e⟩⟩ ↦ ⟨t, n + m, ⟨(CategoryTheory.shiftFunctor _ m).mapIso e ≪≫
    ((shiftFunctorAdd' (derivedCategory' (dga L)) n m (n + m) rfl).app _).symm⟩⟩⟩

/-- **The right orthogonal of all shifts of the test objects.** -/
def testOrth : ObjectProperty (derivedCategory' (dga L)) := (testShifts hL hπ hev).rightOrthogonal

instance : (testOrth hL hπ hev).IsTriangulated := by unfold testOrth; infer_instance

instance : (testOrth hL hπ hev).IsClosedUnderIsomorphisms := by unfold testOrth; infer_instance

variable {hL hπ hev}

lemma testOrth_iff (Z : derivedCategory' (dga L)) :
    testOrth hL hπ hev Z ↔
      ∀ (t : KTestIdx) (n : ℤ), Subsingleton ((testObj hL hπ hev t)⟦n⟧ ⟶ Z) := by
  constructor
  · intro h t n
    exact ⟨fun f g ↦ (h f ⟨t, n, ⟨Iso.refl _⟩⟩).trans (h g ⟨t, n, ⟨Iso.refl _⟩⟩).symm⟩
  · rintro h X f ⟨t, n, ⟨e⟩⟩
    rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, Subsingleton.elim (e.inv ≫ f) 0,
      comp_zero]

variable (M : DifferentialGradedModule.{u, u, u} L)

/-- `Q(rows M)[q] ≅ Q(rows(M)[q])`. -/
abbrev rowsShiftIso (q : ℤ) :
    ((toDerivedCategory' (dga L)).obj (rowsMod M))⟦q⟧ ≅
      (toDerivedCategory' (dga L)).obj (rowsShift M q) :=
  (toDerivedShiftIso (rowsMod M) q).symm

/-- **Test orthogonality of `rows M` is middle exactness of all tests on all cohomology
representations of `M`.** -/
theorem testOrth_rowsMod_iff :
    testOrth hL hπ hev ((toDerivedCategory' (dga L)).obj (rowsMod M)) ↔
      ∀ (q : ℤ) (t : KTestIdx),
        (allKTests k m₀ m₀_pos t).IsExactAtMid (cohARep hL hπ M q).toKRep := by
  rw [testOrth_iff]
  constructor
  · intro h q t
    exact (midAt_iff hL hπ (hev := hev) (M := M) (q := q) _).1
      (((testTri hL hπ hev _).midAt (h t) q).of_iso (rowsShiftIso M q))
  · intro h t n
    have hse : ∀ q, (allKTests k m₀ m₀_pos t).IsShortExact (cohARep hL hπ M q).toKRep := fun q ↦ by
      obtain ⟨Lv, _, _, ⟨e⟩⟩ := (isMatrixDiag_iff_allKTests_exact m₀_pos _).2 fun t ↦ h q t
      exact isShortExact_of_iso _ e (allKTests_shortExact_matrixDiag m₀_pos Lv t)
    refine (testTri hL hπ hev _).orth (fun q ↦ ⟨?_, ?_, ?_⟩) n
    · exact ((injAt_iff hL hπ (hev := hev) (M := M) (q := q) _).2 (hse q).1).of_iso (rowsShiftIso M q).symm
    · exact ((midAt_iff hL hπ (hev := hev) (M := M) (q := q) _).2 (hse q).2.2).of_iso (rowsShiftIso M q).symm
    · exact ((surjAt_iff hL hπ (hev := hev) (M := M) (q := q) _).2 (hse q).2.1).of_iso (rowsShiftIso M q).symm

end Orth


end TestObjects

end GorensteinSymmetry.Part4
