module

public import GorensteinSymmetry.DG.TriangleHom
public import GorensteinSymmetry.Part4.TruncationGeneration
public import GorensteinSymmetry.Part4.WindowJ

/-! # The kernel of the window localization

For the window `B = Window.dga L`, let `P_h = e_h B` be the layer summands and
`f_a : P_{a+1} ⟶ P_a` the links (left multiplication by `E_{a,a+1}(1)`). The cokernels
`K_a = coker f_a` give the presilting object `P = K_0 ⊕ K_1[1]` of `ker π`, and an object of
`D(B)` is right orthogonal to all shifts of `P` exactly when the links induce isomorphisms
`H^q(Z e_a) ≅ H^q(Z e_{a+1})`. Such objects lie in the image of `j`
(`mem_essImage_jFun_of_orthogonal`), by the truncation criterion of
`TruncationGeneration`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 DirectedStructure

universe u

variable {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k}

/-! ### Unit entries of the window -/

namespace Window

lemma one_mem_windowSub_of_le {a b : Fin 3} (hab : a ≤ b) :
    (1 : L.A) ∈ windowSub L ((b : ℤ) - a) :=
  windowSub_mono (by have : (a : ℕ) ≤ b := hab; omega) one_mem_windowSub

/-- The unit entry `E_{ab}(1)` of the window, for `a ≤ b`. -/
def ent (a b : Fin 3) (hab : a ≤ b) : (dga L).A := singleW a b (one_mem_windowSub_of_le hab)

lemma mat_ent (a b : Fin 3) (hab : a ≤ b) :
    mat (ent a b hab : (dga L).A) = Matrix.single a b 1 := rfl

lemma ent_mul_ent (a b c : Fin 3) (hab : a ≤ b) (hbc : b ≤ c) :
    (ent a b hab : (dga L).A) * ent b c hbc = ent a c (hab.trans hbc) := by
  apply Subtype.ext
  change Matrix.single a b (1 : L.A) * Matrix.single b c 1 = Matrix.single a c 1
  rw [Matrix.single_mul_single_same, mul_one]

lemma ent_mul_ent_of_ne {a b c d : Fin 3} (hab : a ≤ b) (hcd : c ≤ d) (hbc : b ≠ c) :
    (ent a b hab : (dga L).A) * ent c d hcd = 0 := by
  apply Subtype.ext
  change Matrix.single a b (1 : L.A) * Matrix.single c d 1 = 0
  exact Matrix.single_mul_single_of_ne (1 : L.A) a b c hbc 1

lemma ent_mem (a b : Fin 3) (hab : a ≤ b) : (ent a b hab : (dga L).A) ∈ (dga L).grading 0 :=
  fun i j ↦ by
    change Matrix.single a b (1 : L.A) i j ∈ L.grading 0
    rw [Matrix.single_apply]
    split_ifs
    · exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _

lemma d_one' : L.d 1 = 0 := by
  have h1 : (1 : L.A) ∈ L.grading 0 := SetLike.GradedOne.one_mem
  simpa using L.leibniz 0 0 (1 : L.A) 1 h1 h1

lemma d_ent (a b : Fin 3) (hab : a ≤ b) : (dga L).d (ent a b hab) = 0 := by
  apply Subtype.ext
  ext i j
  change L.d (Matrix.single a b (1 : L.A) i j) = 0
  rw [Matrix.single_apply]
  split_ifs
  · exact d_one'
  · exact map_zero _

/-- The `(i, j)` entry of `E_{ab}(1) * x`. -/
lemma mat_ent_mul_apply (a b : Fin 3) (hab : a ≤ b) (x : (dga L).A) (i j : Fin 3) :
    mat (ent a b hab * x) i j = if i = a then mat x b j else 0 := by
  rw [mat_mul, mat_ent]
  split_ifs with hi
  · subst hi; simp
  · simp [hi]

/-- The `(i, j)` entry of `x * E_{ab}(1)`. -/
lemma mat_mul_ent_apply (a b : Fin 3) (hab : a ≤ b) (x : (dga L).A) (i j : Fin 3) :
    mat (x * ent a b hab) i j = if j = b then mat x i a else 0 := by
  rw [mat_mul, mat_ent]
  split_ifs with hj
  · subst hj; simp
  · simp [hj]

lemma isConnective_dga (hL : IsConnective L) : IsConnective (dga L) := fun n hn ↦ by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [Submodule.mem_bot]
  apply Subtype.ext
  ext i j
  exact hL.eq_zero_of_pos hn (hx i j)

end Window

open Window

/-! ### Layer summands and links -/

section Idem

variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- Left multiplication by a closed degree-`0` element, on the regular module. -/
def lmul (b : C.A) (hb : b ∈ C.grading 0) (hd : C.d b = 0) :
    regularModule C ⟶ regularModule C where
  toFun := LinearMap.mulLeft k b
  map_smul x a := by
    change b * (x * a) = b * x * a
    rw [mul_assoc]
  map_grading n x hx := by
    have := SetLike.mul_mem_graded hb hx
    simpa using this
  map_d := LinearMap.ext fun x ↦ by
    change b * C.d x = C.d (b * x)
    symm
    induction x using DirectSum.Decomposition.inductionOn C.grading with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | @homogeneous n x =>
      rw [C.leibniz 0 n _ _ hb x.2, hd]
      simp

/-- Left multiplication by a closed idempotent of degree `0`. -/
abbrev idemLmul (ε : DGIdem C) : regularModule C ⟶ regularModule C :=
  Part4.lmul ε.val ε.mem_zero ε.d_eq_zero

lemma idemLmul_idem (ε : DGIdem C) : idemLmul ε ≫ idemLmul ε = idemLmul ε :=
  Hom.ext (LinearMap.ext fun x ↦ by
    change ε.val * (ε.val * x) = ε.val * x
    rw [← mul_assoc, ε.idem])

/-- The summand `ε B` of the regular module. -/
abbrev idemObj (ε : DGIdem C) : DifferentialGradedModule.{u, u, u} C :=
  fixObj (idemLmul ε)

lemma mem_idemObj_iff (ε : DGIdem C) (x : C.A) :
    x ∈ (𝟙 _ - idemLmul ε).ker ↔ ε.val * x = x :=
  mem_fix_iff (idemLmul ε) x

end Idem

section Layers

variable (L)

/-- The layer idempotent `e_h = E_hh(1)`. -/
abbrev layerIdem (h : Fin 3) : DGIdem (dga L) :=
  ⟨ent h h le_rfl, ent_mul_ent h h h le_rfl le_rfl, ent_mem h h le_rfl, d_ent h h le_rfl⟩

/-- Left multiplication by the layer idempotent `e_h`. -/
abbrev lmulE (h : Fin 3) : regularModule (dga L) ⟶ regularModule (dga L) := idemLmul (layerIdem L h)

lemma lmulE_idem (h : Fin 3) : lmulE L h ≫ lmulE L h = lmulE L h := idemLmul_idem (layerIdem L h)

/-- The layer summand `P_h = e_h B`. -/
abbrev layer (h : Fin 3) : DifferentialGradedModule.{u, u, u} (dga L) := idemObj (layerIdem L h)

variable {L}

lemma mem_layer_iff (h : Fin 3) (x : (dga L).A) :
    x ∈ (𝟙 _ - lmulE L h).ker ↔ ent h h le_rfl * x = x :=
  mem_fix_iff (lmulE L h) x

/-- Elements of `P_h` have their nonzero entries in row `h`. -/
lemma mat_layer_eq_zero {h : Fin 3} (x : (layer L h).M) {i : Fin 3} (hi : i ≠ h) (j : Fin 3) :
    mat x.1 i j = 0 := by
  have hx : ent h h le_rfl * x.1 = x.1 := (mem_layer_iff h x.1).1 x.2
  rw [← hx, mat_ent_mul_apply]; simp [hi]

lemma layer_ext {h : Fin 3} {x y : (layer L h).M} (hxy : ∀ j, mat x.1 h j = mat y.1 h j) :
    x = y := by
  apply Subtype.ext; apply Subtype.ext
  ext i j
  by_cases hi : i = h
  · subst hi; exact hxy j
  · change mat x.1 i j = mat y.1 i j
    rw [mat_layer_eq_zero x hi, mat_layer_eq_zero y hi]

variable (L)

/-- The link `f_a : P_{a+1} ⟶ P_a`, left multiplication by `E_{a,a+1}(1)`. -/
def link (a : Fin 2) : layer L a.succ ⟶ layer L a.castSucc where
  toFun :=
    { toFun := fun x ↦ ⟨ent a.castSucc a.succ (Fin.castSucc_le_succ a) * x.1, by
        rw [mem_layer_iff, ← mul_assoc, ent_mul_ent]⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (mul_smul_comm c _ x.1) }
  map_smul x a := Subtype.ext (by
    change _ * (x.1 * a) = _ * x.1 * a
    rw [mul_assoc])
  map_grading n x hx := by
    have := SetLike.mul_mem_graded (ent_mem a.castSucc a.succ (Fin.castSucc_le_succ a)) hx
    rw [zero_add] at this
    exact this
  map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun
    (lmul _ (ent_mem a.castSucc a.succ (Fin.castSucc_le_succ a))
      (d_ent a.castSucc a.succ (Fin.castSucc_le_succ a))).map_d x.1)

variable {L}

lemma link_apply (a : Fin 2) (x : (layer L a.succ).M) :
    ((link L a).toFun x).1 = ent a.castSucc a.succ (Fin.castSucc_le_succ a) * x.1 := rfl

lemma link_injective (a : Fin 2) : Function.Injective (link L a).toFun := by
  intro x y hxy
  refine layer_ext fun j ↦ ?_
  have := congrArg (fun z : (layer L a.castSucc).M ↦ mat z.1 a.castSucc j) hxy
  simpa [link_apply, mat_ent_mul_apply] using this

variable (L)

/-- The cokernel `K_a` of the link `f_a`. -/
abbrev kern (a : Fin 2) : DifferentialGradedModule.{u, u, u} (dga L) := (link L a).cokernelObj

/-- The distinguished triangle `P_{a+1} ⟶ P_a ⟶ K_a ⟶ P_{a+1}[1]`. -/
lemma exists_distTriang_link (a : Fin 2) :
    ∃ δ, Triangle.mk ((toDerivedCategory' (dga L)).map (link L a))
      ((toDerivedCategory' (dga L)).map (link L a).cokernelπ) δ ∈
        distTriang (derivedCategory' (dga L)) :=
  exists_distTriang_of_toFun _ _ (link_injective a) (Submodule.mkQ_surjective _)
    (fun y ↦ by
      change Submodule.Quotient.mk y = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      rfl)

end Layers


/-! ### Maps out of a layer -/

section IdemMaps

variable {C : DifferentialGradedAlgebra.{u, u} k} (X : DifferentialGradedModule.{u, u, u} C)

/-- The Leibniz rule for an arbitrary element of the window acting on a homogeneous element. -/
lemma d_smul_of_mem {n : ℤ} {y : X.M} (hy : y ∈ X.grading n) (b : C.A) :
    X.d (MulOpposite.op b • y) =
      MulOpposite.op b • X.d y + (n.negOnePow : ℤ) • (MulOpposite.op (C.d b) • y) := by
  induction b using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add b c hb hc =>
    simp only [MulOpposite.op_add, add_smul, map_add, hb, hc, smul_add]
    abel
  | @homogeneous m b => exact X.leibniz n m y b.1 hy b.2

variable (ε : DGIdem C)

/-- The generator `ε` of `ε B`. -/
def idemGen : (idemObj ε).M := ⟨ε.val, by rw [mem_idemObj_iff ε, ε.idem]⟩

lemma idemGen_smul (p : (idemObj ε).M) : MulOpposite.op p.1 • idemGen ε = p := by
  apply Subtype.ext
  change ε.val * p.1 = p.1
  exact (mem_idemObj_iff ε p.1).1 p.2

lemma d_idemGen : (idemObj ε).d (idemGen ε) = 0 := Subtype.ext ε.d_eq_zero

variable {X ε}

/-- The map `ε B ⟶ X`, `p ↦ x p`, of a degree-`0` cycle `x`; it sends `ε` to `x` when
`x ε = x`. -/
def idemHom (ε : DGIdem C) (x : X.M) (hx : x ∈ X.grading 0) (hd : X.d x = 0) : idemObj ε ⟶ X where
  toFun :=
    { toFun := fun p ↦ MulOpposite.op p.1 • x
      map_add' := fun p q ↦ by
        change MulOpposite.op (p.1 + q.1) • x = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c p ↦ by
        change MulOpposite.op (c • p.1) • x = c • (MulOpposite.op p.1 • x)
        rw [MulOpposite.op_smul, smul_assoc] }
  map_smul p a := by
    change MulOpposite.op (p.1 * a) • x = MulOpposite.op a • MulOpposite.op p.1 • x
    rw [MulOpposite.op_mul, mul_smul]
  map_grading n p hp := by
    have := X.smul_mem 0 n x p.1 hx hp
    rwa [zero_add] at this
  map_d := by
    ext p
    change MulOpposite.op (C.d p.1) • x = X.d (MulOpposite.op p.1 • x)
    rw [d_smul_of_mem X hx, hd, smul_zero, zero_add, Int.negOnePow_zero]
    simp

lemma idemHom_apply (x : X.M) (hx hd) (p : (idemObj ε).M) :
    (idemHom ε x hx hd).toFun p = MulOpposite.op p.1 • x := rfl

lemma idemHom_gen (x : X.M) (hx hd) (he : MulOpposite.op ε.val • x = x) :
    (idemHom (X := X) ε x hx hd).toFun (idemGen ε) = x := he

lemma mem_zero_of_idem (φ : idemObj ε ⟶ X) : φ.toFun (idemGen ε) ∈ X.grading 0 :=
  φ.map_grading 0 (idemGen ε) ε.mem_zero

lemma d_of_idem (φ : idemObj ε ⟶ X) : X.d (φ.toFun (idemGen ε)) = 0 := by
  have := LinearMap.congr_fun φ.map_d (idemGen ε)
  change φ.toFun ((idemObj ε).d (idemGen ε)) = X.d (φ.toFun (idemGen ε)) at this
  rw [← this, d_idemGen, map_zero]

lemma fix_of_idem (φ : idemObj ε ⟶ X) :
    MulOpposite.op ε.val • φ.toFun (idemGen ε) = φ.toFun (idemGen ε) := by
  rw [← φ.map_smul]
  congr 1
  exact idemGen_smul ε (idemGen ε)

lemma eq_idemHom (φ : idemObj ε ⟶ X) : φ = idemHom ε _ (mem_zero_of_idem φ) (d_of_idem φ) :=
  Hom.ext (LinearMap.ext fun p ↦ by
    rw [idemHom_apply, ← φ.map_smul, idemGen_smul])

variable (ε) in
lemma leftOrthogonal_idem :
    (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj (idemObj ε)) := by
  intro Y f hY
  have hret : (toHomotopyCategory C).map (𝟙 _ - idemLmul ε).kernelι ≫
      (toHomotopyCategory C).map (fixRetr (idemLmul_idem ε)) = 𝟙 _ := by
    rw [← Functor.map_comp, fix_retract, CategoryTheory.Functor.map_id]
  have h0 := leftOrthogonal_acyclic_toHomotopyCategory_regularModule C
    ((toHomotopyCategory C).map (fixRetr (idemLmul_idem ε)) ≫ f) hY
  rw [← Category.id_comp f, ← hret, Category.assoc, h0, comp_zero]

variable (ε) in
/-- Every map `ε B ⟶ X` in `D(B)` comes from a cycle of `X ε` of degree `0`. -/
lemma exists_idemHom
    (α : (toDerivedCategory' C).obj (idemObj ε) ⟶ (toDerivedCategory' C).obj X) :
    ∃ (x : X.M) (hx : x ∈ X.grading 0) (hd : X.d x = 0) (_ : MulOpposite.op ε.val • x = x),
      α = (toDerivedCategory' C).map (idemHom ε x hx hd) := by
  obtain ⟨β, rfl⟩ := (bijective_q_map_of_leftOrthogonal (leftOrthogonal_idem ε) _).2 α
  obtain ⟨φ, rfl⟩ := (toHomotopyCategory C).map_surjective β
  exact ⟨_, _, _, fix_of_idem φ,
    congrArg (fun ψ ↦ (toDerivedCategory' C).map ψ) (eq_idemHom φ)⟩

variable (ε) in
/-- The homotopy between the maps of two cycles differing by a boundary. -/
def idemHomotopy (x x' : X.M) (hx hd hx' hd') (y : X.M)
    (hy : y ∈ X.grading (-1)) (hxy : x - x' = X.d y) :
    Homotopy (idemHom ε x hx hd) (idemHom ε x' hx' hd') where
  toLinearMap :=
    { toFun := fun p ↦ MulOpposite.op p.1 • y
      map_add' := fun p q ↦ by
        change MulOpposite.op (p.1 + q.1) • y = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun a p ↦ by
        change MulOpposite.op (p.1 * a.unop) • y = a • (MulOpposite.op p.1 • y)
        rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul] }
  map_grading n p hp := by
    have := X.smul_mem (-1) n y p.1 hy hp
    change MulOpposite.op p.1 • y ∈ X.grading (n - 1)
    rwa [show -1 + n = n - 1 by omega] at this
  homotopy_eq p := by
    change MulOpposite.op p.1 • x - MulOpposite.op p.1 • x' =
      X.d (MulOpposite.op p.1 • y) + MulOpposite.op (C.d p.1) • y
    rw [d_smul_of_mem X hy, ← smul_sub, hxy]
    simp

variable (ε) in
/-- Two cycles give the same map `ε B ⟶ X` in `D(B)` iff they differ by a boundary in
`X ε`. -/
lemma idemHom_eq_iff (x x' : X.M) (hx hd hx' hd') (he : MulOpposite.op ε.val • x = x)
    (he' : MulOpposite.op ε.val • x' = x') :
    (toDerivedCategory' C).map (idemHom ε x hx hd) =
        (toDerivedCategory' C).map (idemHom ε x' hx' hd') ↔
      ∃ y ∈ X.grading (-1), MulOpposite.op ε.val • y = y ∧ x - x' = X.d y := by
  change (quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map _) =
    (quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map _) ↔ _
  rw [(bijective_q_map_of_leftOrthogonal (leftOrthogonal_idem ε) _).1.eq_iff,
    CategoryTheory.Quotient.functor_map_eq_iff]
  constructor
  · rintro ⟨H⟩
    refine ⟨H.toLinearMap (idemGen ε), ?_, ?_, ?_⟩
    · have := H.map_grading 0 (idemGen ε) ε.mem_zero
      simpa using this
    · rw [← H.toLinearMap.map_smul]
      congr 1
      exact idemGen_smul ε (idemGen ε)
    · have := H.homotopy_eq (idemGen ε)
      rw [idemHom_gen _ _ _ he, idemHom_gen _ _ _ he'] at this
      rw [this]
      have h0 : H.toLinearMap ((idemObj ε).d (idemGen ε)) = 0 := by
        rw [d_idemGen, map_zero]
      rw [h0, add_zero]
  · rintro ⟨y, hy, hye, hxy⟩
    exact ⟨idemHomotopy ε x x' hx hd hx' hd' y hy hxy⟩

end IdemMaps

section LayerMaps

variable {X : DifferentialGradedModule.{u, u, u} (dga L)}

/-! Layer versions. -/

/-- The map `P_h ⟶ X` of a degree-`0` cycle. -/
abbrev layerHom (h : Fin 3) (x : X.M) (hx : x ∈ X.grading 0) (hd : X.d x = 0) : layer L h ⟶ X :=
  idemHom (layerIdem L h) x hx hd

lemma layerHom_apply (h : Fin 3) (x : X.M) (hx hd) (p : (layer L h).M) :
    (layerHom h x hx hd).toFun p = MulOpposite.op p.1 • x := rfl

lemma exists_layerHom (h : Fin 3)
    (α : (toDerivedCategory' (dga L)).obj (layer L h) ⟶ (toDerivedCategory' (dga L)).obj X) :
    ∃ (x : X.M) (hx : x ∈ X.grading 0) (hd : X.d x = 0)
      (_ : MulOpposite.op (ent (L := L) h h le_rfl) • x = x),
      α = (toDerivedCategory' (dga L)).map (layerHom h x hx hd) :=
  exists_idemHom (layerIdem L h) α

lemma layerHom_eq_iff (h : Fin 3) (x x' : X.M) (hx hd hx' hd')
    (he : MulOpposite.op (ent (L := L) h h le_rfl) • x = x)
    (he' : MulOpposite.op (ent (L := L) h h le_rfl) • x' = x') :
    (toDerivedCategory' (dga L)).map (layerHom h x hx hd) =
        (toDerivedCategory' (dga L)).map (layerHom h x' hx' hd') ↔
      ∃ y ∈ X.grading (-1), MulOpposite.op (ent (L := L) h h le_rfl) • y = y ∧ x - x' = X.d y :=
  idemHom_eq_iff (layerIdem L h) x x' hx hd hx' hd' he he'

end LayerMaps

/-! ### Links on maps out of layers -/

section LinkMaps

variable {X : DifferentialGradedModule.{u, u, u} (dga L)}

lemma smul_ent_mem {n : ℤ} (a b : Fin 3) (hab : a ≤ b) {x : X.M} (hx : x ∈ X.grading n) :
    MulOpposite.op (ent (L := L) a b hab) • x ∈ X.grading n := by
  have := X.smul_mem n 0 x _ hx (ent_mem (L := L) a b hab)
  rwa [add_zero] at this

lemma d_smul_ent {n : ℤ} (a b : Fin 3) (hab : a ≤ b) {x : X.M} (hx : x ∈ X.grading n) :
    X.d (MulOpposite.op (ent (L := L) a b hab) • x) =
      MulOpposite.op (ent (L := L) a b hab) • X.d x := by
  rw [d_smul_of_mem X hx, d_ent, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]

lemma smul_ent_smul_ent (a b c : Fin 3) (hab : a ≤ b) (hbc : b ≤ c) (x : X.M) :
    MulOpposite.op (ent (L := L) b c hbc) • MulOpposite.op (ent (L := L) a b hab) • x =
      MulOpposite.op (ent (L := L) a c (hab.trans hbc)) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, ent_mul_ent]

/-- The link element `E_{a,a+1}(1)` acting on `X`. -/
abbrev linkSmul (a : Fin 2) (x : X.M) : X.M :=
  MulOpposite.op (ent (L := L) a.castSucc a.succ (Fin.castSucc_le_succ a)) • x

lemma link_comp_layerHom (a : Fin 2) (x : X.M) (hx hd) :
    link L a ≫ layerHom a.castSucc x hx hd =
      layerHom a.succ (linkSmul a x) (smul_ent_mem _ _ _ hx)
        (by rw [d_smul_ent _ _ _ hx, hd, smul_zero]) :=
  Hom.ext (LinearMap.ext fun p ↦ by
    change MulOpposite.op (ent _ _ _ * p.1) • x = MulOpposite.op p.1 • MulOpposite.op _ • x
    rw [MulOpposite.op_mul, mul_smul])

lemma fix_linkSmul (a : Fin 2) (x : X.M) :
    MulOpposite.op (ent (L := L) a.succ a.succ le_rfl) • linkSmul a x = linkSmul a x :=
  smul_ent_smul_ent _ _ _ _ _ x

variable (X) in
/-- The links induce a bijection `H^n(X e_a) ≅ H^n(X e_{a+1})`, stated on elements. -/
def LinkBij (a : Fin 2) (n : ℤ) : Prop :=
  (∀ z ∈ X.grading n, X.d z = 0 → MulOpposite.op (ent (L := L) a.succ a.succ le_rfl) • z = z →
    ∃ x ∈ X.grading n, X.d x = 0 ∧
      MulOpposite.op (ent (L := L) a.castSucc a.castSucc le_rfl) • x = x ∧
      ∃ w ∈ X.grading (n - 1), MulOpposite.op (ent (L := L) a.succ a.succ le_rfl) • w = w ∧
        z = linkSmul a x + X.d w) ∧
  (∀ x ∈ X.grading n, X.d x = 0 →
    MulOpposite.op (ent (L := L) a.castSucc a.castSucc le_rfl) • x = x →
    ∀ w ∈ X.grading (n - 1), MulOpposite.op (ent (L := L) a.succ a.succ le_rfl) • w = w →
      linkSmul a x = X.d w →
      ∃ v ∈ X.grading (n - 1),
        MulOpposite.op (ent (L := L) a.castSucc a.castSucc le_rfl) • v = v ∧ x = X.d v)

/-- **Precomposition with the link is bijective on maps to `X` iff the link is bijective on
the degree-`0` cohomology of the layers of `X`.** -/
theorem bijective_iff_linkBij (a : Fin 2) :
    Function.Bijective (fun α : (toDerivedCategory' (dga L)).obj (layer L a.castSucc) ⟶
        (toDerivedCategory' (dga L)).obj X ↦ (toDerivedCategory' (dga L)).map (link L a) ≫ α) ↔
      LinkBij X a 0 := by
  have hmap : ∀ (x : X.M) hx hd, (toDerivedCategory' (dga L)).map (link L a) ≫
      (toDerivedCategory' (dga L)).map (layerHom a.castSucc x hx hd) =
      (toDerivedCategory' (dga L)).map (layerHom a.succ (linkSmul a x) (smul_ent_mem _ _ _ hx)
        (by rw [d_smul_ent _ _ _ hx, hd, smul_zero])) := by
    intro x hx hd
    rw [← Functor.map_comp, link_comp_layerHom]
  have hm1 : (0 : ℤ) - 1 = -1 := by norm_num
  constructor
  · intro hb
    refine ⟨fun z hz hdz hez ↦ ?_, fun x hx hdx hex w hw hew hxw ↦ ?_⟩
    · obtain ⟨α, hα⟩ := hb.2 ((toDerivedCategory' _).map (layerHom a.succ z hz hdz))
      obtain ⟨x, hx, hdx, hex, rfl⟩ := exists_layerHom a.castSucc α
      change _ ≫ _ = _ at hα
      rw [hmap, layerHom_eq_iff _ _ _ _ _ _ _ (fix_linkSmul a x) hez] at hα
      obtain ⟨y, hy, hey, hxy⟩ := hα
      refine ⟨x, hx, hdx, hex, -y, by rw [hm1]; exact neg_mem hy, by rw [smul_neg, hey], ?_⟩
      rw [map_neg, ← hxy]
      abel
    · have h0 : (0 : X.M) ∈ X.grading 0 := zero_mem _
      have heq := hb.1 (a₁ := (toDerivedCategory' _).map (layerHom a.castSucc x hx hdx))
        (a₂ := (toDerivedCategory' _).map (layerHom a.castSucc 0 h0 (map_zero _))) (by
          change _ ≫ _ = _ ≫ _
          rw [hmap, hmap]
          refine (layerHom_eq_iff _ _ _ _ _ _ _ (fix_linkSmul a x) (fix_linkSmul a 0)).2
            ⟨w, by rwa [← hm1], hew, ?_⟩
          have : linkSmul a (0 : X.M) = 0 := smul_zero _
          rw [this, sub_zero]
          exact hxw)
      obtain ⟨v, hv, hev, hxv⟩ := (layerHom_eq_iff _ _ _ _ _ _ _ hex (smul_zero _)).1 heq
      exact ⟨v, by rw [hm1]; exact hv, hev, by rw [← hxv, sub_zero]⟩
  · rintro ⟨hs, hi⟩
    refine ⟨fun α₁ α₂ h12 ↦ ?_, fun β ↦ ?_⟩
    · obtain ⟨x₁, hx₁, hd₁, he₁, rfl⟩ := exists_layerHom a.castSucc α₁
      obtain ⟨x₂, hx₂, hd₂, he₂, rfl⟩ := exists_layerHom a.castSucc α₂
      change _ ≫ _ = _ ≫ _ at h12
      rw [hmap, hmap, layerHom_eq_iff _ _ _ _ _ _ _ (fix_linkSmul a x₁) (fix_linkSmul a x₂)] at h12
      obtain ⟨y, hy, hey, hxy⟩ := h12
      obtain ⟨v, hv, hev, hxv⟩ := hi (x₁ - x₂) (sub_mem hx₁ hx₂)
        (by rw [map_sub, hd₁, hd₂, sub_zero]) (by rw [smul_sub, he₁, he₂]) y
        (by rw [hm1]; exact hy) hey (by rw [linkSmul, smul_sub]; exact hxy)
      exact (layerHom_eq_iff _ _ _ _ _ _ _ he₁ he₂).2 ⟨v, by rwa [← hm1], hev, hxv⟩
    · obtain ⟨z, hz, hdz, hez, rfl⟩ := exists_layerHom a.succ β
      obtain ⟨x, hx, hdx, hex, w, hw, hew, hzw⟩ := hs z hz hdz hez
      refine ⟨(toDerivedCategory' _).map (layerHom a.castSucc x hx hdx), ?_⟩
      change _ ≫ _ = _
      rw [hmap]
      refine (layerHom_eq_iff _ _ _ _ _ _ _ (fix_linkSmul a x) hez).2
        ⟨-w, by rw [← hm1]; exact neg_mem hw, by rw [smul_neg, hew], ?_⟩
      rw [hzw, map_neg]
      abel

end LinkMaps

/-! ### Shifting the degree -/

section Shift

variable {X : DifferentialGradedModule.{u, u, u} (dga L)}

lemma units_smul_mem (u : ℤˣ) {n : ℤ} {y : X.M} (hy : y ∈ X.grading n) : u • y ∈ X.grading n := by
  rw [Units.smul_def]; exact zsmul_mem hy _

lemma d_units_smul (u : ℤˣ) (y : X.M) : X.d (u • y) = u • X.d y := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]

lemma smul_units_smul (u : ℤˣ) (b : (dga L).A) (y : X.M) :
    MulOpposite.op b • u • y = u • MulOpposite.op b • y := by
  rw [Units.smul_def, Units.smul_def]
  exact map_zsmul (DistribSMul.toAddMonoidHom X.M (MulOpposite.op b)) _ y

lemma units_smul_smul_self (u : ℤˣ) (y : X.M) : u • u • y = y := by
  rw [smul_smul, Int.units_mul_self, one_smul]

lemma linkBij_shift_iff (a : Fin 2) (q : ℤ) : LinkBij (X.shift q) a 0 ↔ LinkBij X a q := by
  set u := q.negOnePow
  have hg0 : ∀ y : X.M, y ∈ (X.shift q).grading 0 ↔ y ∈ X.grading q := fun y ↦ by
    rw [shift_grading, zero_add]
  have hg1 : ∀ y : X.M, y ∈ (X.shift q).grading (0 - 1) ↔ y ∈ X.grading (q - 1) := fun y ↦ by
    rw [shift_grading, show (0 : ℤ) - 1 + q = q - 1 by omega]
  have hd : ∀ y : X.M, (X.shift q).d y = u • X.d y := fun y ↦ rfl
  have hd0 : ∀ y : X.M, u • X.d y = 0 ↔ X.d y = 0 := fun y ↦
    ⟨fun h ↦ by rw [← units_smul_smul_self u (X.d y), h, smul_zero], fun h ↦ by rw [h, smul_zero]⟩
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun z hz hdz hez ↦ ?_, fun x hx hdx hex w hw hew hxw ↦ ?_⟩
    · obtain ⟨x, hx, hdx, hex, w, hw, hew, hzw⟩ :=
        hs z ((hg0 z).2 hz) (by rw [hd, hdz, smul_zero]) hez
      refine ⟨x, (hg0 x).1 hx, (hd0 x).1 hdx, hex, u • w, units_smul_mem u ((hg1 w).1 hw),
        by rw [smul_units_smul, hew], ?_⟩
      rw [d_units_smul]
      exact hzw
    · obtain ⟨v, hv, hev, hxv⟩ := hi x ((hg0 x).2 hx) (by rw [hd, hdx, smul_zero]) hex (u • w)
        ((hg1 _).2 (units_smul_mem u hw)) (by rw [smul_units_smul, hew])
        (by rw [hd, d_units_smul, units_smul_smul_self]; exact hxw)
      refine ⟨u • v, units_smul_mem u ((hg1 v).1 hv), by rw [smul_units_smul, hev], ?_⟩
      rw [d_units_smul]
      exact hxv
  · rintro ⟨hs, hi⟩
    refine ⟨fun z hz hdz hez ↦ ?_, fun x hx hdx hex w hw hew hxw ↦ ?_⟩
    · obtain ⟨x, hx, hdx, hex, w, hw, hew, hzw⟩ := hs z ((hg0 z).1 hz) ((hd0 z).1 hdz) hez
      refine ⟨x, (hg0 x).2 hx, by rw [hd, hdx, smul_zero], hex, u • w,
        (hg1 _).2 (units_smul_mem u hw), by rw [smul_units_smul, hew], ?_⟩
      rw [hd, d_units_smul, units_smul_smul_self]
      exact hzw
    · obtain ⟨v, hv, hev, hxv⟩ := hi x ((hg0 x).1 hx) ((hd0 x).1 hdx) hex (u • w)
        (units_smul_mem u ((hg1 w).1 hw)) (by rw [smul_units_smul, hew])
        (by rw [d_units_smul]; exact hxw)
      refine ⟨u • v, (hg1 _).2 (units_smul_mem u hv), by rw [smul_units_smul, hev], ?_⟩
      rw [hd, d_units_smul, units_smul_smul_self]
      exact hxv

end Shift

/-! ### The right orthogonal of the kernel generators -/

section Orth

variable (L)

/-- Objects isomorphic to a shift of some `K_a`. -/
def kernShifts : ObjectProperty (derivedCategory' (dga L)) := fun X ↦
  ∃ (a : Fin 2) (n : ℤ), Nonempty (X ≅ ((toDerivedCategory' (dga L)).obj (kern L a))⟦n⟧)

instance : (kernShifts L).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun _ ⟨a, n, ⟨e⟩⟩ ↦ ⟨a, n + m, ⟨(CategoryTheory.shiftFunctor _ m).mapIso e ≪≫
    ((shiftFunctorAdd' (derivedCategory' (dga L)) n m (n + m) rfl).app _).symm⟩⟩⟩

/-- **The right orthogonal of all shifts of `K_0` and `K_1`.** -/
def kernOrth : ObjectProperty (derivedCategory' (dga L)) := (kernShifts L).rightOrthogonal

instance : (kernOrth L).IsTriangulated := by unfold kernOrth; infer_instance

instance : (kernOrth L).IsClosedUnderIsomorphisms := by unfold kernOrth; infer_instance

variable {L}

lemma kernOrth_iff (Z : derivedCategory' (dga L)) :
    kernOrth L Z ↔ ∀ (a : Fin 2) (n : ℤ),
      Subsingleton (((toDerivedCategory' (dga L)).obj (kern L a))⟦n⟧ ⟶ Z) := by
  constructor
  · intro h a n
    exact ⟨fun f g ↦ (h f ⟨a, n, ⟨Iso.refl _⟩⟩).trans (h g ⟨a, n, ⟨Iso.refl _⟩⟩).symm⟩
  · rintro h X f ⟨a, n, ⟨e⟩⟩
    rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, Subsingleton.elim (e.inv ≫ f) 0,
      comp_zero]

/-- `Z` is right orthogonal to the kernel generators iff the links induce bijections on maps
out of the layers into all shifts of `Z`. -/
lemma kernOrth_iff_bijective (Z : derivedCategory' (dga L)) :
    kernOrth L Z ↔ ∀ (a : Fin 2) (q : ℤ), Function.Bijective
      (fun β : (toDerivedCategory' (dga L)).obj (layer L a.castSucc) ⟶ Z⟦q⟧ ↦
        (toDerivedCategory' (dga L)).map (link L a) ≫ β) := by
  rw [kernOrth_iff]
  refine forall_congr' fun a ↦ ?_
  obtain ⟨δ, hT⟩ := exists_distTriang_link L a
  exact orthogonal_iff_bijective _ hT Z

/-- **A dg module is right orthogonal to the kernel generators iff the links induce
isomorphisms on the cohomology of its layers.** -/
theorem kernOrth_obj_iff (M : DifferentialGradedModule.{u, u, u} (dga L)) :
    kernOrth L ((toDerivedCategory' (dga L)).obj M) ↔ ∀ (a : Fin 2) (q : ℤ), LinkBij M a q := by
  rw [kernOrth_iff_bijective]
  refine forall_congr' fun a ↦ forall_congr' fun q ↦ ?_
  rw [← linkBij_shift_iff, ← bijective_iff_linkBij]
  exact ⟨bijective_comp_of_iso _ (DirectedStructure.toDerivedShiftIso M q),
    bijective_comp_of_iso _ (DirectedStructure.toDerivedShiftIso M q).symm⟩

end Orth

/-! ### Truncations -/

section Trunc

variable {B : DifferentialGradedAlgebra.{u, u} k} (hB : IsConnective B)
  (M : DifferentialGradedModule.{u, u, u} B) (N : ℤ)

lemma mem_smartTruncPiece_of_lt {i : ℤ} (hi : i < N) {x : M.M} :
    x ∈ smartTruncPiece M N i ↔ x ∈ M.grading i := by
  unfold smartTruncPiece
  simp only [hi, ↓reduceIte]

lemma mem_smartTruncPiece_self {x : M.M} :
    x ∈ smartTruncPiece M N N ↔ x ∈ M.grading N ∧ M.d x = 0 := by
  unfold smartTruncPiece
  simp only [lt_irrefl, ↓reduceIte]
  rfl

lemma smartTruncPiece_eq_bot {i : ℤ} (hi : N < i) : smartTruncPiece M N i = ⊥ := by
  unfold smartTruncPiece
  simp only [show ¬ i < N by omega, show i ≠ N by omega, ↓reduceIte]

/-- An element of `M` lying in a piece of `τ_{≤ N} M`, as an element of `τ_{≤ N} M`. -/
def truncElem {i : ℤ} {x : M.M} (hx : x ∈ smartTruncPiece M N i) : (smartTrunc M N hB).M :=
  ⟨x, mem_smartTruncSubmodule_of_mem_piece M N hx⟩

end Trunc

section Trunc

variable (hB : IsConnective (dga L)) {M : DifferentialGradedModule.{u, u, u} (dga L)} {N : ℤ}

/-- **Smart truncation preserves the link condition.** -/
lemma linkBij_smartTrunc {a : Fin 2} {q : ℤ} (h : LinkBij M a q) :
    LinkBij (smartTrunc M N hB) a q := by
  rcases lt_or_ge N q with hq | hq
  · have hzero : ∀ y : (smartTrunc M N hB).M, y ∈ (smartTrunc M N hB).grading q → y = 0 :=
      fun y hy ↦ Subtype.ext (by
        change y.1 ∈ smartTruncPiece M N q at hy
        rw [smartTruncPiece_eq_bot M N hq] at hy
        exact hy)
    refine ⟨fun z hz _ _ ↦ ⟨0, zero_mem _, map_zero _, smul_zero _, 0, zero_mem _, smul_zero _,
      by rw [hzero z hz, map_zero, add_zero]; exact (smul_zero _).symm⟩,
      fun x hx _ _ _ _ _ _ ↦ ⟨0, zero_mem _, smul_zero _, by rw [hzero x hx, map_zero]⟩⟩
  · obtain ⟨hs, hi⟩ := h
    have hlt : q - 1 < N := by omega
    have hmem : ∀ y : (smartTrunc M N hB).M, y ∈ (smartTrunc M N hB).grading q →
        y.1 ∈ M.grading q := fun y hy ↦ smartTruncPiece_le_grading M N q hy
    have hlift : ∀ x : M.M, x ∈ M.grading q → M.d x = 0 → x ∈ smartTruncPiece M N q := by
      intro x hx hdx
      rcases hq.lt_or_eq with h | h
      · exact (mem_smartTruncPiece_of_lt M N h).2 hx
      · subst h; exact (mem_smartTruncPiece_self M q).2 ⟨hx, hdx⟩
    have hlift1 : ∀ w ∈ M.grading (q - 1), w ∈ smartTruncPiece M N (q - 1) :=
      fun w hw ↦ (mem_smartTruncPiece_of_lt M N hlt).2 hw
    refine ⟨fun z hz hdz hez ↦ ?_, fun x hx hdx hex w hw hew hxw ↦ ?_⟩
    · obtain ⟨x, hx, hdx, hex, w, hw, hew, hzw⟩ := hs z.1 (hmem z hz)
        (congrArg Subtype.val hdz) (congrArg Subtype.val hez)
      exact ⟨truncElem hB M N (hlift x hx hdx), hlift x hx hdx, Subtype.ext hdx, Subtype.ext hex,
        truncElem hB M N (hlift1 w hw), hlift1 w hw, Subtype.ext hew, Subtype.ext hzw⟩
    · obtain ⟨v, hv, hev, hxv⟩ := hi x.1 (hmem x hx) (congrArg Subtype.val hdx)
        (congrArg Subtype.val hex) w.1 (smartTruncPiece_le_grading M N _ hw)
        (congrArg Subtype.val hew) (congrArg Subtype.val hxw)
      exact ⟨truncElem hB M N (hlift1 v hv), hlift1 v hv, Subtype.ext hev, Subtype.ext hxv⟩

/-- **`kernOrth` is stable under smart truncation.** -/
lemma kernOrth_smartTrunc (h : kernOrth L ((toDerivedCategory' (dga L)).obj M)) :
    kernOrth L ((toDerivedCategory' (dga L)).obj (smartTrunc M N hB)) := by
  rw [kernOrth_obj_iff] at h ⊢
  exact fun a q ↦ linkBij_smartTrunc hB (h a q)

end Trunc

/-! ### `j` on concrete modules -/

section RowsHom

variable (M : DifferentialGradedModule.{u, u, u} L)

/-- Pairing a row of `M` with a column of `L`. -/
def rowPairM (r : Fin 3 → M.M) : (Fin 3 → L.A) →ₗ[k] M.M where
  toFun u := ∑ h, MulOpposite.op (u h) • r h
  map_add' u v := by
    simp only [Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, MulOpposite.op_smul, smul_assoc, Finset.smul_sum, RingHom.id_apply]

/-- A homogeneous row of `M` as a homogeneous map out of the columns. -/
def rowHomM {n : ℤ} (r : (rowsMod M).grading n) :
    HomogeneousMap L (colsB L).rightModule M n :=
  ⟨rowPairM M r.1, fun p x hx ↦ by
      change ∑ h, MulOpposite.op (x h) • r.1 h ∈ M.grading (p + n)
      rw [add_comm]
      exact Submodule.sum_mem _ fun h _ ↦ M.smul_mem n p _ _ (r.2 h) (hx h),
    fun b x ↦ by
      change ∑ h, MulOpposite.op (x h * b) • r.1 h =
        MulOpposite.op b • ∑ h, MulOpposite.op (x h) • r.1 h
      simp only [MulOpposite.op_mul, mul_smul, Finset.smul_sum]⟩

/-- A homogeneous map out of the columns as a row of `M`. -/
def homRowM {n : ℤ} (f : HomogeneousMap L (colsB L).rightModule M n) :
    (rowsMod M).grading n :=
  ⟨fun h ↦ f.val (unitCol L h), fun h ↦ by
    have := f.property.1 0 (unitCol L h) (unitCol_mem L h)
    rwa [zero_add] at this⟩

lemma homRowM_rowHomM {n : ℤ} (r : (rowsMod M).grading n) : homRowM M (rowHomM M r) = r := by
  refine Subtype.ext (funext fun h ↦ ?_)
  change ∑ j, MulOpposite.op (Pi.single (M := fun _ : Fin 3 ↦ L.A) h 1 j) • r.1 j = r.1 h
  rw [Finset.sum_eq_single h]
  · rw [Pi.single_eq_same, MulOpposite.op_one, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, MulOpposite.op_zero, zero_smul]
  · intro hh; exact absurd (Finset.mem_univ h) hh

lemma rowHomM_homRowM {n : ℤ} (f : HomogeneousMap L (colsB L).rightModule M n) :
    rowHomM M (homRowM M f) = f := by
  refine Subtype.ext (LinearMap.ext fun u ↦ ?_)
  change ∑ h, MulOpposite.op (u h) • f.val (unitCol L h) = f.val u
  refine Eq.symm ((congrArg f.val (col_eq_sum L u)).trans ((map_sum f.val _ _).trans ?_))
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  exact f.property.2 _ _

/-- The rows of `M` present `Hom_L(U, M)`. -/
def rowsHomDataM : HomModuleData (Window.dga L) L (colsB L).rightModule M
    (colsB L).leftAction where
  module := rowsMod M
  homogeneousEquiv n :=
    { toFun := rowHomM M
      invFun := homRowM M
      left_inv := homRowM_rowHomM M
      right_inv := rowHomM_homRowM M
      map_add' r s := Subtype.ext (LinearMap.ext fun u ↦ by
        change ∑ h, MulOpposite.op (u h) • (r.1 h + s.1 h) =
          ∑ h, MulOpposite.op (u h) • r.1 h + ∑ h, MulOpposite.op (u h) • s.1 h
        simp only [smul_add, Finset.sum_add_distrib])
      map_smul' c r := Subtype.ext (LinearMap.ext fun u ↦ by
        change ∑ h, MulOpposite.op (u h) • (c • r.1 h) = c • ∑ h, MulOpposite.op (u h) • r.1 h
        simp only [smul_comm _ c, Finset.smul_sum]) }
  map_d n r := by
    refine homogeneousMap_ext fun p x ↦ ?_
    change ∑ h, MulOpposite.op (x.1 h) • M.d (r.1 h) =
      M.d (∑ h, MulOpposite.op (x.1 h) • r.1 h) -
        DifferentialGraded.gradedSign k n • ∑ h, MulOpposite.op (L.d (x.1 h)) • r.1 h
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [M.leibniz n p _ _ (r.2 h) (x.2 h), ← Int.cast_smul_eq_zsmul k,
      DifferentialGraded.intCast_negOnePow, add_sub_cancel_right]
  map_smul n m p r a x := by
    change ∑ h, MulOpposite.op (x.1 h) • (∑ i, MulOpposite.op (Window.mat a.1 i h) • r.1 i) =
      ∑ i, MulOpposite.op (∑ h, Window.mat a.1 i h * x.1 h) • r.1 i
    simp only [Finset.smul_sum, Finset.op_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [MulOpposite.op_mul, mul_smul]

variable (L) in
/-- The derived Hom datum defining `j`. -/
abbrev jData := derivedHomData (Window.dga L) L (colsB L).rightModule (colsB L).leftAction

/-- **`j` of a dg module is its module of rows.** -/
def jObjIso : (jFun L).obj ((toDerivedCategory' L).obj M) ≅
    (toDerivedCategory' (dga L)).obj (rowsMod M) :=
  ((DerivedHomData.comparisonNatIso _ _ _ _ (jData L)
      fun P ↦ bijective_q_map_of_leftOrthogonal (leftOrthogonal_colsBase L) P).app
        ((toHomotopyCategory L).obj M)).symm ≪≫
    (quasiIsomorphisms' (dga L)).Q.mapIso
      ((homHomotopyDescent (colsB L).rightModule (colsB L).leftAction).app M) ≪≫
    (toDerivedCategory' (dga L)).mapIso
      (show (homModuleFunctor (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).obj M ≅
        rowsMod M by
        exact HomModuleData.compare (homModulePresentation _ _ _ _ M) (rowsHomDataM M))

end RowsHom

/-! ### The image of `j` is right orthogonal to the kernel generators -/

section ImageOrth

variable (M : DifferentialGradedModule.{u, u, u} L)

lemma rowsMod_smul_ent (a b : Fin 3) (hab : a ≤ b) (z : (rowsMod M).M) (j : Fin 3) :
    (MulOpposite.op (ent (L := L) a b hab) • z) j = if j = b then z a else 0 := by
  rw [rowsMod_smul_apply]
  change ∑ i, MulOpposite.op (Matrix.single a b (1 : L.A) i j) • z i = _
  rw [Finset.sum_eq_single a]
  · by_cases hj : j = b
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- The row with one nonzero entry. -/
def rowSingle (b : Fin 3) (y : M.M) : (rowsMod M).M := Pi.single b y

lemma rowSingle_apply (b : Fin 3) (y : M.M) (j : Fin 3) :
    rowSingle M b y j = if j = b then y else 0 := by
  unfold rowSingle
  by_cases hj : j = b
  · subst hj; simp
  · simp [hj]

lemma linkBij_rowsMod (a : Fin 2) (q : ℤ) : LinkBij (rowsMod M) a q := by
  have hsingle : ∀ (n : ℤ) (y : M.M), y ∈ M.grading n →
      rowSingle M a.castSucc y ∈ (rowsMod M).grading n := by
    intro n y hy j
    change rowSingle M a.castSucc y j ∈ M.grading n
    rw [rowSingle_apply]
    split_ifs
    · exact hy
    · exact zero_mem _
  have hd : ∀ y : M.M, (rowsMod M).d (rowSingle M a.castSucc y) =
      rowSingle M a.castSucc (M.d y) := by
    intro y; funext j
    change M.d (rowSingle M a.castSucc y j) = _
    rw [rowSingle_apply, rowSingle_apply]
    split_ifs
    · rfl
    · exact map_zero _
  have hfix : ∀ y : M.M, MulOpposite.op (ent (L := L) a.castSucc a.castSucc le_rfl) •
      rowSingle M a.castSucc y = rowSingle M a.castSucc y := by
    intro y; funext j
    rw [rowsMod_smul_ent, rowSingle_apply, rowSingle_apply]
    split_ifs <;> simp_all
  have hlink : ∀ y : M.M, linkSmul a (rowSingle M a.castSucc y) = rowSingle M a.succ y := by
    intro y; funext j
    simp only [linkSmul]
    rw [rowsMod_smul_ent, rowSingle_apply, rowSingle_apply]
    split_ifs <;> simp_all
  have hsupp : ∀ (b : Fin 3) (z : (rowsMod M).M),
      MulOpposite.op (ent (L := L) b b le_rfl) • z = z → z = rowSingle M b (z b) := by
    intro b z hz
    funext j
    conv_lhs => rw [← hz]
    rw [rowsMod_smul_ent, rowSingle_apply]
  refine ⟨fun z hz hdz hez ↦ ?_, fun x hx hdx hex w hw hew hxw ↦ ?_⟩
  · refine ⟨rowSingle M a.castSucc (z a.succ), hsingle _ _ (hz _), ?_, hfix _, 0, zero_mem _,
      smul_zero _, ?_⟩
    · rw [hd, show M.d (z a.succ) = 0 from congrFun hdz a.succ]
      funext j
      rw [rowSingle_apply]
      split_ifs <;> rfl
    · rw [map_zero, add_zero, hlink]
      exact hsupp _ z hez
  · refine ⟨rowSingle M a.castSucc (w a.succ), hsingle _ _ (hw _), hfix _, ?_⟩
    rw [hd, hsupp _ x hex]
    congr 1
    have := congrFun hxw a.succ
    simp only [linkSmul] at this
    rw [rowsMod_smul_ent] at this
    simp only [↓reduceIte] at this
    exact this

lemma kernOrth_rowsMod : kernOrth L ((toDerivedCategory' (dga L)).obj (rowsMod M)) :=
  (kernOrth_obj_iff _).2 (linkBij_rowsMod M)

/-- **Every object in the image of `j` is right orthogonal to the kernel generators.** -/
lemma kernOrth_jFun (W : derivedCategory' L) : kernOrth L ((jFun L).obj W) :=
  (kernOrth L).prop_of_iso ((jObjIso (rep W)).symm ≪≫ (jFun L).mapIso (repIso W))
    (kernOrth_rowsMod (rep W))

end ImageOrth

/-! ### The kernel object `P = K_0 ⊕ K_1[1]` -/

section KernelObject

variable (L)

/-- `K_a` in `D(B)`. -/
abbrev kernObj (a : Fin 2) : derivedCategory' (dga L) := (toDerivedCategory' (dga L)).obj (kern L a)

/-- **The compact presilting generator `P = K_0 ⊕ K_1[1]` of `ker π`.** -/
abbrev kernP : derivedCategory' (dga L) := kernObj L 0 ⊞ (kernObj L 1)⟦(1 : ℤ)⟧

variable {L}

lemma kernShifts_kernObj (a : Fin 2) : kernShifts L (kernObj L a) :=
  ⟨a, 0, ⟨((shiftFunctorZero (derivedCategory' (dga L)) ℤ).app _).symm⟩⟩

lemma hom_kernObj_eq_zero {Z : derivedCategory' (dga L)} (hZ : kernOrth L Z) (a : Fin 2)
    (f : kernObj L a ⟶ Z) : f = 0 :=
  hZ f (kernShifts_kernObj a)

lemma hom_kernP_eq_zero {Z : derivedCategory' (dga L)} (hZ : kernOrth L Z) (f : kernP L ⟶ Z) :
    f = 0 := by
  apply biprod.hom_ext'
  · rw [comp_zero]; exact hZ _ (kernShifts_kernObj 0)
  · rw [comp_zero]
    exact hZ _ ((kernShifts L).le_shift 1 _ (kernShifts_kernObj 1))

/-- Objects with no maps from the shifts of `P` are right orthogonal to the kernel
generators. -/
lemma kernOrth_of_kernP {Z : derivedCategory' (dga L)}
    (hZ : ∀ n : ℤ, Subsingleton ((kernP L)⟦n⟧ ⟶ Z)) : kernOrth L Z := by
  have h : ∀ (X : derivedCategory' (dga L)) (n : ℤ) (i : X ⟶ kernP L) (r : kernP L ⟶ X),
      i ≫ r = 𝟙 X → Subsingleton (X⟦n⟧ ⟶ Z) := fun X n i r hir ↦ ⟨fun f g ↦ by
    have hX : ∀ f : X⟦n⟧ ⟶ Z, f = i⟦n⟧' ≫ r⟦n⟧' ≫ f := fun f ↦ by
      rw [← Category.assoc, ← Functor.map_comp, hir, CategoryTheory.Functor.map_id,
        Category.id_comp]
    rw [hX f, hX g, Subsingleton.elim (r⟦n⟧' ≫ f) (r⟦n⟧' ≫ g)]⟩
  rw [kernOrth_iff]
  intro a n
  fin_cases a
  · exact h _ n biprod.inl biprod.fst biprod.inl_fst
  · have := h _ (n - 1) biprod.inr biprod.snd biprod.inr_snd
    rw [subsingleton_shift_hom_iff, subsingleton_shift_hom_iff,
      subsingleton_hom_shift_shift _ _ (-(n - 1)) (-1) (-n) (by omega)] at this
    rw [subsingleton_shift_hom_iff]
    exact this

/-- Every object of the image of `j` is killed by maps from `P`, and `π P = 0`. -/
lemma isZero_π_kernP : IsZero ((derivedTensorFunctor (colsB L)).obj (kernP L)) := by
  rw [IsZero.iff_id_eq_zero]
  have h0 := hom_kernP_eq_zero (kernOrth_jFun _) ((adjπ L).unit.app (kernP L))
  rw [← (adjπ L).left_triangle_components (kernP L), h0, Functor.map_zero, zero_comp]

/-- `P_h` is compact. -/
lemma isCompactObject_layer (h : Fin 3) :
    IsCompactObject.{u} ((toDerivedCategory' (dga L)).obj (layer L h)) :=
  isCompactObject_of_retract (inferInstance : IsCompactObject.{u}
      ((toDerivedCategory' (dga L)).obj (regularModule (dga L))))
    ((toDerivedCategory' (dga L)).map (𝟙 _ - lmulE L h).kernelι)
    ((toDerivedCategory' (dga L)).map (fixRetr (lmulE_idem L h)))
    (by rw [← Functor.map_comp, fix_retract, CategoryTheory.Functor.map_id])

lemma isCompactObject_kernObj (a : Fin 2) : IsCompactObject.{u} (kernObj L a) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_link L a
  exact isCompactObject_obj₃ _ hT (isCompactObject_layer _) (isCompactObject_layer _)

/-- **`P` is compact.** -/
lemma isCompactObject_kernP : IsCompactObject.{u} (kernP L) :=
  isCompactObject_biprod (isCompactObject_kernObj 0)
    (isCompactObject_shift (isCompactObject_kernObj 1) 1)

end KernelObject

/-! ### Presilting -/

section Presilting

lemma coe_succ_eq (a : Fin 2) : ((a.succ : Fin 3) : ℤ) = ((a.castSucc : Fin 3) : ℤ) + 1 := by
  simp [Fin.val_succ]

/-- The layer `e_b` of `K_a` is concentrated in degree `a - b`. -/
lemma kern_elem_eq_zero (a : Fin 2) (b : Fin 3) {q : ℤ} (hq : q ≠ ((a.castSucc : Fin 3) : ℤ) - b)
    (x : (kern L a).M) (hx : x ∈ (kern L a).grading q)
    (he : MulOpposite.op (ent (L := L) b b le_rfl) • x = x) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← he]
  change Submodule.Quotient.mk (MulOpposite.op (ent (L := L) b b le_rfl) • y) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  have ht : mat y.1 a.castSucc b ∈ L.grading q := mat_mem_grading hy _ _
  have htw : mat y.1 a.castSucc b ∈ windowSub L ((b : ℤ) - a.castSucc) := y.1.2 a.castSucc b
  have hyb : ∀ i j, mat (MulOpposite.op (ent (L := L) b b le_rfl) • y).1 i j =
      Matrix.single a.castSucc b (mat y.1 a.castSucc b) i j := by
    intro i j
    change mat (y.1 * ent b b le_rfl) i j = _
    rw [mat_mul_ent_apply, Matrix.single_apply]
    by_cases hj : j = b
    · by_cases hi : i = a.castSucc
      · subst hi hj; simp
      · simp only [hj, ↓reduceIte]
        rw [mat_layer_eq_zero y hi]
        simp [Ne.symm hi]
    · simp [hj, Ne.symm hj]
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have h0 : mat y.1 a.castSucc b = 0 := by
      have h1 := proj_eq_zero_of_mem_windowSub (m := q) (by omega) htw
      rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ ht] at h1
    refine ⟨0, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    ext i j
    rw [map_zero]
    change (0 : L.A) = mat (MulOpposite.op (ent (L := L) b b le_rfl) • y).1 i j
    rw [hyb, h0, Matrix.single_zero, Matrix.zero_apply]
  · have htw' : mat y.1 a.castSucc b ∈ windowSub L ((b : ℤ) - a.succ) :=
      mem_windowSub_of_mem (by rw [coe_succ_eq]; omega) ht
    refine ⟨⟨singleW a.succ b htw', (mem_layer_iff a.succ _).2 ?_⟩, ?_⟩
    · apply Subtype.ext
      change Matrix.single a.succ a.succ (1 : L.A) * Matrix.single a.succ b _ =
        Matrix.single a.succ b _
      rw [Matrix.single_mul_single_same, one_mul]
    · apply Subtype.ext; apply Subtype.ext
      ext i j
      change ((Matrix.single a.castSucc a.succ (1 : L.A) *
        Matrix.single a.succ b (mat y.1 a.castSucc b) : Matrix (Fin 3) (Fin 3) L.A)) i j =
        mat (MulOpposite.op (ent (L := L) b b le_rfl) • y).1 i j
      rw [Matrix.single_mul_single_same, one_mul, hyb]

lemma subsingleton_layer_kern (a : Fin 2) (b : Fin 3) (q : ℤ)
    (hq : q ≠ ((a.castSucc : Fin 3) : ℤ) - b) :
    Subsingleton ((toDerivedCategory' (dga L)).obj (layer L b) ⟶ (kernObj L a)⟦q⟧) := by
  suffices h : ∀ α : (toDerivedCategory' (dga L)).obj (layer L b) ⟶
      (toDerivedCategory' (dga L)).obj ((kern L a).shift q), α = 0 by
    constructor
    intro f g
    let e := DirectedStructure.toDerivedShiftIso (kern L a) q
    rw [← cancel_mono e.inv, h (f ≫ e.inv), h (g ≫ e.inv)]
  intro α
  obtain ⟨x, hx, hd, he, rfl⟩ := exists_layerHom b α
  have hx' : x ∈ (kern L a).grading q := by
    have := hx
    rwa [shift_grading, zero_add] at this
  have hx0 := kern_elem_eq_zero a b hq x hx' he
  subst hx0
  have : layerHom b (0 : ((kern L a).shift q).M) hx hd = 0 :=
    Hom.ext (LinearMap.ext fun p ↦ smul_zero _)
  rw [this, Functor.map_zero]

/-- **`Hom(K_b, K_a[m]) = 0` unless `m = a - b`.** -/
lemma subsingleton_kern_kern (b a : Fin 2) (m : ℤ)
    (hm : m ≠ ((a.castSucc : Fin 3) : ℤ) - (b.castSucc : Fin 3)) :
    Subsingleton (kernObj L b ⟶ (kernObj L a)⟦m⟧) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_link L b
  constructor
  suffices h : ∀ β : kernObj L b ⟶ (kernObj L a)⟦m⟧, β = 0 from fun f g ↦ (h f).trans (h g).symm
  intro β
  have h0 : (toDerivedCategory' (dga L)).map (link L b).cokernelπ ≫ β = 0 :=
    (subsingleton_layer_kern a b.castSucc m hm).elim _ _
  obtain ⟨γ, rfl⟩ := Triangle.yoneda_exact₃ _ hT β h0
  have : Subsingleton (((toDerivedCategory' (dga L)).obj (layer L b.succ))⟦(1 : ℤ)⟧ ⟶
      (kernObj L a)⟦m⟧) := by
    rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ m (-1) (m - 1) (by omega)]
    exact subsingleton_layer_kern a b.succ (m - 1) (by rw [coe_succ_eq]; omega)
  change δ ≫ γ = 0
  rw [@Subsingleton.elim _ this γ 0, comp_zero]

/-- **`P` is presilting.** -/
lemma kernP_presilting (i : ℤ) (hi : 0 < i) : Subsingleton (kernP L ⟶ (kernP L)⟦i⟧) := by
  have key : ∀ (X : derivedCategory' (dga L)), Subsingleton (X ⟶ (kernObj L 0)⟦i⟧) →
      Subsingleton (X ⟶ ((kernObj L 1)⟦(1 : ℤ)⟧)⟦i⟧) → ∀ f : X ⟶ (kernP L)⟦i⟧, f = 0 := by
    intro X h₁ h₂ f
    have hid : 𝟙 ((kernP L)⟦i⟧) = (biprod.fst : kernP L ⟶ _)⟦i⟧' ≫ (biprod.inl)⟦i⟧' +
        (biprod.snd : kernP L ⟶ _)⟦i⟧' ≫ (biprod.inr)⟦i⟧' := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
        CategoryTheory.Functor.map_id]
    rw [← Category.comp_id f, hid, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
      Subsingleton.elim (f ≫ (biprod.fst : kernP L ⟶ _)⟦i⟧') 0,
      Subsingleton.elim (f ≫ (biprod.snd : kernP L ⟶ _)⟦i⟧') 0, zero_comp, zero_comp, add_zero]
  have h00 : Subsingleton (kernObj L 0 ⟶ (kernObj L 0)⟦i⟧) :=
    subsingleton_kern_kern 0 0 i (by simp; omega)
  have h01 : Subsingleton (kernObj L 0 ⟶ ((kernObj L 1)⟦(1 : ℤ)⟧)⟦i⟧) := by
    rw [subsingleton_hom_shift_shift _ _ 1 i (1 + i) rfl]
    exact subsingleton_kern_kern 0 1 (1 + i) (by simp; omega)
  have h10 : Subsingleton ((kernObj L 1)⟦(1 : ℤ)⟧ ⟶ (kernObj L 0)⟦i⟧) := by
    rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ i (-1) (i - 1) (by omega)]
    exact subsingleton_kern_kern 1 0 (i - 1) (by simp; omega)
  have h11 : Subsingleton ((kernObj L 1)⟦(1 : ℤ)⟧ ⟶ ((kernObj L 1)⟦(1 : ℤ)⟧)⟦i⟧) := by
    rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ i (-1) (i - 1) (by omega),
      subsingleton_hom_shift_shift _ _ 1 (i - 1) i (by omega)]
    exact subsingleton_kern_kern 1 1 i (by simp; omega)
  constructor
  suffices h : ∀ f : kernP L ⟶ (kernP L)⟦i⟧, f = 0 from fun f g ↦ (h f).trans (h g).symm
  intro f
  apply biprod.hom_ext'
  · rw [comp_zero]; exact key _ h00 h01 _
  · rw [comp_zero]; exact key _ h10 h11 _

end Presilting

/-! ### Modules concentrated in degree zero -/

section ConcentratedModule

variable (A : DifferentialGradedAlgebra.{u, u} k) (V : Type u) [AddCommGroup V] [Module k V]
  [Module A.Aᵐᵒᵖ V] [IsScalarTower k A.Aᵐᵒᵖ V]

/-- A right `A`-module placed in degree `0` with zero differential, when homogeneous elements
of nonzero degree and boundaries of degree `-1` act by zero. -/
def concentratedModule
    (h₁ : ∀ n : ℤ, n ≠ 0 → ∀ a ∈ A.grading n, ∀ v : V, MulOpposite.op a • v = 0)
    (h₂ : ∀ a ∈ A.grading (-1), ∀ v : V, MulOpposite.op (A.d a) • v = 0) :
    DifferentialGradedModule.{u, u, u} A :=
  let gr : ℤ → Submodule k V := fun i ↦ if i = 0 then ⊤ else ⊥
  { M := V
    rmodule := inferInstance
    isScalarTower := inferInstance
    grading := gr
    decomposition :=
      { decompose' := fun q ↦ DirectSum.of (fun i ↦ gr i) 0 ⟨q, by simp [gr]⟩
        left_inv := fun q ↦ by simp
        right_inv := fun z ↦ by
          induction z using DirectSum.induction_on with
          | zero =>
            change DirectSum.of (fun i ↦ gr i) 0 0 = 0
            exact map_zero _
          | of i y =>
            by_cases hi : i = 0
            · subst hi; simp
            · have hy0 : y = 0 := Subtype.ext (by simpa [gr, hi] using y.2)
              subst hy0
              change DirectSum.of (fun i ↦ gr i) 0
                ⟨DirectSum.coeAddMonoidHom gr (DirectSum.of (fun i ↦ gr i) i 0), by simp [gr]⟩ =
                DirectSum.of (fun i ↦ gr i) i 0
              simp only [map_zero]
              exact map_zero (DirectSum.of (fun i ↦ gr i) 0)
          | add z₁ z₂ hz₁ hz₂ =>
            have hadd : (⟨DirectSum.coeAddMonoidHom gr (z₁ + z₂), by simp [gr]⟩ : gr 0) =
                ⟨DirectSum.coeAddMonoidHom gr z₁, by simp [gr]⟩ +
                ⟨DirectSum.coeAddMonoidHom gr z₂, by simp [gr]⟩ :=
              Subtype.ext (map_add (DirectSum.coeAddMonoidHom gr) z₁ z₂)
            change DirectSum.of (fun i ↦ gr i) 0 ⟨DirectSum.coeAddMonoidHom gr (z₁ + z₂), _⟩ =
              z₁ + z₂
            rw [hadd, map_add]
            exact congrArg₂ (· + ·) hz₁ hz₂ }
    smul_mem := fun n₁ n₂ v a hv ha ↦ by
      by_cases hn2 : n₂ = 0
      · subst hn2
        rw [add_zero]
        by_cases hn1 : n₁ = 0
        · simp [gr, hn1]
        · have hv0 : v = 0 := by simpa [gr, hn1] using hv
          rw [hv0, smul_zero]
          exact zero_mem _
      · rw [h₁ n₂ hn2 a ha v]
        exact zero_mem _
    d := 0
    d_mem := fun _ _ _ ↦ zero_mem _
    d_comp_d := by simp
    leibniz := fun n m v a hv ha ↦ by
      simp only [LinearMap.zero_apply, smul_zero, zero_add]
      by_cases hn : n = 0
      · subst hn
        by_cases hm : m = -1
        · subst hm
          rw [h₂ a ha v, smul_zero]
        · rw [h₁ (m + 1) (by omega) (A.d a) (A.d_mem m a ha) v, smul_zero]
      · have hv0 : v = 0 := by simpa [gr, hn] using hv
        rw [hv0, smul_zero, smul_zero] }

lemma concentratedModule_mem_grading {h₁ h₂} {n : ℤ} {v : V} :
    v ∈ (concentratedModule A V h₁ h₂).grading n ↔ n = 0 ∨ v = 0 := by
  change v ∈ (if n = 0 then ⊤ else ⊥ : Submodule k V) ↔ _
  split_ifs with hn <;> simp [hn]

lemma concentratedModule_d {h₁ h₂} (v : V) : (concentratedModule A V h₁ h₂).d v = 0 := rfl

end ConcentratedModule

/-! ### Modules over the window in one degree -/

section Heart

variable (L) in
/-- `E_22(t)` for a degree-zero element `t`. -/
def corner (t : degZeroSubalgebra L) : (dga L).A :=
  singleW 2 2 (show t.1 ∈ windowSub L (((2 : Fin 3) : ℤ) - (2 : Fin 3)) from
    mem_windowSub_of_mem (n := 0) (by simp) t.2)

lemma mat_corner (t : degZeroSubalgebra L) : mat (corner L t) = Matrix.single 2 2 t.1 := rfl

lemma corner_mul (s t : degZeroSubalgebra L) : corner L (s * t) = corner L s * corner L t :=
  Subtype.ext (by
    change Matrix.single 2 2 (s.1 * t.1) = Matrix.single 2 2 s.1 * Matrix.single 2 2 t.1
    rw [Matrix.single_mul_single_same])

lemma corner_add (s t : degZeroSubalgebra L) : corner L (s + t) = corner L s + corner L t :=
  Subtype.ext (Matrix.single_add _ _ s.1 t.1)

lemma corner_zero : corner L 0 = 0 := Subtype.ext (Matrix.single_zero _ _)

lemma corner_smul (c : k) (t : degZeroSubalgebra L) : corner L (c • t) = c • corner L t :=
  Subtype.ext (Matrix.smul_single c _ _ t.1).symm

lemma corner_one : corner L 1 = ent 2 2 le_rfl := rfl

lemma corner_mul_ent (t : degZeroSubalgebra L) : corner L t * ent 2 2 le_rfl = corner L t :=
  Subtype.ext (by
    change Matrix.single 2 2 t.1 * Matrix.single 2 2 (1 : L.A) = Matrix.single 2 2 t.1
    rw [Matrix.single_mul_single_same, mul_one])

lemma ent_mul_corner (i : Fin 3) (hi : i ≤ 2) (t : degZeroSubalgebra L) :
    ent i 2 hi * corner L t = singleT i 2 t.1 := by
  apply Subtype.ext
  change Matrix.single i 2 (1 : L.A) * Matrix.single 2 2 t.1 = mat (singleT i 2 t.1)
  rw [Matrix.single_mul_single_same, one_mul, mat_singleT, wtrunc_eq_self]
  exact mem_windowSub_of_mem (by have : (i : ℕ) ≤ 2 := hi; simp; omega) t.2

lemma projZero_one' : H0Alg.projZero L 1 = 1 :=
  (H0Alg.projZero_of_mem_zero L (SetLike.GradedOne.one_mem)).trans rfl

variable {H : DifferentialGradedModule.{u, u, u} (dga L)} (hH : ∀ q : ℤ, q ≠ 0 → H.grading q = ⊥)
include hH

lemma heart_eq_zero {n : ℤ} (hn : n ≠ 0) {x : H.M} (hx : x ∈ H.grading n) : x = 0 := by
  rw [hH n hn] at hx
  exact hx

lemma heart_mem (x : H.M) : x ∈ H.grading 0 := by
  induction x using DirectSum.Decomposition.inductionOn H.grading with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | @homogeneous i x =>
    by_cases hi : i = 0
    · subst hi; exact x.2
    · rw [heart_eq_zero hH hi x.2]; exact zero_mem _

lemma heart_d (x : H.M) : H.d x = 0 :=
  heart_eq_zero hH one_ne_zero (by simpa using H.d_mem 0 x (heart_mem hH x))

lemma heart_smul_eq_zero {n : ℤ} (hn : n ≠ 0) {t : (dga L).A} (ht : t ∈ (dga L).grading n)
    (x : H.M) : MulOpposite.op t • x = 0 :=
  heart_eq_zero hH hn (by simpa using H.smul_mem 0 n x t (heart_mem hH x) ht)

/-- An element of the window acts on `H` through its degree-zero entries, column by column. -/
lemma heart_singleT (i : Fin 3) (c : L.A) (x : H.M) :
    MulOpposite.op (singleT i 2 c) • x = MulOpposite.op (singleT i 2 (H0Alg.projZero L c).1) • x := by
  induction c using DirectSum.Decomposition.inductionOn L.grading with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    simp only [map_add, Subalgebra.coe_add, MulOpposite.op_add, add_smul, h₁, h₂]
  | @homogeneous n c =>
    by_cases hn : n = 0
    · subst hn
      rw [H0Alg.projZero_of_mem_zero L c.2]
    · rw [H0Alg.projZero_of_mem_ne L hn c.2, ZeroMemClass.coe_zero, map_zero, MulOpposite.op_zero,
        zero_smul]
      exact heart_smul_eq_zero hH hn (fun a b ↦ by
        change mat (singleT i 2 c.1) a b ∈ L.grading n
        rw [mat_singleT, Matrix.single_apply]
        split_ifs
        · exact wtrunc_mem_grading _ c.2
        · exact zero_mem _) x

variable (hl : ∀ a : Fin 2, LinkBij H a 0)
include hl

lemma heart_link_surj (a : Fin 2) (z : H.M)
    (hz : MulOpposite.op (ent (L := L) a.succ a.succ le_rfl) • z = z) :
    ∃ x, MulOpposite.op (ent (L := L) a.castSucc a.castSucc le_rfl) • x = x ∧
      z = linkSmul a x := by
  obtain ⟨x, -, -, hex, w, -, -, hzw⟩ := (hl a).1 z (heart_mem hH z) (heart_d hH z) hz
  exact ⟨x, hex, by rw [hzw, heart_d hH w, add_zero]⟩

lemma heart_link_inj (a : Fin 2) (x : H.M)
    (hx : MulOpposite.op (ent (L := L) a.castSucc a.castSucc le_rfl) • x = x)
    (h0 : linkSmul a x = 0) : x = 0 := by
  obtain ⟨v, -, -, hxv⟩ := (hl a).2 x (heart_mem hH x) (heart_d hH x) hx 0 (zero_mem _)
    (smul_zero _) (by rw [h0, map_zero])
  rw [hxv, heart_d hH v]

end Heart

section HeartModule

variable (H : DifferentialGradedModule.{u, u, u} (dga L))

/-- `H e_2`. -/
def heartSub : Submodule k H.M where
  carrier := {x | MulOpposite.op (ent (L := L) 2 2 le_rfl) • x = x}
  add_mem' {x y} hx hy := by
    change _ • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  smul_mem' c x hx := by
    change _ • (c • x) = c • x
    rw [smul_comm, hx]

variable {H}

/-- The action of a degree-zero element `t` on `H e_2`, through `E_22(t)`. -/
def heartAct (t : degZeroSubalgebra L) : heartSub H →ₗ[k] heartSub H where
  toFun x := ⟨MulOpposite.op (corner L t) • x.1, by
    change MulOpposite.op (ent (L := L) 2 2 le_rfl) • MulOpposite.op (corner L t) • x.1 = _
    rw [← mul_smul, ← MulOpposite.op_mul, corner_mul_ent]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (smul_comm _ _ _)

variable (hL : IsConnective L)
include hL

/-- `L` acts on `H e_2` through its degree-zero part. -/
def heartRingHom : L.Aᵐᵒᵖ →+* Module.End k (heartSub H) where
  toFun ℓ := heartAct (H0Alg.projZero L ℓ.unop)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by
    change MulOpposite.op (corner L (H0Alg.projZero L 1)) • x.1 = x.1
    rw [projZero_one', corner_one]
    exact x.2)
  map_mul' ℓ ℓ' := LinearMap.ext fun x ↦ Subtype.ext (by
    change MulOpposite.op (corner L (H0Alg.projZero L (ℓ * ℓ').unop)) • x.1 =
      MulOpposite.op (corner L (H0Alg.projZero L ℓ.unop)) •
        MulOpposite.op (corner L (H0Alg.projZero L ℓ'.unop)) • x.1
    rw [MulOpposite.unop_mul, H0Alg.projZero_mul L hL, corner_mul, MulOpposite.op_mul, mul_smul])
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext (by
    change MulOpposite.op (corner L (H0Alg.projZero L 0)) • x.1 = 0
    rw [map_zero, corner_zero, MulOpposite.op_zero, zero_smul])
  map_add' ℓ ℓ' := LinearMap.ext fun x ↦ Subtype.ext (by
    change MulOpposite.op (corner L (H0Alg.projZero L (ℓ + ℓ').unop)) • x.1 =
      MulOpposite.op (corner L (H0Alg.projZero L ℓ.unop)) • x.1 +
        MulOpposite.op (corner L (H0Alg.projZero L ℓ'.unop)) • x.1
    rw [MulOpposite.unop_add, map_add, corner_add, MulOpposite.op_add, add_smul])

/-- The right `L`-module `H e_2`. -/
abbrev heartModuleInst : Module L.Aᵐᵒᵖ (heartSub H) :=
  Module.compHom (heartSub H) (heartRingHom (H := H) hL)

lemma heartModuleInst_smul (ℓ : L.Aᵐᵒᵖ) (x : heartSub H) :
    (letI := heartModuleInst (H := H) hL; ℓ • x).1 =
      MulOpposite.op (corner L (H0Alg.projZero L ℓ.unop)) • x.1 := rfl

lemma heartTower : letI := heartModuleInst (H := H) hL; IsScalarTower k L.Aᵐᵒᵖ (heartSub H) :=
  letI := heartModuleInst (H := H) hL
  ⟨fun c ℓ x ↦ Subtype.ext (by
    rw [heartModuleInst_smul]
    change MulOpposite.op (corner L (H0Alg.projZero L (c • ℓ).unop)) • x.1 =
      c • MulOpposite.op (corner L (H0Alg.projZero L ℓ.unop)) • x.1
    rw [MulOpposite.unop_smul, map_smul, corner_smul, MulOpposite.op_smul, smul_assoc])⟩

variable (hH : ∀ q : ℤ, q ≠ 0 → H.grading q = ⊥) (hl : ∀ a : Fin 2, LinkBij H a 0)
include hH hl

/-- **`H e_2` as a dg `L`-module in degree zero.** -/
def heartModule : DifferentialGradedModule.{u, u, u} L :=
  letI := heartModuleInst (H := H) hL
  have := heartTower (H := H) hL
  concentratedModule L (heartSub H)
    (fun n hn a ha v ↦ Subtype.ext (by
      rw [heartModuleInst_smul, MulOpposite.unop_op, H0Alg.projZero_of_mem_ne L hn ha, corner_zero,
        MulOpposite.op_zero, zero_smul]
      rfl))
    (fun a ha v ↦ Subtype.ext (by
      rw [heartModuleInst_smul, MulOpposite.unop_op,
        H0Alg.projZero_of_mem_zero L (by simpa using L.d_mem (-1) a ha)]
      obtain ⟨y, hy, hvy⟩ := heart_link_surj hH hl 1 v.1 v.2
      have ha' : a ∈ windowSub L (((2 : Fin 3) : ℤ) - (1 : Fin 3)) :=
        mem_windowSub_of_mem (n := -1) (by simp) ha
      have hd : ent (L := L) 1 2 (by decide) * corner L ⟨L.d a,
          show L.d a ∈ L.grading 0 by simpa using L.d_mem (-1) a ha⟩ =
          (dga L).d (singleW 1 2 ha') := by
        apply Subtype.ext
        ext i j
        change ((Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : L.A) *
          Matrix.single (2 : Fin 3) (2 : Fin 3) (L.d a) : Matrix (Fin 3) (Fin 3) L.A)) i j =
          L.d (Matrix.single (1 : Fin 3) (2 : Fin 3) a i j)
        rw [Matrix.single_mul_single_same, one_mul, Matrix.single_apply, Matrix.single_apply]
        split_ifs
        · rfl
        · exact (map_zero L.d).symm
      change MulOpposite.op (corner L _) • v.1 = 0
      rw [hvy]
      simp only [linkSmul]
      rw [← mul_smul, ← MulOpposite.op_mul]
      change MulOpposite.op (ent (L := L) 1 2 (by decide) * corner L _) • y = 0
      rw [hd]
      have := d_smul_of_mem H (heart_mem hH y) (singleW 1 2 ha')
      rw [heart_d hH, heart_d hH, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one,
        one_smul] at this
      exact this.symm))

end HeartModule

section HeartPhi

lemma le_two (h : Fin 3) : h ≤ 2 := Fin.le_last h

lemma mul_ent_two (b : (dga L).A) (h : Fin 3) :
    b * ent h 2 (le_two h) = ∑ i, singleT i 2 (mat b i h) := by
  apply Subtype.ext
  ext r c
  change mat (b * ent h 2 (le_two h)) r c = (∑ i, mat (singleT i 2 (mat b i h))) r c
  rw [mat_mul_ent_apply]
  simp only [mat_singleT, Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [hi]) (by simp)]
  by_cases hc : c = 2
  · subst hc
    simp only [true_and, ↓reduceIte]
    refine (wtrunc_eq_self (windowSub_mono ?_ (b.2 r h))).symm
    have : (h : ℕ) ≤ 2 := le_two h
    simp only [Fin.isValue, Fin.val_two]
    omega
  · simp [hc, Ne.symm hc]

lemma one_eq_sum_ent : (1 : (dga L).A) = ent 0 0 le_rfl + ent 1 1 le_rfl + ent 2 2 le_rfl := by
  apply Subtype.ext
  ext i j
  change (1 : Matrix (Fin 3) (Fin 3) L.A) i j = ((Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : L.A) +
    Matrix.single (1 : Fin 3) (1 : Fin 3) 1 + Matrix.single (2 : Fin 3) (2 : Fin 3) 1 :
      Matrix (Fin 3) (Fin 3) L.A)) i j
  fin_cases i <;> fin_cases j <;> simp

variable {X : DifferentialGradedModule.{u, u, u} (dga L)}

lemma smul_ent_of_fix {a b c : Fin 3} (hbc : b ≤ c) (hab : a ≠ b) {x : X.M}
    (hx : MulOpposite.op (ent (L := L) a a le_rfl) • x = x) :
    MulOpposite.op (ent (L := L) b c hbc) • x = 0 := by
  rw [← hx, ← mul_smul, ← MulOpposite.op_mul, ent_mul_ent_of_ne le_rfl hbc hab,
    MulOpposite.op_zero, zero_smul]

variable {H : DifferentialGradedModule.{u, u, u} (dga L)}

/-- The components `x E_{h2}` of an element of `H`. -/
def heartPhiFun (x : H.M) : Fin 3 → heartSub H := fun h ↦
  ⟨MulOpposite.op (ent (L := L) h 2 (le_two h)) • x, by
    change MulOpposite.op (ent (L := L) 2 2 le_rfl) • MulOpposite.op (ent (L := L) h 2 (le_two h)) •
      x = MulOpposite.op (ent (L := L) h 2 (le_two h)) • x
    rw [smul_ent_smul_ent]⟩

variable (hL : IsConnective L) (hH : ∀ q : ℤ, q ≠ 0 → H.grading q = ⊥)
  (hl : ∀ a : Fin 2, LinkBij H a 0)

lemma heartModule_mem (v : heartSub H) : v ∈ (heartModule hL hH hl).grading 0 := by
  change v ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k (heartSub H))
  simp

/-- **The comparison `H ⟶ rows(H e_2)`.** -/
def heartPhi : H ⟶ rowsMod (heartModule hL hH hl) where
  toFun :=
    { toFun := heartPhiFun
      map_add' x y := funext fun h ↦ Subtype.ext (smul_add _ _ _)
      map_smul' c x := funext fun h ↦ Subtype.ext (smul_comm _ _ _) }
  map_smul x b := funext fun h ↦ Subtype.ext (by
    change MulOpposite.op (ent h 2 (le_two h)) • MulOpposite.op b • x =
      ∑ i, MulOpposite.op (corner L (H0Alg.projZero L (mat b i h))) •
        MulOpposite.op (ent i 2 (le_two i)) • x
    rw [← mul_smul, ← MulOpposite.op_mul, mul_ent_two, Finset.op_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul, ← MulOpposite.op_mul, ent_mul_corner, heart_singleT hH])
  map_grading n x hx := by
    by_cases hn : n = 0
    · subst hn
      exact fun h ↦ heartModule_mem hL hH hl _
    · rw [heart_eq_zero hH hn hx, map_zero]
      exact zero_mem _
  map_d := by
    ext x
    funext h
    apply Subtype.ext
    change MulOpposite.op (ent h 2 (le_two h)) • H.d x = 0
    rw [heart_d hH, smul_zero]

include hL hH hl in
lemma bijective_heartPhi : Function.Bijective (heartPhi hL hH hl).toFun := by
  have s1 : ∀ z : H.M, MulOpposite.op (ent (L := L) 2 2 le_rfl) • z = z →
      ∃ x, MulOpposite.op (ent (L := L) 1 1 le_rfl) • x = x ∧
        z = MulOpposite.op (ent (L := L) 1 2 (by decide)) • x := heart_link_surj hH hl 1
  have s0 : ∀ z : H.M, MulOpposite.op (ent (L := L) 1 1 le_rfl) • z = z →
      ∃ x, MulOpposite.op (ent (L := L) 0 0 le_rfl) • x = x ∧
        z = MulOpposite.op (ent (L := L) 0 1 (by decide)) • x := heart_link_surj hH hl 0
  have i1 : ∀ x : H.M, MulOpposite.op (ent (L := L) 1 1 le_rfl) • x = x →
      MulOpposite.op (ent (L := L) 1 2 (by decide)) • x = 0 → x = 0 := heart_link_inj hH hl 1
  have i0 : ∀ x : H.M, MulOpposite.op (ent (L := L) 0 0 le_rfl) • x = x →
      MulOpposite.op (ent (L := L) 0 1 (by decide)) • x = 0 → x = 0 := heart_link_inj hH hl 0
  have hfix : ∀ (a : Fin 3) (x : H.M), MulOpposite.op (ent (L := L) a a le_rfl) •
      MulOpposite.op (ent (L := L) a a le_rfl) • x = MulOpposite.op (ent (L := L) a a le_rfl) • x :=
    fun a x ↦ smul_ent_smul_ent a a a le_rfl le_rfl x
  have hval : ∀ (x : H.M) (h : Fin 3), ((heartPhi hL hH hl).toFun x h).1 =
      MulOpposite.op (ent (L := L) h 2 (le_two h)) • x := fun _ _ ↦ rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hc : ∀ h : Fin 3, MulOpposite.op (ent (L := L) h 2 (le_two h)) • x = 0 := fun h ↦ by
      rw [← hval, hx]; rfl
    have h2 : MulOpposite.op (ent (L := L) 2 2 le_rfl) • x = 0 := hc 2
    have h1 : MulOpposite.op (ent (L := L) 1 1 le_rfl) • x = 0 := i1 _ (hfix 1 x) (by
      rw [smul_ent_smul_ent]; exact hc 1)
    have hw : MulOpposite.op (ent (L := L) 0 1 (by decide)) • x = 0 := i1 _
      (smul_ent_smul_ent 0 1 1 (by decide) le_rfl x) (by rw [smul_ent_smul_ent]; exact hc 0)
    have h0 : MulOpposite.op (ent (L := L) 0 0 le_rfl) • x = 0 := i0 _ (hfix 0 x) (by
      rw [smul_ent_smul_ent]; exact hw)
    rw [← one_smul (dga L).Aᵐᵒᵖ x, ← MulOpposite.op_one, one_eq_sum_ent, MulOpposite.op_add,
      MulOpposite.op_add, add_smul, add_smul, h0, h1, h2, add_zero, add_zero]
  · intro z
    obtain ⟨y1, hy1, hz1⟩ := s1 (z 1).1 (z 1).2
    obtain ⟨w, hw, hz0⟩ := s1 (z 0).1 (z 0).2
    obtain ⟨y0, hy0, hw0⟩ := s0 w hw
    have hz2 : MulOpposite.op (ent (L := L) 2 2 le_rfl) • (z 2).1 = (z 2).1 := (z 2).2
    refine ⟨y0 + y1 + (z 2).1, funext fun h ↦ Subtype.ext ?_⟩
    rw [hval, smul_add, smul_add]
    fin_cases h
    · change MulOpposite.op (ent (L := L) 0 2 (by decide)) • y0 +
        MulOpposite.op (ent (L := L) 0 2 (by decide)) • y1 +
        MulOpposite.op (ent (L := L) 0 2 (by decide)) • (z 2).1 = (z 0).1
      rw [smul_ent_of_fix _ (by decide) hy1, smul_ent_of_fix _ (by decide) hz2, add_zero,
        add_zero, hz0, hw0, smul_ent_smul_ent]
    · change MulOpposite.op (ent (L := L) 1 2 (by decide)) • y0 +
        MulOpposite.op (ent (L := L) 1 2 (by decide)) • y1 +
        MulOpposite.op (ent (L := L) 1 2 (by decide)) • (z 2).1 = (z 1).1
      rw [smul_ent_of_fix _ (by decide) hy0, smul_ent_of_fix _ (by decide) hz2, add_zero,
        zero_add, hz1]
    · change MulOpposite.op (ent (L := L) 2 2 le_rfl) • y0 +
        MulOpposite.op (ent (L := L) 2 2 le_rfl) • y1 +
        MulOpposite.op (ent (L := L) 2 2 le_rfl) • (z 2).1 = (z 2).1
      rw [smul_ent_of_fix _ (by decide) hy0, smul_ent_of_fix _ (by decide) hy1, hz2, zero_add,
        zero_add]

end HeartPhi

/-! ### The image of `j` -/

section Localization

/-- **Objects of `ker π`-orthogonal type in one degree lie in the image of `j`.** -/
theorem essImage_jFun_heart (hL : IsConnective L) (H : DifferentialGradedModule.{u, u, u} (dga L))
    (hH : ∀ q : ℤ, q ≠ 0 → H.grading q = ⊥) (hS : kernOrth L ((toDerivedCategory' (dga L)).obj H)) :
    (jFun L).essImage ((toDerivedCategory' (dga L)).obj H) := by
  have hl : ∀ a : Fin 2, LinkBij H a 0 := fun a ↦ (kernOrth_obj_iff H).1 hS a 0
  have := isIso_of_bijective (heartPhi hL hH hl) (bijective_heartPhi hL hH hl)
  exact ⟨(toDerivedCategory' L).obj (heartModule hL hH hl),
    ⟨jObjIso _ ≪≫ (asIso ((toDerivedCategory' (dga L)).map (heartPhi hL hH hl))).symm⟩⟩

instance : PreservesColimitsOfShape (Discrete ℕ) (jFun L) := by
  have : IsCompactObject.{u} ((derivedTensorFunctor (colsB L)).obj
      ((toHomotopyCategory (dga L) ⋙ (quasiIsomorphisms' (dga L)).Q).obj
        (regularModule (dga L)))) := isCompactObject_π_regular L
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (jFun L) :=
    preservesColimitsOfShape_discrete_derivedHomFunctor (colsB L) _
  exact preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift.{u, 0})) _

variable {T : FreeGradedQuiverDGA k}

/-- **The localization field of the window input**: an object with no maps from the shifts of
`P` lies in the image of `j`. -/
theorem exists_jFun_iso (hT : ∀ g, -2 ≤ T.deg g) (Z : derivedCategory' (dga T.toDGA))
    (hZ : ∀ n : ℤ, Subsingleton ((kernP T.toDGA)⟦n⟧ ⟶ Z)) :
    ∃ W, Nonempty ((jFun T.toDGA).obj W ≅ Z) := by
  have hL := isConnective_freeQuiver T
  have := isIso_adjπ_counit hT
  have : (jFun T.toDGA).Full := ((adjπ T.toDGA).fullyFaithfulROfIsIsoCounit).full
  have : (jFun T.toDGA).Faithful := ((adjπ T.toDGA).fullyFaithfulROfIsIsoCounit).faithful
  exact mem_essImage_of_adjunction (hB := isConnective_dga hL)
    ⟨fun _ _ h ↦ kernOrth_smartTrunc (isConnective_dga hL) h,
      fun H hH hS ↦ essImage_jFun_heart hL H hH hS⟩
    (derivedTensorFunctor (colsB T.toDGA)) (adjπ T.toDGA) kernOrth_jFun Z (kernOrth_of_kernP hZ)

end Localization

end GorensteinSymmetry.Part4
