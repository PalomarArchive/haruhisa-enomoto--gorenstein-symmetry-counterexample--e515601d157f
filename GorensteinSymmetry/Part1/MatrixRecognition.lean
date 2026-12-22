module

public import GorensteinSymmetry.Part1.MatrixCategory

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! ## Section 5: Arbitrary-dimension `K`-diagram recognition theorem -/

section Recognition

variable {k : Type u} [Field k] {m : ℕ}

/-- The first-coordinate `p → t` matrix unit `J_i` at label `i`. -/
def J_label (X : KRep k m) (i : Vertex) : X.X .p →ₗ[k] X.X .t :=
  X.map (by decide : level .p < level .t) ⟨i, .common (), .common ()⟩

/-- The sum `J = ∑_i J_i : X_p →ₗ[k] X_t`. -/
def J_sum (X : KRep k m) : X.X .p →ₗ[k] X.X .t :=
  ∑ i : Vertex, J_label X i

/-- The extra-coordinate `p → t` matrix unit `J'` at label `t`. -/
def J_extra (X : KRep k m) : X.X .p →ₗ[k] X.X .t :=
  X.map (by decide : level .p < level .t) ⟨.t, .common (), .extra rfl (by decide)⟩

/-- Sum over labels of `p → v` matrix units entering common coordinate `h`. -/
def c_common (X : KRep k m) {v : Vertex} (hv : v ≠ .p) (h : CommonIdx m v) :
    X.X .p →ₗ[k] X.X v :=
  ∑ i : Vertex, X.map (Vertex.level_p_lt_iff.mpr hv) ⟨i, .common (), .common h⟩

/-- The `p → v` matrix unit entering the extra coordinate at label `v`. -/
def c_extra (X : KRep k m) {v : Vertex} (hv : v ≠ .p) : X.X .p →ₗ[k] X.X v :=
  X.map (Vertex.level_p_lt_iff.mpr hv) ⟨v, .common (), .extra rfl hv⟩

/-- Sum over labels of `v → t` matrix units reading common coordinate `h` to the first coordinate. -/
def d_common (X : KRep k m) {v : Vertex} (hv : v ≠ .t) (h : CommonIdx m v) :
    X.X v →ₗ[k] X.X .t :=
  ∑ i : Vertex, X.map (Vertex.level_lt_t_iff.mpr hv) ⟨i, .common h, .common ()⟩

/-- The `v → t` matrix unit reading the extra coordinate at `v` to the first coordinate at `t`. -/
def d_extra (X : KRep k m) {v : Vertex} (hv1 : v ≠ .p) (hv2 : v ≠ .t) : X.X v →ₗ[k] X.X .t :=
  X.map (Vertex.level_lt_t_iff.mpr hv2) ⟨v, .extra rfl hv1, .common ()⟩

/-- The row `(J, J') : X_p × X_p →ₗ[k] X_t`. -/
def tRow (X : KRep k m) : X.X .p × X.X .p →ₗ[k] X.X .t :=
  (J_sum X).coprod (J_extra X)

/-- The test map `(x, y) ↦ (J x + J' y, (J - J_t) y) : X_p × X_p →ₗ[k] X_t × X_t`. -/
def tTest (X : KRep k m) : X.X .p × X.X .p →ₗ[k] X.X .t × X.X .t :=
  LinearMap.prod (tRow X) ((J_sum X - J_label X .t).comp (LinearMap.snd k _ _))

/-- The row of `c_v` maps `(CommonIdx m v → X_p) × X_p →ₗ[k] X_v` at a middle vertex `v`. -/
def midRow (X : KRep k m) {v : Vertex} (hv : v ≠ .p) :
    (CommonIdx m v → X.X .p) × X.X .p →ₗ[k] X.X v :=
  LinearMap.coprod
    { toFun := fun f ↦ ∑ h : CommonIdx m v, c_common X hv h (f h)
      map_add' := fun f g ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [map_smul, Finset.smul_sum] }
    (c_extra X hv)

/-- The column of `d_v` maps `X_v →ₗ[k] (CommonIdx m v → X_t) × X_t` at a middle vertex `v`. -/
def midCol (X : KRep k m) {v : Vertex} (hv1 : v ≠ .p) (hv2 : v ≠ .t) :
    X.X v →ₗ[k] (CommonIdx m v → X.X .t) × X.X .t :=
  LinearMap.prod
    { toFun := fun z h ↦ d_common X hv2 h z
      map_add' := fun _ _ ↦ by funext h; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by funext h; exact map_smul _ _ _ }
    (d_extra X hv1 hv2)

/-- The two recognition conditions characterizing matrix diagrams among arbitrary-dimensional
`K`-representations. -/
structure RecognitionCond (X : KRep k m) : Prop where
  tRow_surj : Function.Surjective (tRow X)
  midRow_surj : ∀ (v : Vertex) (hv1 : v ≠ .p) (_hv2 : v ≠ .t), Function.Surjective (midRow X hv1)
  midCol_inj : ∀ (v : Vertex) (hv1 : v ≠ .p) (hv2 : v ≠ .t), Function.Injective (midCol X hv1 hv2)
  tTest_inj : Function.Injective (tTest X)

namespace KRepHom

variable {X Y : KRep k m} (f : KRepHom X Y)

lemma apply_map {v w} (h : level v < level w) (e : KUnit m v w) (x : X.X v) :
    f.toFun w (X.map h e x) = Y.map h e (f.toFun v x) :=
  LinearMap.congr_fun (f.comm h e) x

lemma apply_tRow (x y : X.X .p) :
    f.toFun .t (tRow X (x, y)) = tRow Y (f.toFun .p x, f.toFun .p y) := by
  simp only [tRow, J_sum, J_label, J_extra, LinearMap.coprod_apply, LinearMap.sum_apply,
    map_add, map_sum, apply_map]

lemma apply_midRow {v} (hv : v ≠ .p) (x : CommonIdx m v → X.X .p) (y : X.X .p) :
    f.toFun v (midRow X hv (x, y)) = midRow Y hv (fun i ↦ f.toFun .p (x i), f.toFun .p y) := by
  simp only [midRow, c_common, c_extra, LinearMap.coprod_apply, LinearMap.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, apply_map]

lemma apply_midCol {v} (hv : v ≠ .p) (ht : v ≠ .t) (x : X.X v) :
    midCol Y hv ht (f.toFun v x) =
      ((fun i ↦ f.toFun .t ((midCol X hv ht x).1 i)), f.toFun .t ((midCol X hv ht x).2)) := by
  apply Prod.ext
  · funext i
    simp only [midCol, d_common, LinearMap.prod_apply, Function.prod, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sum_apply, map_sum, apply_map]
  · exact (f.apply_map _ _ _).symm

lemma apply_tTest (x y : X.X .p) :
    tTest Y (f.toFun .p x, f.toFun .p y) =
      (f.toFun .t (tTest X (x, y)).1, f.toFun .t (tTest X (x, y)).2) := by
  simp only [tTest, J_sum, J_label, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
    LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum,
    apply_map, apply_tRow]

end KRepHom

/-- The four tests are natural in the representation. -/
lemma recognitionCond_of_iso {X Y : KRep k m} (e : KRepIso X Y) (hX : RecognitionCond X) :
    RecognitionCond Y := by
  let f : KRepHom X Y := ⟨fun v ↦ (e.equiv v).toLinearMap, e.comm⟩
  let g : KRepHom Y X := ⟨fun v ↦ (e.equiv v).symm.toLinearMap, e.symm.comm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨⟨x, y⟩, h⟩ := hX.tRow_surj ((e.equiv .t).symm z)
    exact ⟨_, (f.apply_tRow x y).symm.trans ((congrArg _ h).trans ((e.equiv .t).apply_symm_apply z))⟩
  · intro v hv ht z
    obtain ⟨⟨x, y⟩, h⟩ := hX.midRow_surj v hv ht ((e.equiv v).symm z)
    exact ⟨_, (f.apply_midRow hv x y).symm.trans ((congrArg _ h).trans ((e.equiv v).apply_symm_apply z))⟩
  · intro v hv ht x y h
    apply (e.equiv v).symm.injective
    apply hX.midCol_inj v hv ht
    rw [show (e.equiv v).symm x = g.toFun v x from rfl, show (e.equiv v).symm y = g.toFun v y from rfl,
      g.apply_midCol, g.apply_midCol, h]
  · rintro ⟨x, y⟩ ⟨z, w⟩ h
    have eq : (g.toFun .p x, g.toFun .p y) = (g.toFun .p z, g.toFun .p w) :=
      hX.tTest_inj (by rw [g.apply_tTest, g.apply_tTest, h])
    exact Prod.ext ((e.equiv .p).symm.injective (congrArg Prod.fst eq))
      ((e.equiv .p).symm.injective (congrArg Prod.snd eq))

section MatrixTests

variable (L : Vertex → Type u) [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

private lemma commonEntry {v w : Vertex}
    (a : CommonIdx m v) (b : CommonIdx m w) (x : MatrixSpace m L v) (j : Vertex) (γ : CoordIdx m w j) :
    (∑ i, matrixUnitMap (k := k) (v := v) (w := w) (L := L) ⟨i, .common a, .common b⟩ x j γ) =
      if CoordIdx.common b = γ then x j (.common a) else 0 := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [matrixUnitMap]
  · intro i _ hi; simp [matrixUnitMap, hi]

private lemma extraCommon {v : Vertex} (hv : v ≠ .p) (x : MatrixSpace m L .p)
    (j : Vertex) (a : CommonIdx m v) :
    c_extra (matrixDiag k m L) hv x j (.common a) = 0 := by
  by_cases h : v = j
  · subst j; simp [c_extra, matrixDiag, matrixUnitMap]
  · simp [c_extra, matrixDiag, matrixUnitMap, h]

private lemma tRow_common (x y : MatrixSpace m L .p) (j : Vertex) :
    tRow (matrixDiag k m L) (x,y) j (.common ()) = x j (.common ()) := by
  change J_sum (matrixDiag k m L) x j (.common ()) +
    c_extra (matrixDiag k m L) (by decide : Vertex.t ≠ .p) y j (.common ()) = _
  erw [extraCommon (k := k) (v := .t) L]
  simp only [J_sum, J_label, LinearMap.sum_apply, Finset.sum_apply,
    commonEntry (k := k) (m := m) (v := .p) (w := .t) L () (), ↓reduceIte, add_zero]

private lemma tRow_extra (x y : MatrixSpace m L .p) :
    tRow (matrixDiag k m L) (x,y) .t (.extra rfl (by decide)) = y .t (.common ()) := by
  change J_sum (matrixDiag k m L) x .t (.extra rfl (by decide)) + y .t (.common ()) = _
  simp only [J_sum, J_label, LinearMap.sum_apply, Finset.sum_apply,
    commonEntry (k := k) (m := m) (v := .p) (w := .t) L () ()]
  simp

/-- Every last-vertex vector lifts with the second component of its test zero.
In the second input keep just the label of the extra coordinate. -/
lemma matrixDiag_lift_tTest (z : MatrixSpace m L .t) :
    ∃ x y, tTest (matrixDiag k m L) (x,y) = (z,0) := by
  let x : MatrixSpace m L .p := fun i _ ↦ z i (.common ())
  let y : MatrixSpace m L .p := MatrixSpace.single (k := k) .p .t (.common ()) (z .t (.extra rfl (by decide)))
  refine ⟨x, y, Prod.ext ?_ ?_⟩
  · change tRow (matrixDiag k m L) (x,y) = z
    funext j γ
    rcases γ with ⟨⟨⟩⟩ | ⟨rfl, _⟩
    · exact tRow_common L x y j
    · rw [tRow_extra]; exact MatrixSpace.single_apply_same _ _ _ _
  · change J_sum (matrixDiag k m L) y - J_label (matrixDiag k m L) .t y = 0
    rw [sub_eq_zero, J_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem Vertex.t (Finset.mem_univ _)]
    intro i _ h
    simp [J_label, matrixDiag, y, matrixUnitMap_single, Ne.symm h]

/-- Every matrix diagram passes the four tests. -/
theorem matrixDiag_recognitionCond : RecognitionCond (matrixDiag k m L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, y, h⟩ := matrixDiag_lift_tTest (k := k) L z
    exact ⟨(x,y), congrArg Prod.fst h⟩
  · intro v hv _ z
    let x : CommonIdx m v → MatrixSpace m L .p := fun h i _ ↦ z i (.common h)
    let y : MatrixSpace m L .p := fun i _ ↦ if h : v = i then h ▸ z v (.extra rfl hv) else 0
    refine ⟨(x,y), ?_⟩
    funext j γ
    change (∑ a, c_common (matrixDiag k m L) hv a (x a)) j γ + c_extra (matrixDiag k m L) hv y j γ = _
    simp only [c_common, LinearMap.sum_apply, Finset.sum_apply,
      commonEntry (k := k) (m := m) (v := .p) (w := v) L ()]
    rcases γ with ⟨a⟩ | ⟨rfl, _⟩
    · rw [extraCommon (k := k) L]; simp [x]
    · simp [c_extra, matrixUnitMap, y]
  · intro v hv ht z z' h
    funext j γ
    rcases γ with ⟨a⟩ | ⟨rfl, _⟩
    · have hd : d_common (matrixDiag k m L) ht a z = d_common (matrixDiag k m L) ht a z' :=
        congrFun (congrArg Prod.fst h) a
      simpa only [d_common, LinearMap.sum_apply, Finset.sum_apply,
        commonEntry (k := k) (m := m) (v := v) (w := .t) L a (), ↓reduceIte] using
        congrFun (congrFun hd j) (.common ())
    · have hd : d_extra (matrixDiag k m L) hv ht z = d_extra (matrixDiag k m L) hv ht z' := congrArg Prod.snd h
      simpa [d_extra, matrixDiag, matrixUnitMap] using congrFun (congrFun hd v) (.common ())
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h₁ : tRow (matrixDiag k m L) (x,y) = tRow (matrixDiag k m L) (x',y') := congrArg Prod.fst h
    have h₂ : J_sum (matrixDiag k m L) y - J_label (matrixDiag k m L) .t y =
        J_sum (matrixDiag k m L) y' - J_label (matrixDiag k m L) .t y' := congrArg Prod.snd h
    apply Prod.ext <;> funext j a <;> rw [coordIdx_p_eq a]
    · exact (tRow_common (k := k) (m := m) L x y j).symm.trans ((congrFun (congrFun h₁ j) (.common ())).trans (tRow_common (k := k) (m := m) L x' y' j))
    · by_cases ht : Vertex.t = j
      · subst j
        exact (tRow_extra (k := k) (m := m) L x y).symm.trans
          ((congrFun (congrFun h₁ .t) (.extra rfl (by decide))).trans (tRow_extra (k := k) (m := m) L x' y'))
      · have eq := congrFun (congrFun h₂ j) (.common ())
        simp only [Pi.sub_apply, J_sum, J_label, LinearMap.sum_apply, Finset.sum_apply,
          commonEntry (k := k) (m := m) (v := .p) (w := .t) L () ()] at eq
        simpa [matrixDiag, matrixUnitMap, ht] using eq

end MatrixTests

/-- Maps out of a middle vertex to the last one are jointly injective. -/
lemma RecognitionCond.ext_mid {X : KRep k m} (hX : RecognitionCond X) {v}
    (hv : v ≠ .p) (ht : v ≠ .t) {x y : X.X v}
    (h : ∀ e, X.map (Vertex.level_lt_t_iff.mpr ht) e x = X.map (Vertex.level_lt_t_iff.mpr ht) e y) :
    x = y := by
  apply hX.midCol_inj v hv ht
  apply Prod.ext
  · funext a
    change d_common X ht a x = d_common X ht a y
    simp only [d_common, LinearMap.sum_apply, h]
  · exact h _

/-- It suffices to check invertibility at the first vertex. Rows propagate
surjectivity, the last test detects the kernel at the last vertex, and the
columns detect the remaining kernels. -/
lemma bijective_of_bijective_p {L : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    {X : KRep k m} (hX : RecognitionCond X)
    (f : KRepHom (matrixDiag k m L) X) (hp : Function.Bijective (f.toFun .p))
    (v : Vertex) : Function.Bijective (f.toFun v) := by
  have ht : Function.Injective (f.toFun .t) := by
    intro z z' hz
    obtain ⟨x, y, h⟩ := matrixDiag_lift_tTest (k := k) (m := m) L z
    obtain ⟨x', y', h'⟩ := matrixDiag_lift_tTest (k := k) (m := m) L z'
    have he : (f.toFun .p x, f.toFun .p y) = (f.toFun .p x', f.toFun .p y') := by
      apply hX.tTest_inj
      rw [f.apply_tTest, f.apply_tTest, h, h']
      exact Prod.ext hz rfl
    cases hp.1 (congrArg Prod.fst he)
    cases hp.1 (congrArg Prod.snd he)
    exact congrArg Prod.fst (h.symm.trans h')
  by_cases hv : v = .p
  · subst v; exact hp
  by_cases hw : v = .t
  · subst v
    refine ⟨ht, fun z ↦ ?_⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := hX.tRow_surj z
    obtain ⟨u, rfl⟩ := hp.2 x
    obtain ⟨w, rfl⟩ := hp.2 y
    exact ⟨_, f.apply_tRow u w⟩
  constructor
  · intro x y h
    apply (matrixDiag_recognitionCond (k := k) (m := m) L).ext_mid hv hw
    intro e
    apply ht
    rw [f.apply_map, f.apply_map, h]
  · intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := hX.midRow_surj v hv hw z
    obtain ⟨w, rfl⟩ := hp.2 y
    choose g hg using fun i ↦ hp.2 (x i)
    exact ⟨_, (f.apply_midRow hv g w).trans (by rw [show (fun i ↦ f.toFun .p (g i)) = x from funext hg])⟩

/-- **Sufficiency**: any arbitrary-dimensional `K`-representation `X` satisfying
`RecognitionCond X` is isomorphic to `matrixDiag k m L` for a family of `k`-vector spaces `L`. -/
theorem iso_matrixDiag_of_recognitionCond (X : KRep k m) (hX : RecognitionCond X) :
    ∃ (L : Vertex → Type u) (_ : ∀ i, AddCommGroup (L i)) (_ : ∀ i, Module k (L i)),
      Nonempty (KRepIso (matrixDiag k m L) X) := by
  -- Step 1: J_sum X is injective.
  have hJ_inj : Function.Injective (J_sum X) := by
    intro x₁ x₂ h
    have ht : tTest X (x₁, 0) = tTest X (x₂, 0) := by
      simp [tTest, tRow, h]
    exact congrArg Prod.fst (hX.tTest_inj ht)
  -- Step 2: Split midRow at vertex o to define π_i : X_p →ₗ[k] X_p.
  have ho1 : Vertex.o ≠ Vertex.p := by decide
  have ho2 : Vertex.o ≠ Vertex.t := by decide
  obtain ⟨s_o, hs_o⟩ := (midRow X ho1).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hX.midRow_surj .o ho1 ho2))
  let u_o : Vertex → (X.X .p →ₗ[k] X.X .o) :=
    fun i ↦ X.map (by decide : level .p < level .o) ⟨i, .common (), .common ()⟩
  let π : Vertex → (X.X .p →ₗ[k] X.X .p) :=
    fun i ↦ (LinearMap.proj ()).comp ((LinearMap.fst k _ _).comp (s_o.comp (u_o i)))
  let ρ : Vertex → (X.X .p →ₗ[k] X.X .p) :=
    fun i ↦ (LinearMap.snd k _ _).comp (s_o.comp (u_o i))
  have hsplit : ∀ i : Vertex,
      (c_common X ho1 ()).comp (π i) + (c_extra X ho1).comp (ρ i) = u_o i := by
    intro i
    ext x
    have h := LinearMap.congr_fun hs_o (u_o i x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, midRow, LinearMap.coprod_apply,
      LinearMap.coe_mk, AddHom.coe_mk] at h
    have hsum : (∑ h' : CommonIdx m .o, c_common X ho1 h' ((s_o (u_o i x)).1 h')) =
        c_common X ho1 () ((s_o (u_o i x)).1 ()) := by
      change ∑ h' : Unit, _ = _
      simp
    rw [hsum] at h
    exact h
  -- Postcompose the splitting by an arbitrary coordinate at the last vertex.
  have hselect (l i : Vertex) (β : CoordIdx m .t l) :
      (X.map (by decide : level .p < level .t) ⟨l, .common (), β⟩).comp (π i) =
        if l = i then X.map (by decide : level .p < level .t) ⟨l, .common (), β⟩ else 0 := by
    let d := X.map (by decide : level .o < level .t) ⟨l, .common (), β⟩
    have hd (j : Vertex) : d.comp (u_o j) =
        if l = j then X.map (by decide : level .p < level .t) ⟨l, .common (), β⟩ else 0 := by
      by_cases hj : l = j
      · subst j
        rw [ite_eq_left rfl]
        exact X.map_comp_same (by decide : level .p < level .o) (by decide : level .o < level .t)
          l (.common ()) (.common ()) β
      · rw [ite_eq_right hj]
        exact X.map_comp_ne_label (by decide : level .p < level .o) (by decide : level .o < level .t)
          (Ne.symm hj) (.common ()) (.common ()) (.common ()) β
    have hc : d.comp (c_common X ho1 ()) =
        X.map (by decide : level .p < level .t) ⟨l, .common (), β⟩ := by
      change d.comp (∑ j, u_o j) = _
      ext x
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      rw [Finset.sum_eq_single l]
      · exact LinearMap.congr_fun ((hd l).trans (ite_eq_left rfl)) x
      · exact fun j _ hj ↦ LinearMap.congr_fun ((hd j).trans (ite_eq_right hj.symm)) x
      · simp
    have hx : d.comp (c_extra X ho1) = 0 := by
      by_cases hl : Vertex.o = l
      · subst l
        exact X.map_comp_ne_coord (by decide : level .p < level .o) (by decide : level .o < level .t)
          .o (.common ()) (by rintro ⟨⟩) β
      · exact X.map_comp_ne_label (by decide : level .p < level .o) (by decide : level .o < level .t)
          hl (.common ()) (.extra rfl ho1) (.common ()) β
    have h := congrArg (fun f ↦ d.comp f) (hsplit i)
    rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc (ρ i),
      hc, hx, LinearMap.zero_comp, add_zero, hd] at h
    exact h
  have hJl_π : ∀ l i : Vertex, (J_label X l).comp (π i) = if l = i then J_label X l else 0 :=
    fun l i ↦ hselect l i (.common ())
  have hJsum_π (i : Vertex) : (J_sum X).comp (π i) = J_label X i := by
    ext x
    change J_sum X (π i x) = _
    rw [J_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · exact LinearMap.congr_fun ((hJl_π i i).trans (ite_eq_left rfl)) x
    · exact fun j _ hj ↦ LinearMap.congr_fun ((hJl_π j i).trans (ite_eq_right hj)) x
    · simp
  -- Step 4: π_i are orthogonal idempotents summing to id.
  have hπ_comp : ∀ i j : Vertex, (π i).comp (π j) = if i = j then π i else 0 := by
    intro i j
    ext x
    apply hJ_inj
    have hL := LinearMap.congr_fun (hJsum_π i) (π j x)
    have hM := LinearMap.congr_fun (hJl_π i j) x
    simp only [LinearMap.comp_apply] at hL hM ⊢
    rw [hL, hM]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact (LinearMap.congr_fun (hJsum_π i) x).symm
    · simp [hij]
  have hπ_sum : (∑ i : Vertex, π i) = LinearMap.id := by
    ext x
    apply hJ_inj
    simp only [LinearMap.sum_apply, LinearMap.id_apply, map_sum]
    have h : ∀ i, J_sum X (π i x) = J_label X i x := fun i ↦ LinearMap.congr_fun (hJsum_π i) x
    simp only [h]
    rfl
  -- Step 5: Define L i := range (π i) and construct Φ : matrixDiag k m L ≅ X.
  let L : Vertex → Type u := fun i ↦ LinearMap.range (π i)
  have hmem_π : ∀ (i j : Vertex) (a : L i), π j a.val = if i = j then a.val else 0 := by
    intro i j ⟨v, x, hx⟩
    dsimp only
    rw [← hx]
    have h := LinearMap.congr_fun (hπ_comp j i) x
    simp only [LinearMap.comp_apply] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  -- The assertion for a middle vertex follows by postcomposition to the last one.
  have hunit_π : ∀ {w : Vertex} (hw : w ≠ .p) (l i : Vertex) (β : CoordIdx m w l) (x : X.X .p),
      l ≠ i → X.map (Vertex.level_p_lt_iff.mpr hw) ⟨l, .common (), β⟩ (π i x) = 0 := by
    intro w hw l i β x hli
    have ht (γ : CoordIdx m .t l) :
        X.map (by decide : level .p < level .t) ⟨l, .common (), γ⟩ (π i x) = 0 := by
      have h := hselect l i γ
      rw [ite_eq_right hli] at h
      exact LinearMap.congr_fun h x
    by_cases hwt : w = .t
    · subst w; exact ht β
    apply hX.ext_mid hw hwt
    rintro ⟨j, α, γ⟩
    rw [map_zero, ← LinearMap.comp_apply, X.map_comp]
    by_cases hlj : l = j
    · subst j
      rw [KUnit.comp?_same_iff]
      split_ifs
      · exact ht γ
      · rfl
    · rw [KUnit.comp?_ne_label hlj]; rfl
  -- Define Φ_v : MatrixSpace m L v →ₗ[k] X.X v uniformly:
  -- at p: sum of inclusions; at v ≠ p: sum of X.map ⟨i, .common (), γ⟩ (f i γ).val!
  let Φ_p : MatrixSpace m L .p →ₗ[k] X.X .p :=
    { toFun := fun f ↦ ∑ i : Vertex, (f i (.common ())).val
      map_add' := fun f g ↦ by
        rw [← Finset.sum_add_distrib]
        rfl
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        rfl }
  let Φ_ne_p : ∀ {v : Vertex}, v ≠ .p → (MatrixSpace m L v →ₗ[k] X.X v) := fun {v} hv ↦
    { toFun := fun f ↦
        ∑ i : Vertex, ∑ γ : CoordIdx m v i,
          X.map (Vertex.level_p_lt_iff.mpr hv) ⟨i, .common (), γ⟩ (f i γ).val
      map_add' := fun f g ↦ by
        simp only [← Finset.sum_add_distrib, ← map_add]
        rfl
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, ← map_smul]
        rfl }
  let Φ : ∀ v : Vertex, MatrixSpace m L v →ₗ[k] X.X v := fun v ↦
    if hv : v = .p then hv ▸ Φ_p else Φ_ne_p hv
  -- Helper: Φ_p is bijective.
  have hΦ_p_bij : Function.Bijective (Φ .p) := by
    let ψ_p : X.X .p → MatrixSpace m L .p := fun x i _ ↦ ⟨π i x, ⟨x, rfl⟩⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ_p, ?_, ?_⟩
    · intro f
      funext j α
      rw [coordIdx_p_eq α]
      apply Subtype.ext
      simp only [ψ_p, Φ, Φ_p, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      rw [Finset.sum_eq_single j]
      · exact hmem_π j j (f j (.common ())) |>.trans (ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0))
      · intro i _ hi
        exact (hmem_π i j (f i (.common ()))).trans (ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hi))
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro x
      simp only [ψ_p, Φ, Φ_p, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      exact LinearMap.congr_fun hπ_sum x
  -- Helper: evaluate Φ on single elements.
  have hΦ_single_p : ∀ (i : Vertex) (a : L i),
      Φ .p (MatrixSpace.single (k := k) .p i (.common ()) a) = a.val := by
    intro i a
    simp only [Φ, Φ_p, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [MatrixSpace.single_apply_ne_label .p (Ne.symm hj)]; rfl
    · intro h; exact absurd (Finset.mem_univ i) h
  have hΦ_single_ne_p : ∀ {v : Vertex} (hv : v ≠ .p) (i : Vertex) (γ : CoordIdx m v i) (a : L i),
      Φ v (MatrixSpace.single (k := k) v i γ a) =
        X.map (Vertex.level_p_lt_iff.mpr hv) ⟨i, .common (), γ⟩ a.val := by
    intro v hv i γ a
    simp only [Φ, Φ_ne_p, hv, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single γ]
      · simp
      · intro γ' _ hγ'
        rw [MatrixSpace.single_apply_eq_ite, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm hγ')]
        exact map_zero _
      · intro h; exact absurd (Finset.mem_univ γ) h
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro γ' _
      rw [MatrixSpace.single_apply_ne_label v (Ne.symm hj)]
      exact map_zero _
    · intro h; exact absurd (Finset.mem_univ i) h
  let f : KRepHom (matrixDiag k m L) X :=
    { toFun := Φ
      comm := by
        intro u w huw e
        rcases e with ⟨l, α, β⟩
        apply LinearMap.ext; intro f
        change Φ w (matrixUnitMap ⟨l, α, β⟩ f) = X.map huw ⟨l, α, β⟩ (Φ u f)
        rw [← MatrixSpace.sum_single (k := k) u f]
        simp only [map_sum]
        refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun γ _ ↦ ?_))
        have hw : w ≠ .p := Vertex.ne_p_of_level_lt huw
        by_cases hu : u = .p
        · subst hu
          rw [coordIdx_p_eq γ, coordIdx_p_eq α, hΦ_single_p, matrixUnitMap_single]
          by_cases hil : i = l
          · subst hil
            simp only [↓reduceDIte, ↓reduceIte, hΦ_single_ne_p hw]
          · simp only [dite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hil), map_zero]
            have ha : (f i (.common ())).val = π i (f i (.common ())).val :=
              ((hmem_π i i _).trans (ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0))).symm
            rw [ha]
            exact (hunit_π hw l i β _ (Ne.symm hil)).symm
        · rw [hΦ_single_ne_p hu, matrixUnitMap_single]
          have hcomp := LinearMap.congr_fun
            (X.map_comp (Vertex.level_p_lt_iff.mpr hu) huw ⟨l, α, β⟩ ⟨i, .common (), γ⟩)
            (f i γ).val
          simp only [LinearMap.comp_apply] at hcomp
          rw [hcomp]
          by_cases hil : i = l
          · subst hil
            by_cases hγα : γ = α
            · subst hγα
              simp only [↓reduceDIte, ↓reduceIte, KUnit.comp?_same, hΦ_single_ne_p hw]
            · simp [KUnit.comp?_same_iff, hγα]
          · simp [KUnit.comp?_ne_label hil, hil] }
  exact ⟨L, inferInstance, inferInstance, ⟨{
    equiv := fun v ↦ LinearEquiv.ofBijective (Φ v) (bijective_of_bijective_p hX f hΦ_p_bij v)
    comm := fun h e ↦ f.comm h e }⟩⟩

/-- **Arbitrary-dimension `K`-diagram recognition theorem**: a `K`-representation `X` of
arbitrary dimension is isomorphic to a matrix diagram `matrixDiag k m L` if and only if
it satisfies `RecognitionCond X`. -/
theorem kRep_recognition_iff (X : KRep k m) :
    (∃ (L : Vertex → Type u) (_ : ∀ i, AddCommGroup (L i)) (_ : ∀ i, Module k (L i)),
      Nonempty (KRepIso (matrixDiag k m L) X)) ↔ RecognitionCond X := by
  constructor
  · rintro ⟨L, _, _, ⟨e⟩⟩
    exact recognitionCond_of_iso e (matrixDiag_recognitionCond L)
  · exact iso_matrixDiag_of_recognitionCond X

end Recognition

end GorensteinSymmetry.Part1
