module

public import GorensteinSymmetry.Part4.WindowTests

/-! # The second localization: test orthogonality on `D(L)`

An object `W` of `D(L)` passes the tests when `j W` is right orthogonal to all shifts of the
test objects. For `W = Q M` this says that every test is exact in the middle on every
cohomology representation `H^q(M)` (`testS_obj_iff`). The condition is stable under smart
truncation (`testS_smartTrunc`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Part1 DirectedStructure Window

universe u

variable {k : Type u} [Field k]

/-! ### Cohomology of smart truncations -/

section Trunc

variable {L : DifferentialGradedAlgebra.{u, u} k} (hL : IsConnective L)
  (M : DifferentialGradedModule.{u, u, u} L) (N : ℤ)

/-- The inclusion `τ_{≤ N} M ⟶ M` on elements. -/
abbrev truncIncl : (smartTrunc M N hL).M →ₗ[k] M.M := (smartTruncSubmodule M N).subtype

lemma truncIncl_mem (n : ℤ) (x : (smartTrunc M N hL).M) (hx : x ∈ (smartTrunc M N hL).grading n) :
    truncIncl hL M N x ∈ M.grading n :=
  smartTruncPiece_le_grading M N n hx

/-- `H^q(τ_{≤ N} M) ⟶ H^q(M)`. -/
abbrev truncHq (q : ℤ) : Hq (smartTrunc M N hL) q →ₗ[k] Hq M q :=
  Hq.map _ q (truncIncl hL M N) (truncIncl_mem hL M N) (fun _ ↦ rfl)

variable {M N}

lemma truncHq_mk {q : ℤ} (x : (smartTrunc M N hL).M) (hx hd) :
    truncHq hL M N q (Hq.mk _ q x hx hd) =
      Hq.mk M q x.1 (truncIncl_mem hL M N q x hx) (congrArg Subtype.val hd) :=
  Hq.map_mk _ _ _ _ _ _

lemma truncHq_bijective {q : ℤ} (hq : q ≤ N) : Function.Bijective (truncHq hL M N q) := by
  have hlift : ∀ x : M.M, x ∈ M.grading q → M.d x = 0 → x ∈ smartTruncPiece M N q := by
    intro x hx hdx
    rcases hq.lt_or_eq with h | h
    · exact (mem_smartTruncPiece_of_lt M N h).2 hx
    · subst h; exact (mem_smartTruncPiece_self M q).2 ⟨hx, hdx⟩
  have hlift1 : ∀ w ∈ M.grading (q - 1), w ∈ smartTruncPiece M N (q - 1) :=
    fun w hw ↦ (mem_smartTruncPiece_of_lt M N (by omega)).2 hw
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
  · induction c using Hq.induction with
    | h x hx hd =>
      rw [truncHq_mk] at hc
      obtain ⟨y, hy, hyx⟩ := (Hq.mk_eq_zero_iff M q _ _ _).1 hc
      exact (Hq.mk_eq_zero_iff _ _ _ _ _).2
        ⟨truncElem hL M N (hlift1 y hy), hlift1 y hy, Subtype.ext hyx⟩
  · induction c using Hq.induction with
    | h x hx hd =>
      exact ⟨Hq.mk _ q (truncElem hL M N (hlift x hx hd)) (hlift x hx hd) (Subtype.ext hd),
        truncHq_mk hL _ _ _⟩

lemma subsingleton_truncHq {q : ℤ} (hq : N < q) : Subsingleton (Hq (smartTrunc M N hL) q) := by
  refine ⟨fun c c' ↦ ?_⟩
  have h0 : ∀ c : Hq (smartTrunc M N hL) q, c = 0 := fun c ↦ by
    induction c using Hq.induction with
    | h x hx hd =>
      have : x = 0 := Subtype.ext (by
        change x.1 ∈ smartTruncPiece M N q at hx
        rw [smartTruncPiece_eq_bot M N hq] at hx
        exact hx)
      subst this
      exact (Hq.mk_eq_zero_iff _ _ _ _ _).2 ⟨0, zero_mem _, map_zero _⟩
  rw [h0 c, h0 c']

end Trunc

/-! ### Test orthogonality on `D(L)` -/

section TestS

attribute [local instance] Part5.hasFiniteBiproducts_derivedCategory'

variable {L : DifferentialGradedAlgebra.{u, u} k} (hL : IsConnective L)
  {π : L.Hom (DifferentialGradedAlgebra.degreeZero k (RelationH0 k))} (hπ : IsH0Quotient π)
  {ev : Vertex → DGIdem L} (hev : ∀ v, π.toAlgebraHom (ev v).val = relationVertex k v)

/-- **Objects of `D(L)` passing all tests**: `j W` is right orthogonal to all shifts of the
test objects. -/
def testS : ObjectProperty (derivedCategory' L) := (testOrth hL hπ hev).inverseImage (jFun L)

instance : (testS hL hπ hev).IsTriangulated := by unfold testS; infer_instance

instance : (testS hL hπ hev).IsClosedUnderIsomorphisms := by unfold testS; infer_instance

variable {hL hπ hev}

/-- **A dg module passes the tests iff every test is exact in the middle on all of its
cohomology representations.** -/
theorem testS_obj_iff (M : DifferentialGradedModule.{u, u, u} L) :
    testS hL hπ hev ((toDerivedCategory' L).obj M) ↔
      ∀ (q : ℤ) (t : KTestIdx),
        (allKTests k m₀ m₀_pos t).IsExactAtMid (cohARep hL hπ M q).toKRep := by
  rw [← testOrth_rowsMod_iff (hev := hev) M]
  exact ⟨fun h ↦ (testOrth hL hπ hev).prop_of_iso (jObjIso M) h,
    fun h ↦ (testOrth hL hπ hev).prop_of_iso (jObjIso M).symm h⟩

omit [Field k] in
lemma isExactAtMid_of_subsingleton {k : Type u} [Field k] {m : ℕ} (T : ThreeTermKTest k m)
    (X : KRep k m) (h : ∀ v, Subsingleton (X.X v)) : T.IsExactAtMid X := by
  ext y
  have : y = 0 := funext fun b ↦ Subsingleton.elim _ _
  subst this
  exact ⟨fun _ ↦ zero_mem _, fun _ ↦ zero_mem _⟩

/-- **Passing the tests is stable under smart truncation.** -/
theorem testS_smartTrunc (M : DifferentialGradedModule.{u, u, u} L) (N : ℤ)
    (h : testS hL hπ hev ((toDerivedCategory' L).obj M)) :
    testS hL hπ hev ((toDerivedCategory' L).obj (smartTrunc M N hL)) := by
  rw [testS_obj_iff] at h ⊢
  intro q t
  rcases le_or_gt q N with hq | hq
  · let e : ARepIso (cohARep hL hπ (smartTrunc M N hL) q) (cohARep hL hπ M q) :=
      cohARepIso (LinearEquiv.ofBijective _ (truncHq_bijective hL hq))
        (fun a c ↦ h0Act_map hL hπ _ q _ (truncIncl_mem hL M N) (fun _ ↦ rfl)
          (fun _ _ _ ↦ rfl) a c)
    exact (allKTests k m₀ m₀_pos t).isExactAtMid_of_iso
      { equiv := e.symm.equiv, comm := fun hvw u ↦ e.symm.comm _ } (h q t)
  · refine isExactAtMid_of_subsingleton _ _ fun v ↦ ?_
    have := subsingleton_truncHq hL (M := M) hq
    exact ⟨fun y y' ↦ Subtype.ext (Subsingleton.elim _ _)⟩

end TestS

end GorensteinSymmetry.Part4
