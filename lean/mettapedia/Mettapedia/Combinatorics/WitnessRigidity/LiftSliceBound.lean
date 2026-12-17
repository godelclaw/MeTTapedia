import Mettapedia.Combinatorics.WitnessRigidity.LiftSlice

/-!
# A half-rate obstruction from graph spans

The individual increment choices can depend on the entire input.
A common mask forces independence of the midpoint responses. Thus
each selected site needs a witness dimension. Equality forces an
affine choice of baseline and the stronger bound from sign counting.
-/

open Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Z Y : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y] [AddCommGroup Z]
  [Module F Z] {q : Point I Z → Y} {h : Vec I → Z} {d : I → Bool → Z} {R : Set I}
  [Fintype R]

theorem Solves.axes (s : Solves q h d) (origin : h 0 = 0)
    (inv : Invariant q h R) (good : ∀ i ∈ R, GoodSpan h R i) (bad : ∀ i ∈ R, BadSpan h i) :
    Axes q h (fun i : R => offset (d i))
      (fun i : R => SliceTest.coeff q i.val (centre i.val (mid (d i)))) := by
  have zero : q 0 = 0 := by
    have e := s.base 0
    rw [origin] at e
    exact e
  have p (i : R) : SliceTest q h R i.val (centre i.val (mid (d i))) (offset (d i)) :=
    ⟨s.quad,origin,inv,good _ i.property,bad _ i.property,s.sign_test zero i.val⟩
  refine ⟨s.quad,zero,s.base,origin,?_,fun i => (p i).signs i.property,
    fun i => (p i).along i.property,?_⟩
  · exact joint_mask s.quad s.exact s.base inv (fun i => mid (d i)) _ fun i => (p i).read
  intro i eq
  have a := (p i).at_origin.trans eq
  have v := (s.exact 0 (Pi.single i.val 1)).mp ⟨_,a⟩
  simpa using v i.val rfl

theorem Solves.slice_bound [Module.Finite F Z] (s : Solves q h d) (origin : h 0 = 0)
    (inv : Invariant q h R) (good : ∀ i ∈ R, GoodSpan h R i) (bad : ∀ i ∈ R, BadSpan h i) :
    Fintype.card R ≤ finrank F Z :=
  (s.axes origin inv good bad).bound

theorem Solves.slice_strict [Fintype I] [Nonempty I] {K : Type*} [Fintype K]
    {Q : Point I (Vec K) → Y} {H : Vec I → Vec K} {D : I → Bool → Vec K}
    (s : Solves Q H D) (origin : H 0 = 0)
    (inv : Invariant Q H R) (good : ∀ i ∈ R, GoodSpan H R i) (bad : ∀ i ∈ R, BadSpan H i)
    (many : Fintype.card K ≤ Fintype.card R) :
    Fintype.card I < 2*Fintype.card K :=
  (s.axes origin inv good bad).strict s.exact many

end Mettapedia.Combinatorics.WitnessRigidity.Lift
