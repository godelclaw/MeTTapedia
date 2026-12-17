import Mettapedia.Combinatorics.WitnessRigidity.LiftSeparable

/-!
# Separable baselines exclude half-rate

For every ternary exact quadratic projection with independent unit
choices, a spanning baseline with additive contributions from the
individual coordinates requires strictly more than m/2 witness trits.
It also suffices to have k separable coordinates with redundant bends,
even with arbitrary dependence on the other coordinates.
-/

open Finset Function
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I K Z Y : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y] [AddCommGroup Z]
  [Module F Z] {q : Point I Z → Y} {h : Vec I → Z} {R : Set I} {d : I → Bool → Z}

theorem separate_axis (s : Solves q h d) (origin : h 0 = 0) {i : I} (sep : SeparableAt h i)
    (bad : BadSpan h i) (t : F) (z : Z) :
    polar q (vertical I Z z) (graphPt h (Pi.single i t)) = 0 := by
  let L := s.quad.lin (graphPt h (Pi.single i t))
  have sub : Submodule.span F (graphPt h '' {x | x i = 0}) ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    have e := sep.point x t
    rw [← (show x i = 0 from hx),update_eq_self] at e
    have zero : q 0 = 0 := by
      have a := s.base 0
      rw [origin] at a
      exact a
    have sol (y) : q (graphPt h y) = 0 := s.base y
    change polar q (graphPt h (Pi.single i t)) (graphPt h x) = 0
    rw [symmetric,polar,← e,sol,sol,sol,zero]
    simp
  rw [symmetric]
  exact LinearMap.mem_ker.mp (sub (bad z))

variable [Fintype I]

theorem separable_invariant (s : Solves q h d) (origin : h 0 = 0)
    (sep : ∀ i ∈ R, SeparableAt h i) (bad : ∀ i ∈ R, BadSpan h i) : Invariant q h R := by
  classical
  intro x y same z
  let f (a) := polar q (vertical I Z z) (graphPt h a)
  have changeOne (a : Vec I) (i : I) (hi : i ∈ R) (t : F) :
      f a = f (update a i t) := by
    unfold f
    rw [(sep i hi).split a,(sep i hi).point a t,s.quad,s.quad,
      separate_axis s origin (sep i hi) (bad i hi),separate_axis s origin (sep i hi) (bad i hi)]
  have many (A : Finset I) (all : ∀ i ∈ A, i ∈ R)
      (a : Vec I) (off : ∀ i ∉ A, a i = y i) : f a = f y := by
    induction A using Finset.induction_on generalizing a with
    | empty => rw [show a = y from funext fun i => off i (by simp)]
    | @insert i A hi ih =>
      rw [changeOne a i (all i (mem_insert_self ..)) (y i)]
      apply ih (fun j hj => all j (mem_insert_of_mem hj))
      intro j hj
      by_cases ji : j = i
      · subst j; simp
      rw [update_of_ne ji,off j (by simp [ji,hj])]
  exact many (univ.filter (· ∈ R)) (fun _ m => (mem_filter.mp m).2) x
    (by intro i hi; exact same i (by simpa using hi))

variable [Fintype K] [Nonempty I] {Q : Point I (Vec K) → Y}
  {H : Vec I → Vec K} {D : I → Bool → Vec K}

theorem Solves.redundant [Fintype R] (s : Solves Q H D) (origin : H 0 = 0) (sp : Spanning H)
    (sep : ∀ i ∈ R, SeparableAt H i) (red : Redundant (bend H) R)
    (many : Fintype.card K ≤ Fintype.card R) :
    Fintype.card I < 2 * Fintype.card K := by
  have bad (i) (hi : i ∈ R) := (sep i hi).bad sp hi red
  exact s.slice_strict origin (separable_invariant s origin sep bad)
    (fun i hi => (sep i hi).good sep hi red) bad many

theorem Solves.separable (s : Solves Q H D) (origin : H 0 = 0) (sp : Spanning H)
    (sep : ∀ i, SeparableAt H i) :
    Fintype.card I < 2 * Fintype.card K := by
  classical
  by_contra! half
  have a := participating_count (bend H)
  rw [show Module.finrank F (Vec K) = Fintype.card K from Module.finrank_pi _] at a
  exact (s.redundant origin sp (fun i _ => sep i)
    (participating_redundant (bend H)) (by omega)).not_ge half

theorem Solves.ignored [Fintype R] (s : Solves Q H D) (origin : H 0 = 0) (sp : Spanning H)
    (ignored : ∀ i ∈ R, ∀ x t, H (update x i t) = H x)
    (many : Fintype.card K ≤ Fintype.card R) :
    Fintype.card I < 2 * Fintype.card K := by
  have e (i) (hi : i ∈ R) (t : F) : H (Pi.single i t) = 0 := by
    simpa [Pi.single,origin] using ignored i hi 0 t
  apply s.redundant origin sp _ _ many
  · intro i hi x t
    rw [ignored i hi,ignored i hi,e i hi,add_zero]
  intro i hi
  simp [bend,e i hi]

end Mettapedia.Combinatorics.WitnessRigidity.Lift
