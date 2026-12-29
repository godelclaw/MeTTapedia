import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutBarrier

/-!
# Simultaneous cuts of a formula with repeated inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}


/-- Closed regions have fixed owners. A cut sends shared input bits once
and subtree answers separately for each test. -/
structure Panel (I Y : Type*) where
  closed : Finset I
  owner : I → Finset I
  common : Finset I
  tests : Finset (Scheme Y I)
  count : ℕ

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}

def Panel.Agrees (p : Panel I Y) (y : Finset I → Bits I) (w : Bits Y) :=
  ∀ j k, AgreeOn p.common (y j) (y k) ∧
    ∀ c ∈ p.tests, evalAt c (y j) w = evalAt c (y k) w

def Panel.read (p : Panel I Y) (y : Finset I → Bits I) (j : Finset I) (i : I) :=
  if i ∈ p.closed then y (p.owner i) i else y j i

/-- U is the set of inputs assigned to this subtree. A bit read by several
subtrees has just one home. B contains inputs also read outside the subtree. -/
structure Positioned (a : Scheme Y I) (B U : Finset I) : Prop where
  sub : U ⊆ scope a
  rest : scope a ⊆ U ∪ B

structure Correct (p : Panel I Y) (a : Scheme Y I) (B U : Finset I) (r t : ℕ) : Prop where
  inside : p.closed ⊆ U
  shared : p.closed ∩ B ⊆ p.common
  copies : p.common ⊆ WitnessCut.copies a B
  inputs : p.common.card ≤ p.count * r
  outputs : p.tests.card ≤ p.count
  cost : p.count * (t+1) ≤ p.closed.card
  small : ∀ i ∈ p.closed, i ∈ p.owner i ∧ (p.owner i).card ≤ 2*t
  eval : ∀ {y w}, p.Agrees y w → ∀ j z, AgreeOn (scope a) z (p.read y j) →
    evalAt a z w = evalAt a (y j) w

def blank (I Y : Type*) : Panel I Y := ⟨∅,fun _ => ∅,∅,∅,0⟩

theorem blank_correct (a : Scheme Y I) (B U : Finset I) (r t : ℕ) :
    Correct (blank I Y) a B U r t := by
  constructor
  · simp [blank]
  · simp [blank]
  · simp [blank]
  · simp [blank]
  · simp [blank]
  · simp [blank]
  · simp [blank]
  intro y w _ j z h
  exact AgreeOn.eval (by simpa [Panel.read,blank,AgreeOn] using h) _

theorem Correct.neg (h : Correct p a B U r t) : Correct p (neg a) B U r t := by
  refine ⟨h.inside,h.shared,?_,h.inputs,h.outputs,h.cost,h.small,?_⟩
  · simpa [WitnessCut.copies] using h.copies
  intro y w he j z hz
  exact congrArg Bool.not (h.eval he j z hz)

theorem Correct.cross (h : Correct p a B U r t) (he : p.Agrees y w)
    {i : I} (hi : i ∈ B) (j : Finset I) : p.read y j i = y j i := by
  unfold Panel.read
  split
  · next hx => exact (he _ _).1 i (h.shared (mem_inter.mpr ⟨hx,hi⟩))
  exact rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
