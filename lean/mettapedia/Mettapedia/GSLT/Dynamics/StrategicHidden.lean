import Mettapedia.GSLT.Dynamics.StrategicAllowance

/-!
# Hidden branches can change the necessary allowance

The source and target assign different prices to the edges of the
same star. The only possible action gives a constant report. Outcome
labels may distinguish some endpoints. Every target price need only
be covered by some source price at the same outcome.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

namespace Hidden
open BudgetDisclosure Potential

variable {D B : Type} {k : ℕ}

abbrev graph (D : Type) := star Unit D

def root (D : Type) : (graph D).Term := Sum.inl ()

def leaf (i : D) : (graph D).Term := Sum.inr i

def billOf (label : D → B) (f : D → ℕ) :
    Interface (graph D) Unit Unit (Option B) (Multiplicative ℕ) where
  publicStep _ := ((),())
  output x := match (x : Unit ⊕ D) with
    | .inl _ => none
    | .inr i => some (label i)
  price l := match (l.target : Unit ⊕ D) with
    | .inl _ => 1
    | .inr i => Multiplicative.ofAdd (f i)

def start (D : Type) (k : ℕ) : (graph D).Term × Multiplicative ℕ :=
  (root D,Multiplicative.ofAdd k)

def finish (f : D → ℕ) (k : ℕ) (i : D) : (graph D).Term × Multiplicative ℕ :=
  (leaf i,Multiplicative.ofAdd (k+f i))

theorem move (label : D → B) (f : D → ℕ) (k : ℕ) (i : D) :
    (billOf label f).monitor.step (start D k) () () (finish f k i) :=
  ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem only (label : D → B) (f : D → ℕ) (k : ℕ)
    (z : (graph D).Term × Multiplicative ℕ)
    (step : (billOf label f).monitor.step (start D k) () () z) :
    ∃ i, z = finish f k i := by
  obtain ⟨t,c⟩ := z
  change Unit ⊕ D at t
  rcases t with _|i
  · obtain ⟨h,_,_⟩ := step
    cases (show false = true from h.2)
  obtain ⟨_,_,e⟩ := step
  exact ⟨i,Prod.ext rfl e⟩

theorem price_iff (label : D → B) (f g : D → ℕ) :
    permits (billOf label f) (billOf label g) (root D) k ↔
      ∀ i, ∃ j, label i = label j ∧ g i ≤ k + f j := by
  constructor
  · intro all i
    have sim := Monitor.audit_bounds (all 1)
    have legal : (billOf label f).monitor.audit.legal {start D k} [((),())] :=
      ⟨by rintro x (rfl : x = start D k); exact ⟨(),_,move label f k i⟩,trivial⟩
    obtain ⟨z,mem,le⟩ := (sim _ le_rfl legal).1 (finish g 0 i)
      ⟨start D 0,rfl,move label g 0 i⟩
    obtain ⟨x,(rfl : x = start D k),step⟩ := mem
    obtain ⟨j,rfl⟩ := only label f k z step
    refine ⟨j,Option.some.inj le.1,?_⟩
    have h : 0 + g i ≤ k + f j := le.2
    simpa using h
  intro cover n
  let R (x y : (graph D).Term × Multiplicative ℕ) :=
    (x = start D k ∧ y = start D 0) ∨ ∃ i j, x = finish f k j ∧ y = finish g 0 i ∧
      label i = label j ∧ g i ≤ k + f j
  apply Monitor.audit_iff.mpr
  apply Monitor.local_bound (R := R)
  · rintro y (rfl : y = start D 0)
    exact ⟨start D k,rfl,.inl ⟨rfl,rfl⟩⟩
  · rintro x y (⟨rfl,rfl⟩|⟨i,j,rfl,rfl,e,le⟩)
    · exact ⟨rfl,Nat.zero_le k⟩
    exact ⟨congrArg some e,show 0 + g i ≤ k + f j by simpa⟩
  · rintro x y (⟨rfl,rfl⟩|⟨i,j,rfl,rfl,_,_⟩) a ⟨o,z,step⟩
    · obtain ⟨i,_⟩ := only label f k z step
      exact ⟨(),_,move label g 0 i⟩
    obtain ⟨h,_,_⟩ := step
    cases (show false = true from h.1)
  rintro x y (⟨rfl,rfl⟩|⟨i,j,rfl,rfl,_,_⟩) a o z _ step
  · obtain ⟨i,rfl⟩ := only label g 0 z step
    obtain ⟨j,e,le⟩ := cover i
    exact ⟨_,move label f k j,.inr ⟨i,j,rfl,rfl,e,le⟩⟩
  obtain ⟨h,_,_⟩ := step
  cases (show false = true from h.1)

end Hidden
end Mettapedia.GSLT.Dynamics.StrategicObservation
