import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingPower

/-!
# A symmetric coordinate relation with many simultaneous demands
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Ladder
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


abbrev Digit := Fin 11
abbrev Word := Digit × Digit × Digit × Digit
abbrev Flags := Bool × Bool × Bool × Bool

def active (i : Digit) : Bool := decide (i.val < 3)

def bits (x : Word) : Flags :=
  (active x.1, active x.2.1, active x.2.2.1, active x.2.2.2)

/-- A site requests its own position and the adjacent positions on the
other side of the ladder. -/
def neighbors (a : Flags) : Flags :=
  (a.1 || a.2.1, a.1 || a.2.1 || a.2.2.1,
    a.2.1 || a.2.2.1 || a.2.2.2, a.2.2.1 || a.2.2.2)

def idle (a : Flags) : Flags := (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2)

def need : Word → Flags := neighbors ∘ bits
def offer : Word → Flags := idle ∘ bits

def coin (f : Bool → ℕ) := 8*f false + 3*f true

theorem single (f : Bool → ℕ) : ∑ i : Digit, f (active i) = coin f := by
  simp only [Digit,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f true + (f true + (f true + (f false + (f false + (f false +
    (f false + (f false + (f false + (f false + f false))))))))) = _
  unfold coin
  ring

def weigh (f : Flags → ℕ) :=
  coin fun a => coin fun b => coin fun c => coin fun d => f (a,b,c,d)

theorem weight (f : Flags → ℕ) : ∑ x, f (bits x) = weigh f := by
  simp only [Fintype.sum_prod_type,bits]
  unfold weigh
  rw [← single]
  apply sum_congr rfl
  intro i _
  rw [← single]
  apply sum_congr rfl
  intro j _
  rw [← single]
  apply sum_congr rfl
  intro k _
  rw [← single]

def mark (Q : Flags → Prop) (a : Flags) : ℕ := if Q a then 1 else 0

theorem weight_mass (g : Flags → Flags) (Q : Flags → Prop) :
    mass (g ∘ bits) Q = weigh (mark Q ∘ g) := by
  rw [mass_sum,← weight]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.Ladder
