import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentSharp
import Mathlib.Logic.Equiv.Option

/-!
# Representing a binary label by readings at a prescribed nonempty set of positions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {W I : Type*}
structure Layout (W I : Type*) where
  route : W → Finset I
  live : ∀ a, (route a).Nonempty

variable (L : Layout W I)

def base (a : W) : L.route a := ⟨_,(L.live a).choose_spec⟩

abbrev Other (a : W) := {i : L.route a // i ≠ base L a}

def slots (a : W) : Option (Other L a) ≃ L.route a := Equiv.optionSubtypeNe (base L a)

abbrev Tape := (a : W) → Finset (Other L a)
abbrev Reading (W I : Type*) := I → W → Bool

def encode (z : W → Bool) (x : Tape L) (i : I) (a : W) :=
  if hi : i ∈ L.route a then Parity.output (z a) (x a) ((slots L a).symm ⟨i,hi⟩) else false

def line (y : Reading W I) (a : W) (j : Option (Other L a)) :=
  y (slots L a j).val a

def decode (y : Reading W I) (a : W) :=
  decide (∃ x, line L y a = Parity.output true x)

theorem line_encode (z : W → Bool) (x : Tape L) (a : W) :
    line L (encode L z x) a = Parity.output (z a) (x a) := by
  funext j
  simp [line,encode,(slots L a j).property]

theorem inverse (z : W → Bool) (x : Tape L) :
    decode L (encode L z x) = z := by
  funext a
  rw [decode,line_encode]
  cases z a
  · simp [Parity.disjoint]
  simp

theorem decoded {y y' : Reading W I} {a : W}
    (h : ∀ i ∈ L.route a, y i = y' i) : decode L y a = decode L y' a := by
  have he : line L y a = line L y' a := by
    funext j
    exact congrFun (h _ (slots L a j).property) a
  rw [decode,decode,he]

def valid (y : Reading W I) (a : W) := decode L y a = true
def trace (_y : Reading W I) := L.route

theorem replay : CompletionMoment.Local (trace L) (CompletionMoment.unit (valid L)) := by
  apply CompletionMoment.replay.mpr
  intro z y a ha he
  exact ⟨rfl,(decoded L he).symm.trans ha⟩

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
