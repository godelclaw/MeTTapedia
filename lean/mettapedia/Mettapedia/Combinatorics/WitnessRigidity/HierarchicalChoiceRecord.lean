import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceExtension
import Mettapedia.Combinatorics.WitnessRigidity.DisclosureReads

/-!
# Measuring strategies on a fixed list
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}

variable {U : Set (X × Y)} {g : Y → X} {f : X → Y}

open Disclosure Disclosure.Strategy
variable {Z O : Type*}


/-- Record every specified bit. Unspecified values are immaterial. -/
def record : List Z → Strategy Z (Z → Bool)
  | [] => .stop (fun _ => false)
  | z :: l => .ask z fun b => bind (fun f => .stop (Function.update f z b)) (record l)

theorem recorded (l : List Z) (b : Z → Bool) :
    (run b (record l)).1 = l ∧ ∀ z ∈ l, (run b (record l)).2 z = b z := by
  induction l with
  | nil => simp [record,run]
  | cons z l ih =>
    simp only [record,run,run_bind,List.append_nil,ih.1]
    refine ⟨trivial,?_⟩
    intro w hw
    by_cases h : w = z
    · simp [h]
    rw [Function.update_of_ne h]
    exact ih.2 w ((List.mem_cons.mp hw).resolve_left h)

def Selects (d : X → X → P) (e : Y → Y → P) (p : Strategy (X × Y) (X → Y)) :=
  ∀ b, feasible d e b → Solves d e b (run b p).2

theorem schedule (l : List (X × Y)) :
    (∃ p, Selects d e p ∧ ∀ b, (run b p).1 = l) ↔ Omit d e {z | z ∉ l} := by
  constructor
  · rintro ⟨p,hp,hl⟩ b
    refine ⟨(run b p).2,?_⟩
    intro c he hc
    have hh := agree p b c fun z hz => he z (not_not.mpr (hl b ▸ hz))
    rw [hh]
    exact hp c hc
  intro h
  choose a ha using h
  refine ⟨bind (fun c => .stop (a c)) (record l),?_,?_⟩
  · intro b hb
    simp only [run_bind,run]
    exact ha _ b (fun z hz => (recorded l b).2 z (not_not.mp hz)) hb
  intro b
  simp [run_bind,run,(recorded l b).1]

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
