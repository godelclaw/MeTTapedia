import Mettapedia.Combinatorics.WitnessRigidity.InterleavingJoint

/-!
# The two serial schedules
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
variable {a : Profile X} {b : Profile Y} {p : X → Prop} {q : Y → Prop}
def Serial (a : Profile X) (b : Profile Y) (R : X → Y → Prop) :=
  a (fun x => b (R x)) ∨ b (fun y => a (fun x => R x y))

theorem terminal {x : X} (hh : h.summary (R x)) : Joint R (.done x) h := by
  induction h with
  | done y => exact .endAt hh
  | choose a _ ih => obtain ⟨i,hi⟩ := hh; exact .right i (ih _ hi)
  | reveal a _ ih => exact .seeRight (fun i => ih i (hh i))

theorem left_first (hp : g.summary (fun x => h.summary (R x))) : Joint R g h := by
  induction g with
  | done x => exact terminal hp
  | choose a _ ih => obtain ⟨i,hi⟩ := hp; exact .left i (ih _ hi)
  | reveal a _ ih => exact .seeLeft (fun i => ih i (hp i))

theorem serial (hp : Serial g.summary h.summary R) : Joint R g h := by
  rcases hp with hl|hr
  · exact left_first hl
  exact (left_first (R := fun y x => R x y) hr).swap

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
