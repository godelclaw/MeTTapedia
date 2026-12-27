import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityBatches

/-!
# Changing the input representation of a protocol

A map into an existing input space changes the questions that can be
implemented. It preserves the realized path and the returned value.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

namespace Protocol

def pull (f : X → Y) : Protocol Y V → Protocol X V
  | .stop v => .stop v
  | .ask m q next => .ask m (fun x => q (f x)) (fun r => (next r).pull f)

theorem pull_path (f : X → Y) (p : Protocol Y V) (x : X) :
    (p.pull f).path x = p.path (f x) := by
  induction p with
  | stop => rfl
  | ask m q next ih => simp only [pull, path, ih]

theorem pull_output (f : X → Y) (p : Protocol Y V) (x : X) :
    (p.pull f).output x = p.output (f x) := by
  induction p with
  | stop => rfl
  | ask m q next ih => simp only [pull, output, ih]

end Protocol

theorem Uses.pull {F : (X → Bool) → Prop} {G : (Y → Bool) → Prop} {p : Protocol Y V}
    (h : Uses G p) (f : X → Y) (allow : ∀ q, G q → F (fun x => q (f x))) :
    Uses F (p.pull f) := by
  induction h with
  | stop => exact .stop _
  | ask m q next ok _ ih => exact .ask m _ _ (fun i => allow _ (ok i)) ih

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
