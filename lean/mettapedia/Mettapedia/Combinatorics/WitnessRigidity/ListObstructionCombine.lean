import Mettapedia.Combinatorics.WitnessRigidity.ListObstructionSegment

/-!
# Composing independent restrictions on disjoint lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {x y z : V → Colour} {a b c d : Colour}

def Ensure (E : V → V → Prop) (p : List V) (P : (V → Colour) → Prop) :=
  ∃ x, ∀ y, Proper E y → Allows x p y → P y

variable {P Q : (V → Colour) → Prop}

theorem Ensure.join (h : Ensure E p P) (k : Ensure E q Q) (apart : List.Disjoint p q) :
    Ensure E (p++q) (fun y => P y ∧ Q y) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz⟩ := k
  refine ⟨fun i => if i ∈ p then x i else z i,?_⟩
  intro y good ok
  constructor
  · apply hx y good
    intro i hi
    simpa [hi] using ok i (List.mem_append_left _ hi)
  apply hz y good
  intro i hi
  have ne : i ∉ p := fun hp => apart hp hi
  simpa [ne] using ok i (List.mem_append_right _ hi)

theorem Ensure.exclude (h : Ensure E p P) (fresh : u ∉ p) (a : Colour) :
    Ensure E (u::p) (fun y => P y ∧ y u ≠ a) := by
  have unit : Ensure E [u] (fun y => y u ≠ a) :=
    ⟨fun _ => a,fun _ _ ok => ok u List.mem_cons_self⟩
  have pair := unit.join h (by simpa)
  obtain ⟨x,hx⟩ := pair
  exact ⟨x,fun y good hy => (hx y good hy).symm⟩

theorem Bars.rule (h : Bars E u p v a b) :
    Ensure E p (fun y => y u = a → y v ≠ b) := h

theorem Bars.forbid (h : Bars E u p u a a) :
    Ensure E p (fun y => y u ≠ a) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun y good hy e => hx y good hy e e⟩

theorem Ensure.implies (h : Ensure E p P) (le : ∀ y, P y → Q y) : Ensure E p Q := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun y good hy => le y (hx y good hy)⟩

theorem Seg.alternate (h : Seg E u p v) (legal : Proper E y)
    (allowed : Allows (fun _ => c) p y) (eu : y u ≠ c) (ev : y v ≠ c) :
    (u::p).length % 2 = 0 ↔ y u = y v := by
  induction p generalizing u with
  | nil =>
    have e : E u v := (List.isChain_cons_cons.mp h).1
    simp [legal u v e]
  | cons w t ih =>
    obtain ⟨edge,path⟩ := List.isChain_cons_cons.mp h
    have ew := allowed w List.mem_cons_self
    have aux := ih path (fun i hi => allowed i (List.mem_cons_of_mem _ hi)) ew
    have eq : y u = y v ↔ y w ≠ y v :=
      ⟨fun e => fun e' => legal _ _ edge (e.trans e'.symm),
        fun ne => (remaining (legal u w edge) eu ne ev.symm ew).symm⟩
    rw [eq,Ne,← aux]
    simp only [List.length_cons]
    omega

end Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
