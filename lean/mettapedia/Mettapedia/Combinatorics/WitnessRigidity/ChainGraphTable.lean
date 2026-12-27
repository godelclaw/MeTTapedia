import Mettapedia.Combinatorics.WitnessRigidity.ChainGraphNodes

/-!
# Extending a table of local colours by one new triangle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {A X Y : Type*}

noncomputable section

open Node

abbrev Table (A : Type*) := Node A → Input A → Colour

def agrees (x : Input A) (c : Node A → Colour) :=
  (∀ a, c (.fixed a) = a) ∧ (∀ i, c (.input i) = paint (x i))

structure Local (o : A → Bool) (C : Table A) : Prop where
  colours : ∀ x, agrees x (fun v => C v x)
  owner : ∀ v, privateMap o (C v)

def initTable : Table A
  | .fixed a,_ => a
  | .input i,x => paint (x i)
  | .inner _ _,_ => 2

def extend (C : Table A) (t : ℕ) (a b : Input A → Colour) (q : Signal A) : Table A
  | .inner j z =>
      if j = t then
        if z = 0 then a else if z = 1 then b else fun x => paint (q x)
      else C (.inner j z)
  | v => C v

variable {o : A → Bool} {s : List A} {C : Table A} {q : Signal A}
  {a b : Input A → Colour}

theorem init_local (o : A → Bool) : Local o initTable := by
  refine ⟨fun _ => ⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro v
  cases v with
  | fixed _ | inner _ _ => exact ⟨true,fun _ _ _ => rfl⟩
  | input i => exact ⟨o i,fun x y h => congrArg paint (h i rfl)⟩

theorem Local.extend_table (h : Local o C) (t : ℕ) (ha : privateMap o a)
    (hb : privateMap o b) (hq : privateMap o q) : Local o (extend C t a b q) := by
  refine ⟨h.colours,?_⟩
  intro v
  cases v with
  | fixed c => exact h.owner (.fixed c)
  | input i => exact h.owner (.input i)
  | inner j z =>
    rw [extend]
    split_ifs
    · exact ha
    · exact hb
    · obtain ⟨d,r⟩ := hq
      exact ⟨d,fun x y e => congrArg paint (r x y e)⟩
    exact h.owner _

theorem stable {u : Node A} (h : used s u) :
    extend C (s.length - 1) a b q u = C u := by
  cases u with
  | fixed | input => rfl
  | inner t i =>
    change t < _ at h
    simp [extend,ne_of_lt h]

theorem paint_ne (t : Bool) : paint t ≠ 2 := by cases t <;> decide

theorem gate_edges {p : Signal A} {i : A} {x : Input A}
    (h : agrees x (fun v => C v x)) (e : C (wire s) x = paint (p x))
    (g : gate (p x) (x i) (q x) (a x) (b x)) :
    proper (triangle s i) (fun u => extend C (s.length-1) a b q u x) := by
  intro u v edge
  simp only
  have old := stable (C := C) (a := a) (b := b) (q := q) (wire_used s)
  have f : C (.fixed 2) x = 2 := h.1 _
  have l : C (.input i) x = paint (x i) := h.2 _
  obtain ⟨g1,g2,g3,g4,g5⟩ := g
  simp only [triangle] at edge
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    (try rw [old]) <;> simp [extend,e,g1,g2,g3,g4,g5,f,l,paint_ne]

end

end Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
