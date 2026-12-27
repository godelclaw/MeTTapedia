import Mettapedia.Combinatorics.WitnessRigidity.ClauseGraphModel

/-!
# A simultaneous colouring with a source clause for each edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
open Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {V X Y : Type*} {m n : ℕ}

noncomputable section

variable (H : Formula V m)

abbrev Tables := ∀ i, Table (H.alphabet i)

def localTables (o : V → Bool) (C : Tables H) :=
  ∀ i, witness (owners H o i) (H.word i) (C i)

def colour (C : Tables H) (z : Input V) : Vertex H → Colour
  | .inl a => a
  | .inr (.inl l) => paint (truth z l)
  | .inr (.inr ⟨i,t,r⟩) => C i (.inner t r) (values H z i)

variable {H} {C : Tables H} {o : V → Bool}

theorem tables (h : suited H o) : ∃ T, localTables H o T := by
  choose T g using fun i => realize (h i)
  exact ⟨T,g⟩

theorem embedded (h : localTables H o C) (z : Input V)
    (i : Fin m) (u : Node (H.alphabet i)) (e : used (H.word i) u) :
    colour H C z (embed H i u) = C i u (values H z i) := by
  have g := (h i).1.colours (values H z i)
  cases u with
  | fixed a => exact (g.1 a).symm
  | input j => exact (g.2 j).symm
  | inner t r =>
    change t < _ at e
    simp [embed,e,colour]

theorem internal (h : localTables H o C) (z : Input V)
    (i : Fin m) (p : positive (values H z i)) {u v} (e : closed (H.word i) u v) :
    colour H C z (embed H i u) ≠ colour H C z (embed H i v) := by
  rw [embedded h z i _ e.used_both.1,embedded h z i _ e.used_both.2]
  exact (h i).2 _ p u v e

theorem opposites (z : Input V) (v : V) :
    paint (truth z (v,false)) ≠ paint (truth z (v,true)) := by
  cases t : z v <;> simp [truth,t,paint]

theorem licensed (h : localTables H o C) (p : 0 < m) (Z : X → Y → Input V) :
    licences (localSource H Z) (Link H) (fun x y => colour H C (Z x y)) := by
  intro u v e
  let i : Fin m := ⟨0,p⟩
  cases e with
  | different n => exact ⟨i,fun _ _ _ => n⟩
  | boolean _ => exact ⟨i,fun _ _ _ => paint_ne _⟩
  | complement _ => exact ⟨i,fun x y _ => opposites (Z x y) _⟩
  | clause j g => exact ⟨j,fun x y f => internal h (Z x y) j f g⟩

theorem forward (h : suited H o) {z : Input V} (t : satisfies H z) :
    Colourable H := by
  obtain ⟨C,c⟩ := tables h
  refine ⟨colour H C z,?_⟩
  intro u v e
  cases e with
  | different n => exact n
  | boolean _ => exact paint_ne _
  | complement _ => exact opposites z _
  | clause j g => exact internal c z j (t j) g

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
