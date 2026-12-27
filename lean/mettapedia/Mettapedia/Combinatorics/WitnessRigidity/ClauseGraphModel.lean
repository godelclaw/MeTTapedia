import Mettapedia.Combinatorics.WitnessRigidity.ChainGraphCompare

/-!
# Combining clause chains with shared variables and a common palette
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
open Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {V X Y : Type*} {m n : ℕ}

noncomputable section

/-- Each clause has its own alphabet, literal map and fixed word.
The Boolean flag is true for a complemented occurrence. -/
structure Formula (V : Type*) (m : ℕ) where
  alphabet : Fin m → Type
  atom : ∀ i, alphabet i → V × Bool
  word : ∀ i, List (alphabet i)

variable (H : Formula V m)

def truth (z : Input V) (l : V × Bool) :=
  if l.2 then !(z l.1) else z l.1

def values (z : Input V) (i : Fin m) : Input (H.alphabet i) :=
  fun j => truth z (H.atom i j)

def satisfies (z : Input V) := ∀ i, positive (values H z i)

def prepared := ∀ i, universal (H.word i)

abbrev Aux := Σ i : Fin m, Fin ((H.word i).length - 1) × Fin 3

abbrev Vertex := Colour ⊕ (V × Bool) ⊕ Aux H

def palette (a : Colour) : Vertex H := .inl a
def literal (l : V × Bool) : Vertex H := .inr (.inl l)

def embed (i : Fin m) : Node (H.alphabet i) → Vertex H
  | .fixed a => palette H a
  | .input j => literal H (H.atom i j)
  | .inner t r => if h : t < (H.word i).length-1 then .inr (.inr ⟨i,⟨t,h⟩,r⟩)
                  else palette H 2

/-- Edges are oriented only to avoid duplicate tests. The relation
tested at both endpoints is colour inequality. -/
inductive Link : Vertex H → Vertex H → Prop
  | different {a b : Colour} (n : a ≠ b) : Link (palette H a) (palette H b)
  | boolean (l : V × Bool) : Link (literal H l) (palette H 2)
  | complement (v : V) : Link (literal H (v,false)) (literal H (v,true))
  | clause (i : Fin m) {u v} (e : closed (H.word i) u v) : Link (embed H i u) (embed H i v)

theorem vertex_count [Fintype V] :
    Fintype.card (Vertex H) =
      3 + (Fintype.card V * 2 + ∑ i, ((H.word i).length-1) * 3) := by
  simp [Vertex,Aux,Colour,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod]

def Colourable := ∃ c : Vertex H → Colour, proper (Link H) c

def localSource (Z : X → Y → Input V) : Source X Y m :=
  fun i x y => positive (values H (Z x y) i)

def owners (o : V → Bool) (i : Fin m) (j : H.alphabet i) :=
  o (H.atom i j).1

def suited (o : V → Bool) := ∀ i, works (owners H o i) (H.word i)

theorem ready (h : prepared H) (o : V → Bool) : suited H o :=
  fun i => h i _

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
