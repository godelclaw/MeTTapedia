import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainLimits
import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackSource

/-!
# Open chains with a named palette, inputs and one triple per additional read
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {A X Y : Type*}

noncomputable section

inductive Node (A : Type*) where
  | fixed : Colour → Node A
  | input : A → Node A
  | inner : ℕ → Fin 3 → Node A

open Node

def used (s : List A) : Node A → Prop
  | .inner t _ => t < s.length - 1
  | _ => True

def wire (s : List A) : Node A :=
  match s with
  | [] => .fixed 1
  | [i] => .input i
  | _ :: _ :: _ => .inner (s.length - 2) 2

def triangle (s : List A) (i : A) (u v : Node A) : Prop :=
  let a := inner (s.length - 1) 0
  let b := inner (s.length - 1) 1
  let w := inner (s.length - 1) 2
  (u = a ∧ v = b) ∨ (u = a ∧ v = w) ∨ (u = b ∧ v = w) ∨
    (u = a ∧ v = wire s) ∨ (u = b ∧ v = input i) ∨ (u = w ∧ v = .fixed 2)

inductive Edge : List A → Node A → Node A → Prop
  | prev {s u v} (i : A) : Edge s u v → Edge (s ++ [i]) u v
  | here {s u v i} : s ≠ [] → triangle s i u v → Edge (s ++ [i]) u v

def closed (s : List A) (u v : Node A) :=
  Edge s u v ∨ (u = wire s ∧ v = .fixed 1)

variable {s : List A} {i : A} {u v : Node A}

theorem wire_used (s : List A) : used s (wire s) := by
  match s with
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: _ => simp [wire,used]

theorem wire_next (h : s ≠ []) (i : A) :
    wire (s ++ [i]) = inner (s.length - 1) 2 := by
  obtain ⟨j,t,rfl⟩ := List.exists_cons_of_ne_nil h
  cases t <;> simp [wire]

theorem used.later (h : used s u) (i : A) : used (s ++ [i]) u := by
  cases u <;> simp [used] at *
  omega

theorem Edge.used_both (h : Edge s u v) : used s u ∧ used s v := by
  induction h with
  | prev i _ ih => exact ⟨ih.1.later i,ih.2.later i⟩
  | @here s u v i n e =>
    have step (p : Fin 3) : used (s ++ [i]) (inner (s.length - 1) p) := by
      have := List.length_pos_iff.mpr n
      simp only [used,List.length_append,List.length_cons,List.length_nil]
      omega
    have old := (wire_used s).later i
    unfold triangle at e
    dsimp only at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨step _,by first | exact step _ | exact old | trivial⟩

theorem closed.used_both (h : closed s u v) : used s u ∧ used s v := by
  rcases h with e|⟨rfl,rfl⟩
  · exact e.used_both
  exact ⟨wire_used s,trivial⟩

theorem Edge.last (h : Edge (s ++ [i]) u v) :
    Edge s u v ∨ (s ≠ [] ∧ triangle s i u v) := by
  generalize eq : s ++ [i] = t at h
  cases h with
  | prev j e =>
    obtain rfl := List.append_inj_left' eq rfl
    exact Or.inl e
  | here n e =>
    have := List.append_inj_left' eq rfl
    have k := List.append_inj_right' eq rfl
    simp only [List.cons.injEq] at k
    obtain ⟨rfl,_⟩ := k
    subst_vars
    exact Or.inr ⟨n,e⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
