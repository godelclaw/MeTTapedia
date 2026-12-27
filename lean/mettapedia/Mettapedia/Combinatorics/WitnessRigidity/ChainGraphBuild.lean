import Mettapedia.Combinatorics.WitnessRigidity.ChainGraphTable

/-!
# Local witness tables for all inputs of a clause
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {A X Y : Type*}

noncomputable section

variable {o : A → Bool} {s : List A} {p : Signal A}

theorem nonempty_word (h : Build o s p) : s ≠ [] := by
  cases h <;> simp

theorem build_table (h : Build o s p) :
    ∃ C : Table A, Local o C ∧ (∀ x, C (wire s) x = paint (p x)) ∧
      ∀ x, positive x → proper (Edge s) (fun u => C u x) := by
  induction h with
  | start i =>
    refine ⟨initTable,init_local o,fun _ => rfl,?_⟩
    intro x _ u v adj
    have e : Edge ([] ++ [i]) u v := adj
    rcases e.last with g|⟨n,_⟩
    · generalize z : ([] : List A) = w at g
      cases g <;> simp at z
    exact (n rfl).elim
  | @next s p q i h step ih =>
    obtain ⟨C,c,e,good⟩ := ih
    obtain ⟨hq,a,b,ha,hb,g⟩ := step
    refine ⟨extend C (s.length-1) a b q,c.extend_table _ ha hb hq,?_,?_⟩
    · rw [wire_next (nonempty_word h)]
      intro x
      simp [extend]
    intro x pos u v adj
    rcases adj.last with old|⟨_,tri⟩
    · simp only
      rw [stable old.used_both.1,stable old.used_both.2]
      exact good x pos u v old
    exact gate_edges (c.colours x) (e x) (g x pos) u v tri

def witness (o : A → Bool) (s : List A) (C : Table A) :=
  Local o C ∧ ∀ x, positive x → proper (closed s) (fun u => C u x)

theorem realize (h : works o s) : ∃ C, witness o s C := by
  obtain ⟨p,h,t⟩ := h
  obtain ⟨C,c,e,g⟩ := build_table h
  refine ⟨C,c,?_⟩
  intro x pos u v adj
  rcases adj with old|⟨rfl,rfl⟩
  · exact g x pos u v old
  have f : C (.fixed 1) x = 1 := (c.colours x).1 _
  simp [e,t x pos,f,paint]

end

end Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
