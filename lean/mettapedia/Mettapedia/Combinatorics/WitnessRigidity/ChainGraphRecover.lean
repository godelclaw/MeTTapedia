import Mettapedia.Combinatorics.WitnessRigidity.ChainGraphRead

/-!
# The edge formulation and the step formulation agree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {A X Y : Type*}

noncomputable section

variable {C : Table A} {o : A → Bool} {s : List A}

def signal (C : Table A) (s : List A) : Signal A :=
  fun x => decode (C (wire s) x)

theorem Local.recover (h : Local o C) (n : s ≠ [])
    (good : ∀ x, positive x → proper (Edge s) (fun u => C u x)) :
    Build o s (signal C s) ∧ ∀ x, positive x → C (wire s) x = paint (signal C s x) := by
  induction s using List.reverseRecOn with
  | nil => exact (n rfl).elim
  | append_singleton s i ih =>
    by_cases empty : s = []
    · subst s
      have e : signal C [i] = lit i := by
        funext x
        have f : C (.input i) x = paint (x i) := (h.colours x).2 i
        simp [signal,wire,f,from_bool,lit]
      simp only [List.nil_append,e]
      exact ⟨.start _,fun x _ => (h.colours x).2 _⟩
    obtain ⟨b,t⟩ := ih empty (fun x p => prior (good x p))
    have step (x) (p : positive x) :=
      inspect empty (good x p) (h.colours x) (t x p)
    refine ⟨b.next ?_,fun x p => (step x p).1⟩
    refine ⟨?_,_,_,h.owner (.inner (s.length-1) 0),h.owner (.inner (s.length-1) 1),
      fun x p => (step x p).2⟩
    obtain ⟨d,r⟩ := h.owner (wire (s ++ [i]))
    exact ⟨d,fun x y e => congrArg decode (r x y e)⟩

theorem witness.works [Nonempty A] (h : witness o s C) : works o s := by
  have n : s ≠ [] := by
    obtain ⟨i⟩ := ‹Nonempty A›
    rintro rfl
    exact h.2 (pulse i) (pulses i) _ _ (Or.inr ⟨rfl,rfl⟩) rfl
  obtain ⟨b,t⟩ := h.1.recover n (fun x p u v e => h.2 x p u v (Or.inl e))
  refine ⟨_,b,fun x p => ?_⟩
  have ne : C (wire s) x ≠ C (.fixed 1) x := h.2 x p _ _ (Or.inr ⟨rfl,rfl⟩)
  have f : C (.fixed 1) x = 1 := (h.1.colours x).1 _
  rw [t x p,f] at ne
  cases e : signal C s x
  · rw [e] at ne
    exact (ne rfl).elim
  rfl

theorem table_iff [Nonempty A] : works o s ↔ ∃ C, witness o s C :=
  ⟨realize,fun ⟨_,h⟩ => h.works⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
