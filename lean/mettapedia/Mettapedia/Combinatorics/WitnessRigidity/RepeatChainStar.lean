import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainSplit

/-!
# A single common source or a single common target
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

def star (s : List A) :=
  ∃ a : A, (∀ x y, gap s x y → x = a) ∨ (∀ x y, gap s x y → y = a)

def meeting (s : List A) :=
  ∃ a : A, ∀ x y, gap s x y → x = a ∨ y = a

variable {s : List A}

theorem one_end [Nonempty A] (h : ∀ x y u v, gap s x y → gap s u v → x = u ∨ y = v) :
    star s := by
  by_cases n : ∃ x y, gap s x y
  · obtain ⟨x,y,g⟩ := n
    by_cases q : ∀ u v, gap s u v → u = x
    · exact ⟨x,Or.inl q⟩
    push Not at q
    obtain ⟨u,v,f,ne⟩ := q
    have e := (h u v x y f g).resolve_left ne
    subst v
    refine ⟨y,Or.inr ?_⟩
    intro i j ij
    by_contra miss
    exact ne (((h i j u y ij f).resolve_right miss).symm.trans
      ((h i j x y ij g).resolve_right miss))
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨a,Or.inl fun x y g => (n ⟨x,y,g⟩).elim⟩

theorem common_end [Fintype A] (k : 4 ≤ Fintype.card A) (w : universal s) : star s := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hc := (criterion.mp (w (fun _ => true))).1
  apply one_end
  intro x y u v g f
  by_contra! h
  obtain ⟨o,wide',hx,hy,hu,hv⟩ := extend k (g.ne hc) (f.ne hc) h.1 h.2
  obtain ⟨b,t⟩ := (criterion.mp (w o)).2.2 wide'
  cases b
  · exact g.blocks (by simp [hx]) hy t
  · exact f.blocks (by simp [hu]) hv t

theorem star.meeting_point (h : star s) : meeting s := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun x y g => h.imp (fun p => p x y g) (fun p => p x y g)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
