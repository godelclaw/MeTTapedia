import Mettapedia.Combinatorics.WitnessRigidity.ForestCutLeaf

/-!
# Two-element lists along an interval with prescribed boundary colours
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleLists
open Finset DynamicCover Profile MenuForce ForestCut
open scoped Classical

variable {V : Type*} {p q l t : List V} {u v w : V} {x y z : V → Colour}
variable {a b c d e : Colour}

def Arc (x y : V → Colour) (c : Colour) : List V → Colour → Prop
  | [],d => c ≠ d
  | v::l,d => y v ≠ x v ∧ c ≠ y v ∧ Arc x y (y v) l d

def Can (x : V → Colour) (c : Colour) : List V → Colour → Prop
  | [],d => c ≠ d
  | v::l,d => ∃ a, a ≠ x v ∧ c ≠ a ∧ Can x a l d

theorem Arc.can (h : Arc x y a l b) : Can x a l b := by
  induction l generalizing a with
  | nil => exact h
  | cons v l ih =>
    rw [Arc] at h
    exact ⟨_,h.1,h.2.1,ih h.2.2⟩

theorem Arc.change (h : Arc x y a l b) (eq : ∀ i ∈ l, z i = y i) :
    Arc x z a l b := by
  induction l generalizing a with
  | nil => exact h
  | cons v l ih =>
    rw [Arc,eq v (by simp)]
    rw [Arc] at h
    exact ⟨h.1,h.2.1,ih h.2.2 (fun i hi => eq i (by simp [hi]))⟩

theorem Can.realize (h : Can x a l b) (nd : l.Nodup) : ∃ y, Arc x y a l b := by
  induction l generalizing a with
  | nil => exact ⟨fun _ => 0,h⟩
  | cons v l ih =>
    obtain ⟨d,hd,ne,last⟩ := h
    obtain ⟨y,hy⟩ := ih last (List.nodup_cons.mp nd).2
    refine ⟨Function.update y v d,?_⟩
    rw [Arc,Function.update_self]
    refine ⟨hd,ne,hy.change ?_⟩
    exact fun i hi => Function.update_of_ne (by rintro rfl; exact (List.nodup_cons.mp nd).1 hi) _ _

theorem split (x y : V → Colour) (a b : Colour) (p : List V) (v : V) (q : List V) :
    Arc x y a (p++v::q) b ↔ Arc x y a p (y v) ∧ y v ≠ x v ∧ Arc x y (y v) q b := by
  induction p generalizing a with
  | nil => simp only [List.nil_append,Arc]; tauto
  | cons i p ih =>
    rw [List.cons_append,Arc,ih,Arc]
    tauto

theorem Can.join (hp : Can x a p d) (hv : d ≠ x v) (hq : Can x d q b) :
    Can x a (p++v::q) b := by
  induction p generalizing a with
  | nil => exact ⟨_,hv,hp,hq⟩
  | cons u p ih =>
    obtain ⟨c,hc,ne,rest⟩ := hp
    exact ⟨_,hc,ne,ih rest⟩

theorem Arc.swing (h : Arc x y a l b) (k : Arc z y a l b) (diff : c ≠ d) :
    Arc x y a l c ∨ Arc z y a l d := by
  induction l generalizing a with
  | nil =>
    rw [Arc,Arc]
    by_cases ne : a = c
    · exact Or.inr (ne.symm ▸ diff)
    exact Or.inl ne
  | cons v l ih =>
    rw [Arc] at h k
    rw [Arc,Arc]
    rcases ih h.2.2 k.2.2 with hx | hz
    · exact Or.inl ⟨h.1,h.2.1,hx⟩
    exact Or.inr ⟨k.1,k.2.1,hz⟩

end Mettapedia.Combinatorics.WitnessRigidity.CycleLists
