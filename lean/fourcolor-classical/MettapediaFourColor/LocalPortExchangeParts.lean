import MettapediaFourColor.LocalPortExchangePool

/-!
# Computing all possible first components by merging their two ends
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Closure

variable {W : Type} {G : SimpleGraph W} {p q r t : W → Ink} {i j k v : W} {a : Ink}
  {F : SimpleGraph W} {s : List W} {b : List (List W)} {links : List (W × W)}

section
variable [DecidableEq W] {e : W × W}

def hit (e : W × W) (s : List W) := s.contains e.1 || s.contains e.2
def pile (e : W × W) (b : List (List W)) := (b.filter (hit e)).flatten
def merge (e : W × W) (b : List (List W)) := pile e b :: b.filter (!hit e ·)

theorem mem_pile : i ∈ pile e b ↔
    ∃ t ∈ b, (e.1 ∈ t ∨ e.2 ∈ t) ∧ i ∈ t := by
  simp [pile,hit,and_assoc]

theorem mem_merge : s ∈ merge e b ↔
    s = pile e b ∨ (s ∈ b ∧ e.1 ∉ s ∧ e.2 ∉ s) := by
  simp [merge,hit]

theorem cover {u : List W} (k : u ∈ b) (hi : i ∈ u) :
    ∃ t ∈ merge e b, i ∈ t := by
  by_cases z : e.1 ∈ u ∨ e.2 ∈ u
  · exact ⟨_,mem_merge.mpr (.inl rfl),mem_pile.mpr ⟨_,k,z,hi⟩⟩
  exact ⟨_,mem_merge.mpr (.inr ⟨k,not_or.mp z⟩),hi⟩

def Bound (i j : W) (b : List (List W)) := ∀ t ∈ b, i ∈ t ↔ j ∈ t

theorem Bound.later (h : Bound i j b) : Bound i j (merge e b) := by
  intro t m
  rcases mem_merge.mp m with rfl|u
  · simp only [mem_pile]
    exact ⟨fun ⟨t,l,x,h'⟩ => ⟨t,l,x,(h _ l).mp h'⟩,
      fun ⟨t,l,x,h'⟩ => ⟨t,l,x,(h _ l).mpr h'⟩⟩
  exact h _ u.1

theorem both (u : ∃ t ∈ b, e.1 ∈ t) (v : ∃ t ∈ b, e.2 ∈ t) :
    Bound e.1 e.2 (merge e b) := by
  intro t m
  rcases mem_merge.mp m with rfl|⟨_,u,v⟩
  · obtain ⟨s,a,x⟩ := u
    obtain ⟨t,d,y⟩ := v
    exact iff_of_true (mem_pile.mpr ⟨_,a,.inl x,x⟩) (mem_pile.mpr ⟨_,d,.inr y,y⟩)
  exact iff_of_false u v

def Together (F : SimpleGraph W) (b : List (List W)) :=
  ∀ t ∈ b, ∀ i ∈ t, ∀ j ∈ t, F.Reachable i j

theorem Together.merge_edge (h : Together F b) (link : F.Adj e.1 e.2) :
    Together F (merge e b) := by
  intro t m
  rcases mem_merge.mp m with rfl|u
  · have near : ∀ i ∈ pile e b, F.Reachable i e.1 := by
      intro i k
      obtain ⟨t,f,w,d⟩ := mem_pile.mp k
      rcases w with x|x
      · exact h t f i d _ x
      exact (h t f i d _ x).trans link.symm.reachable
    exact fun i x j y => (near i x).trans (near j y).symm
  exact h _ u.1

def parts (vs : List W) : List (W × W) → List (List W)
  | [] => vs.map fun i => [i]
  | e :: l => merge e (parts vs l)

variable {vs : List W}
theorem at_least (u : i ∈ vs) : ∃ t ∈ parts vs links, i ∈ t := by
  induction links with
  | nil => exact ⟨[i],List.mem_map.mpr ⟨_,u,rfl⟩,by simp⟩
  | cons _ _ ih =>
    obtain ⟨_,k,l⟩ := ih
    exact cover k l

theorem at_most (h : ∀ e ∈ links, F.Adj e.1 e.2) : Together F (parts vs links) := by
  induction links with
  | nil =>
    intro t k i x j y
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
    simp only [List.mem_singleton] at x y
    rw [x,y]
  | cons e l ih =>
    exact (ih (fun u m => h _ (List.mem_cons_of_mem _ m))).merge_edge (h _ (by simp))

theorem wire (u : i ∈ vs) (v : j ∈ vs) (a : (i, j) ∈ links) :
    Bound i j (parts vs links) := by
  induction links with
  | nil => simp at a
  | cons e l ih =>
    rcases List.mem_cons.mp a with rfl|h
    · exact both (at_least u) (at_least v)
    exact (ih h).later

theorem member (t : s ∈ parts vs links) (all : ∀ i, i ∈ vs)
    (edges : ∀ i j, F.Adj i j → (i, j) ∈ links ∨ (j, i) ∈ links)
    (sub : ∀ e ∈ links, F.Adj e.1 e.2) (root : i ∈ s) :
    j ∈ s ↔ F.Reachable i j := by
  refine ⟨at_most sub _ t _ root _,fun p => ?_⟩
  rw [reachable_iff_reflTransGen] at p
  clear sub
  induction p with
  | refl => exact root
  | tail _ adj ih =>
    rcases edges _ _ adj with f|f
    · exact (wire (all _) (all _) f _ t).mp ih
    exact (wire (all _) (all _) f _ t).mpr ih

end

end Closure

end
end FourColor.Augment.Local.Port.Vertex.Exchange
