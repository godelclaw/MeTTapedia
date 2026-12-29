import MettapediaFourColor.LocalPortFreezeSeam

/-!
# Realizing the selected sectors in a single rotation
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

local notation "T" => Tri (c := c) (h := h)
local notation "R" => Turn (c := c) (h := h)

theorem facing_seam (s : Bool) (v : I × Bool) :
    Along (T (ring s 0 v)) (ring s 0 ((c.roll s).symm v))
      (c.inner h s v) (ring s 0 (c.roll s v)) := by
  rcases v with ⟨i,_|_⟩
  · have l := (seam (h := h) (c := c) s (c.turn (!s) i)).2.2
    rw [turn_back] at l
    exact (split_high _ _ _).mpr ⟨l,(seam s i).1⟩
  exact (seam s i).2.1

theorem facing (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    Along (T (ring s j v)) (ring s j ((c.roll s).symm v))
      (c.inward s j v) (ring s j (c.roll s v)) := by
  cases j using Fin.cases with
  | zero => rw [inward_origin]; exact facing_seam _ _
  | succ r => exact facing_in _ _ _

theorem complete {u a : V} {l : List V} (e : c.star h u = a :: l)
    (t : Along (T u) a l a) {v w : V} (p : R u v w) : T u v w := by
  obtain ⟨d,rfl⟩ := p
  have n := (tidy u).2
  rw [e] at n d ⊢
  exact (closing _ n).mp t v d

theorem atlas (c : Circle I) (h : ℕ) : Atlas (c.star h) where
  simple := fun _ => (tidy _).1
  separate := fun _ => (tidy _).2
  faces := by
    intro u v w p
    cases u with
    | pole s => exact polar s _ _ p
    | centre s i m => exact complete (star.eq_2 _ _ _ _ _) (marked_turns s i m).2 p
    | ring s j i =>
      refine complete (star.eq_3 _ _ _ _ _) ?_ p
      exact (along_split _ _ _ _ _ _).mpr ⟨facing_out s j i,facing s j i⟩

abbrev mesh (c : Circle I) (h : ℕ) := (c.atlas h).graph

instance (c : Circle I) (h : ℕ) : DecidableRel (c.mesh h).Adj :=
  fun i j => inferInstanceAs (Decidable (j ∈ c.star h i))

theorem adj {u v : V} : (c.mesh h).Adj u v ↔ v ∈ c.star h u := Iff.rfl

theorem degree (u : V) : (c.mesh h).degree u = (c.star h u).length :=
  by convert (c.atlas h).book.degree u using 2; rfl

theorem horizontal (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    (c.mesh h).Adj (ring s j v) (ring s j (c.roll s v)) := by simp [adj,star]

theorem diagonal (s : Bool) (j : Fin h) (v : I × Bool) :
    (c.mesh h).Adj (ring s j.castSucc v) (ring s j.succ (c.roll s v)) := by
  simp [adj,star,outward_up]

theorem vertical (s : Bool) (j : Fin h) (v : I × Bool) :
    (c.mesh h).Adj (ring s j.castSucc v) (ring s j.succ v) := by
  simp [adj,star,outward_up]

theorem outer_edge (s : Bool) (v : I × Bool) :
    (c.mesh h).Adj (pole s) (ring s (Fin.last h) v) := by simp [adj,star]

theorem tie (s : Bool) (i : I) :
    (c.mesh h).Adj (top s i) (top (!s) (c.turn (!s) i)) := by
  simp [adj,top,star,inward_origin,inner]

theorem meets (s : Bool) (i : I) (m : i ∈ c.marked) :
    (c.mesh h).Adj (centre s i m) (tip s i) := by simp [adj,star]

theorem pair (s : Bool) (i : I) (m : i ∈ c.marked) :
    (c.mesh h).Adj (centre s i m) (centre (!s) i m) := by simp [adj,star]

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
