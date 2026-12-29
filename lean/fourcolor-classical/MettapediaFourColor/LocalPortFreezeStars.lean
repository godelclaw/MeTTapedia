import MettapediaFourColor.LocalPortFreezeSites

/-!
# No identification within a star
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

theorem cap_clean (s : Bool) :
    pole s ∉ c.star h (pole s) ∧ (c.star h (pole s)).Nodup := by
  refine ⟨by simp [star],List.Nodup.map ?_ (c.unique s)⟩
  intro i j e
  exact (ring.inj e).2.2

theorem centre_clean (s : Bool) (i : I) (m : i ∈ c.marked) :
    centre s i m ∉ c.star h (centre s i m) ∧ (c.star h (centre s i m)).Nodup := by
  cases s <;> simp [star,tip,top]

omit [Fintype I] in
theorem inner_clean (s : Bool) (v : I × Bool) :
    (c.inner h s v).Nodup ∧ ∀ j k, ring s j k ∉ c.inner h s v := by
  rcases v with ⟨i,_|_⟩
  · by_cases f : c.turn (!s) i ∈ c.marked <;> by_cases g : i ∈ c.marked <;>
      simp [inner,fromLeft,toRight,f,g,top,tip]
  · by_cases g : i ∈ c.marked <;> simp [inner,g,top]

theorem ring_clean (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    ring s j v ∉ c.star h (ring s j v) ∧ (c.star h (ring s j v)).Nodup := by
  have t := c.inner_clean (h := h) s v
  have p : v ≠ c.roll s v := (c.roll_moves s v).symm
  have q : v ≠ (c.roll s).symm v := (c.back_roll s v).symm
  have r : c.roll s v ≠ (c.roll s).symm v := (c.apart s v).symm
  have pole_out : pole s ∉ c.inner h s v := by
    rcases v with ⟨i,_|_⟩ <;> simp only [inner,fromLeft,toRight] <;>
      split_ifs <;> simp [tip,top]
  rw [star]
  unfold outward inward
  split_ifs <;> simp [p,q,r,t.1,t.2,pole_out,Fin.ext_iff] <;> omega

theorem tidy (u : V) : u ∉ c.star h u ∧ (c.star h u).Nodup := by
  cases u with
  | pole s => exact cap_clean s
  | ring s j v => exact ring_clean _ _ _
  | centre s i m => exact centre_clean _ _ _

abbrev Turn (u : V) := Corner (c.star h) u
abbrev Tri (u : V) := Trio (c.star h) u

theorem angles (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    Along (Turn (ring s j v)) (ring s j (c.roll s v)) (c.outward s j v)
      (ring s j ((c.roll s).symm v)) ∧
    Along (Turn (ring s j v)) (ring s j ((c.roll s).symm v)) (c.inward s j v)
      (ring s j (c.roll s v)) := by
  apply (along_split _ _ _ _ _ _).mp
  exact walk_star (ring_clean s j v).2 rfl

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
