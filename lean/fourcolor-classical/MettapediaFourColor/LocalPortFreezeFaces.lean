import MettapediaFourColor.LocalPortFreezeStars

/-!
# All triangles in the two caps, including the poles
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

theorem between (s : Bool) (j : Fin h) (v : I × Bool) :
    T (ring s j.castSucc v) (ring s j.castSucc (c.roll s v)) (ring s j.succ (c.roll s v)) ∧
    T (ring s j.castSucc v) (ring s j.succ (c.roll s v)) (ring s j.succ v) := by
  have a := (angles (c := c) s j.castSucc v).1
  have b := (angles (c := c) s j.castSucc (c.roll s v)).1
  have f := (angles (c := c) s j.succ v).2
  have g := (angles (c := c) s j.succ (c.roll s v)).2
  simp only [outward_up,inward_down,Along,Equiv.symm_apply_apply] at a b f g
  exact ⟨⟨a.1,b.2.2,g.2.1⟩,⟨a.2.1,g.1,f.2.2⟩⟩

theorem facing_in (s : Bool) (j : Fin h) (v : I × Bool) :
    Along (T (ring s j.succ v)) (ring s j.succ ((c.roll s).symm v))
      (c.inward s j.succ v) (ring s j.succ (c.roll s v)) := by
  have t := between (c := c) s j ((c.roll s).symm v)
  rw [Equiv.apply_symm_apply] at t
  rw [inward_down]
  exact ⟨t.2.cycle,t.1.cycle.cycle,(between s j v).2.cycle.cycle⟩

theorem circle_end (s : Bool) (v : I × Bool) :
    T (ring s (Fin.last h) v) (ring s (Fin.last h) (c.roll s v)) (pole s) := by
  have a := (angles (c := c) s (Fin.last h) v).1
  have b := (angles (c := c) s (Fin.last h) (c.roll s v)).1
  simp only [outward_end,Along,Equiv.symm_apply_apply] at a b
  refine ⟨a.1,b.2,by simp [star],?_⟩
  rw [star,cap,ListRotationTransport.next_map _ _ _ (c.unique s) v (c.mem_cycle s v),
    c.rotate]
  exact fun _ _ e => (ring.inj e).2.2

theorem facing_out (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    Along (T (ring s j v)) (ring s j (c.roll s v)) (c.outward s j v)
      (ring s j ((c.roll s).symm v)) := by
  cases j using Fin.lastCases with
  | last =>
    have t := circle_end (c := c) (h := h) s ((c.roll s).symm v)
    rw [Equiv.apply_symm_apply] at t
    rw [outward_end]
    exact ⟨circle_end s v,t.cycle⟩
  | cast j =>
    have t := between (c := c) s j ((c.roll s).symm v)
    rw [Equiv.apply_symm_apply] at t
    rw [outward_up]
    exact ⟨(between s j v).1,(between s j v).2,t.1.cycle⟩

theorem polar (s : Bool) (u v : V) (t : Turn (pole s) u v) : T (pole s) u v := by
  obtain ⟨w,rfl⟩ := (cap_mem s u).mp t.1
  have f := (circle_end (c := c) (h := h) s w).cycle.cycle
  exact (f.1.2.symm.trans t.2) ▸ f

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
