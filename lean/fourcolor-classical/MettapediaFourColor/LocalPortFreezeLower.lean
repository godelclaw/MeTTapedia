import MettapediaFourColor.LocalPortFreezeBarrier

/-!
# Lower bounds for any destination and any legal sequence
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

variable {p : Node c h → Ink}

theorem three (ok : Proper (c.mesh h) p) (s : Bool) (i : I) (m : i ∈ c.marked)
    (fixed : ∀ t v, c.initial.paint h (ring t 0 v) = p (ring t 0 v)) :
    p (centre s i m) = (1,1) := by
  have a : p (centre s i m) ≠ 0 := by
    have d := ok (meets s i m)
    unfold tip at d
    rw [← fixed] at d
    cases s <;> exact d
  have b := ok (show (c.mesh h).Adj (centre s i m) (top s i) by simp [adj,star])
  have d := ok (show (c.mesh h).Adj (centre s i m) (top (!s) i) by simp [adj,star])
  unfold top at b d
  rw [← fixed] at b d
  exact (show ∀ x : Ink, ∀ t, x ≠ 0 → x ≠ light t false → x ≠ light (!t) false →
    x = (1,1) by decide +kernel) _ s a b d

theorem must_touch (active : c.marked.Nonempty) (ok : Proper (c.mesh h) p) :
    ∃ s v, c.initial.paint h (ring s 0 v) ≠ p (ring s 0 v) := by
  by_contra n
  push Not at n
  obtain ⟨i,m⟩ := active
  exact ok (pair false i m) ((three ok false i m n).trans (three ok true i m n).symm)

/-- All sectors can be cut open at once. The result even allows
deleting all the centres and temporarily dropping all edges between
the two sleeves. -/
theorem impossible {H : SimpleGraph (Node c h)} (active : c.marked.Nonempty)
    (width : h < Fintype.card I * 2) (t : ∀ s, c.Retains h H s)
    (steps : ReflTransGen (Budget H h) (c.initial.paint h) p) : ¬ Proper (c.mesh h) p := by
  intro ok
  obtain ⟨s,v,n⟩ := must_touch active ok
  exact n (frozen (t s) width steps 0 v)

theorem no_short (active : c.marked.Nonempty) (width : h < Fintype.card I * 2)
    (steps : ReflTransGen (Budget (c.opened h) h) (c.initial.paint h) p) :
    ¬ Proper (c.mesh h) p :=
  impossible active width (keep c h) steps

theorem one_end (ok : Proper (c.mesh h) p) (i : ↥c.marked) :
    ∃ s, c.initial.paint h (centre s i.val i.property) ≠ p (centre s i.val i.property) := by
  by_contra n
  push Not at n
  apply ok (pair false i.val i.property)
  rw [← n,← n]
  rfl

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
