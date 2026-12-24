import MettapediaFourColor.LocalPortRingNames
import MettapediaFourColor.LocalPortRegionFamily

/-!
# Simultaneous contraction of the anchor spokes

A hub keeps all incident vertices of the list problem in its
region. Every region lies in one closed star. They can share
arbitrarily many inter-region edges, all tested by the same
smaller-map colouring.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {L : V → Finset Ink} {x y : V}
open SimpleGraphDartRotation

structure Spokes (G : SimpleGraph V) (S : Finset V) (H : V → Prop) : Prop extends Frame G S H where
  unique : ∀ ⦃v x y⦄, v ∈ S → H x → H y → G.Adj x v → G.Adj y v → x = y
  distinct : ∀ ⦃v w x⦄, v ∈ S → w ∈ S → H x → G.Adj x v → G.Adj x w → ¬G.Adj v w

def star (G : SimpleGraph V) (S : Finset V) (H : V → Prop) (h : Subtype H) : Set V :=
  {v | v = h.val ∨ v ∈ S ∧ G.Adj h.val v}

variable {H : V → Prop}

theorem patch (h : Subtype H) : Region.Patch G h.val (star G S H h) := by
  have inside (v) (m : v ∈ star G S H h) : v ∈ Wheel.core G h.val :=
    m.imp_right And.right
  exact ⟨.inl rfl,fun _ m no => False.elim (no (inside _ m)),
    fun _ m no => False.elim (no (inside _ m))⟩

theorem on_edge (f : Frame G S H) (h : Subtype H) (mv : x ∈ S)
    (m : x ∈ star G S H h) : G.Adj h.val x :=
  (m.resolve_left (fun eq => f.separate h.property (eq ▸ mv))).2

theorem cancel (f : Spokes G S H) {i j : Subtype H}
    (a : x ∈ star G S H i) (b : x ∈ star G S H j) : i = j := by
  apply Subtype.ext
  by_cases m : x ∈ S
  · exact f.unique m i.property j.property (on_edge f.toFrame i m a) (on_edge f.toFrame j m b)
  exact (a.resolve_right (fun k => m k.1)).symm.trans (b.resolve_right (fun k => m k.1))

theorem lift (f : Spokes G S H) {p : V → Ink}
    (q : Region.Paints G (star G S H) p) : ∃ r, Vertex.Proper G r ∧
      (∀ v, H v → r v = hub (p v)) ∧ ∀ v, v ∉ S → ¬H v → r v = 0 := by
  apply restore f.toFrame
  · intro v w mv high e
    exact q.same ⟨w,high⟩ v (.inr ⟨mv,e.symm⟩) w (.inl rfl)
  intro v w mv mw e
  apply q.diff e
  intro i a b
  exact f.distinct mv mw i.property (on_edge f.toFrame i mv a) (on_edge f.toFrame i mw b) e

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem regions (f : Spokes G S H) : Region.Regions G (star G S H) where
  unique := fun _ _ _ a b => cancel f a b
  inside i := (patch i).connected
  outside i := (patch i).complement geo con

include geo con in
theorem contract (f : Spokes G S H) (high : H x) (m : y ∈ S)
    (e : G.Adj x y) (small : Region.Supply G) :
    ∃ r, Vertex.Proper G r ∧ ∀ v, v ∉ S → ¬H v → r v = 0 := by
  obtain ⟨_,q⟩ := Region.family (regions geo con f) geo con ⟨(x,y),e⟩
    (i := ⟨x,high⟩) (.inl rfl) (.inr ⟨m,e⟩) small
  obtain ⟨r,ok,_,zero⟩ := lift f q
  exact ⟨r,ok,zero⟩

end
end FourColor.Augment.Local.Port.Ring
