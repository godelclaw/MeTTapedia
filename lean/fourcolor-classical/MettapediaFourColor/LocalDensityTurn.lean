import MettapediaFourColor.LocalMaximum

/-!
# Local exchanges for the four-fifths bound

Bondy and Locke proved the bound for all triangle-free subcubic
graphs. Here a charge argument for cubic graphs of girth at least
five will also locate the free sites on which the strict path starts.
An arm from a free vertex runs through two consecutive matched
vertices on cut edges. Turning the centre, two neighbours and one
more vertex along an arm preserves optimality.
-/
namespace FourColor.Augment.Local.Density
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {p q : V → F2} {x y z v w r s t : V}

def busy (G : SimpleGraph V) (p : V → F2) (x : V) := ∃ y, (req G p).Adj x y

theorem clear : Free (req G p) x ↔ ¬ busy G p x :=
  ⟨fun f ⟨_,a⟩ => f _ a,fun h y a => h ⟨y,a⟩⟩

structure Arm (G : SimpleGraph V) (p : V → F2) (y v : V) : Prop where
  edge : G.Adj y v
  apart : p y ≠ p v
  left : busy G p y
  right : busy G p v

theorem Arm.rev (e : Arm G p y v) : Arm G p v y :=
  ⟨e.edge.symm,e.apart.symm,e.right,e.left⟩

def twicePaid (G : SimpleGraph V) (p : V → F2) (y : V) := ∃ v, Arm G p y v

structure Fork (G : SimpleGraph V) (p : V → F2) (x y z v : V) : Prop where
  free : Free (req G p) x
  l : G.Adj x y
  r : G.Adj x z
  ne : y ≠ z
  arm : Arm G p y v
  right : busy G p z

def bad (G : SimpleGraph V) (p : V → F2) (x : V) :=
  ∃ y z v w, Fork G p x y z v ∧ Arm G p z w

theorem eq2 {a b c : F2} (h : a ≠ b) (k : b ≠ c) : a = c := by
  exact (show ∀ a b c : F2, a ≠ b → b ≠ c → a = c by decide) a b c h k

theorem off (e : G.Adj x y) (f : Free (req G p) x) : p x ≠ p y :=
  fun k => f _ ⟨e,k⟩

abbrev fan (p : V → F2) (x y z v : V) := turn (turn (turn (turn p x) y) z) v

variable [Fintype V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Fork.xv (h : Fork G p x y z v) : x ≠ v :=
  fun e => clear.mp h.free (e.symm ▸ h.arm.right)

theorem Fork.zv (g : Geometry G) (h : Fork G p x y z v) : z ≠ v :=
  fun e => g.triangle h.l h.arm.edge (e ▸ h.r.symm)

theorem Fork.avoid (g : Geometry G) (h : Fork G p x y z v) : ¬ G.Adj z v :=
  fun e => h.ne (g.square h.l h.arm.edge e.symm h.r.symm h.xv)

theorem Fork.peak (g : Geometry G) (u : Peak G p) (h : Fork G p x y z v) :
    Peak G (fan p x y z v) := by
  obtain ⟨_,hy⟩ := h.arm.left
  obtain ⟨_,hz⟩ := h.right
  obtain ⟨a,hv⟩ := h.arm.right
  have iy := enter_hot h.l (off h.l h.free) hy
  have iz := elsewhere (fun e => g.triangle h.l e h.r.symm) h.ne.symm
    (enter_hot h.r (off h.r h.free) hz)
  have va : a ≠ x := fun e => h.free _ (e ▸ hv.symm)
  have iv := elsewhere (h.avoid g) (h.zv g).symm
    (enter_hot h.arm.edge
      (show turn p x y ≠ turn p x v by
        rw [turn_off p h.l.ne.symm,turn_off p h.xv.symm]; exact h.arm.apart)
      ((remote h.xv.symm va).mpr hv))
  have a₀ := initial_cost g p x
  have a₁ := drop g iy
  have a₂ := drop g iz
  have a₃ := drop g iv
  intro t
  unfold fan
  exact (show (edges G (turn (turn (turn (turn p x) y) z) v)).card ≤
    (edges G p).card by omega).trans (u t)

theorem Fork.third (g : Geometry G) (u : Peak G p) (h : Fork G p x y z v)
    (a : G.Adj x r) (b : r ≠ y) (c : r ≠ z) : Free (req G p) r := by
  have rv : r ≠ v := fun e => g.triangle h.l h.arm.edge (e ▸ a.symm)
  have rv' : ¬G.Adj v r := fun e => b (g.square h.l h.arm.edge e a.symm h.xv).symm
  refine clear.mpr ?_
  rintro ⟨i,m⟩
  have i₀ := enter_hot a (off a h.free) m
  have i₁ := elsewhere (fun e => g.triangle h.l e a.symm) b i₀
  have i₂ := elsewhere (fun e => g.triangle h.r e a.symm) c i₁
  exact stable.mp ((h.peak g u).stable g) r (elsewhere rv' rv i₂)

end
end FourColor.Augment.Local.Density
