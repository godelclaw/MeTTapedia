import MettapediaFourColor.LocalPortHeightSigns

/-!
# How disjoint routes force equally many pins on the two sides

A pin is an end of a same-sign edge. The difference in the two pin
counts is divisible by three. Hence if both counts are at least
their mean minus one, they must agree.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2} {a : F2}
  {i j : V} {S R : Finset V}

theorem pin_wall (G : SimpleGraph V) (p : V → F2) (a : F2) :
    Wall G p a (pins G p a) := by
  constructor
  · intro i n
    rw [pin_iff,and_iff_left n]
  exact fun _ _ _ u _ => (pin_iff.mp u).1

theorem pin_count (h : Good G p) (a : F2) :
    (pins G p a).card + (pins G p (a+1)).card = 2 * size (req G p) := by
  have b := Local.count h
  have k := Finset.card_filter_add_card_filter_not (s := Finset.univ) (Free (req G p))
  rw [Finset.card_univ] at k
  let L := Finset.univ.filter fun i => ¬Free (req G p) i
  have c := Finset.card_filter_add_card_filter_not (s := L) fun i => p i = a
  have z : L.filter (fun i => p i = a) = pins G p a := by
    ext; simp [L,pin_iff,avail,and_comm]
  have u : L.filter (fun i => ¬p i = a) = pins G p (a+1) := by
    ext; simp [L,pin_iff,avail,and_comm,show ∀ x y : F2, x ≠ y ↔ x = y + 1 by decide +kernel]
  rw [z,u] at c
  rw [c]
  unfold rank at b
  unfold L
  omega

variable [DecidableEq V] [DecidableRel G.Adj]

theorem pin_width (g : Geometry G) (h : Good G p) (a : F2) :
    cost G (pins G p a) = 2 * (pins G p a).card := by
  have b := (pin_wall G p a).width g h
  have u : plus p a (pins G p a) = pins G p a := by
    exact Finset.filter_true_of_mem fun i m => (pin_iff.mp m).1
  have v : minus p a (pins G p a) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i m
    obtain ⟨k,l⟩ := Finset.mem_filter.mp m
    exact l (pin_iff.mp k).1
  rw [u,v,Finset.card_empty] at b
  omega

theorem balanced (g : Geometry G) (h : Good G p)
    (low : ∀ a, size (req G p) ≤ (pins G p a).card + 1) (a : F2) :
    (pins G p a).card = size (req G p) := by
  have sum := pin_count h a
  have l := low a
  have u := low (a+1)
  have w : Wall G p a (pins G p (a+1))ᶜ := by
    constructor
    · intro i k
      rw [Finset.mem_compl,pin_iff,and_iff_left k]
      exact (show ∀ x y : F2, x ≠ y+1 ↔ x = y by decide +kernel) _ _
    intro i j e m n
    have jpin := pin_iff.mp ((Finset.notMem_compl.mp n))
    by_contra z
    have eq := (show ∀ x y : F2, x ≠ y → x = y+1 by decide +kernel) _ _ z
    exact Finset.mem_compl.mp m (pin_iff.mpr ⟨eq,fun f =>
      unequal f e (eq.trans jpin.1.symm)⟩)
  have t := w.width g h
  rw [Dual.Moment.Phase.Region.Splice.Barrier.flip,pin_width g h] at t
  omega

end Fence

end
end FourColor.Augment.Local.Port.Height
