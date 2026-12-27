import MettapediaFourColor.LocalPortHeightDistance
import MettapediaFourColor.LocalPortBarrierWidth

/-!
# The shape of a failed completion

Paint vertices in two signs. Same-sign edges have to be in the first
matching. A failed completion produces a shore containing all the
pinned vertices of one sign and none of the other sign, with every
crossing oriented out of that same sign.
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

def pins (G : SimpleGraph V) (p : V → F2) (a : F2) : Finset V :=
  Finset.univ.filter fun i => p i = a ∧ i ∉ loose G p

def plus (p : V → F2) (a : F2) (R : Finset V) := R.filter fun i => p i = a
def minus (p : V → F2) (a : F2) (R : Finset V) := R.filter fun i => p i ≠ a

structure Wall (G : SimpleGraph V) (p : V → F2) (a : F2) (R : Finset V) : Prop where
  fixed : ∀ i, i ∉ loose G p → (i ∈ R ↔ p i = a)
  out : ∀ i j, G.Adj i j → i ∈ R → j ∉ R → p i = a

theorem unequal (f : i ∈ loose G p) (e : G.Adj i j) : p i ≠ p j :=
  fun h => avail.mp f j ⟨e,h⟩

theorem Wall.free (t : Wall G p a R) : minus p a R ⊆ loose G p := by
  intro i h
  obtain ⟨r,n⟩ := Finset.mem_filter.mp h
  exact Classical.byContradiction fun z => n ((t.fixed i z).mp r)

theorem Wall.target (t : Wall G p a R) (h : i ∈ minus p a R) (e : G.Adj i j) :
    j ∈ plus p a R := by
  obtain ⟨r,n⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Classical.byContradiction fun z => n (t.out i j e r z),
    (show ∀ x y z : F2, x ≠ z → x ≠ y → y = z by decide +kernel)
      _ _ _ n (unequal (t.free h) e)⟩

theorem Wall.pinned (t : Wall G p a R) :
    pins G p a = (plus p a R).filter fun i => i ∉ loose G p := by
  ext i
  simp only [pins,plus,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨u,n⟩ => ⟨⟨(t.fixed i n).mpr u,u⟩,n⟩,fun ⟨⟨_,u⟩,n⟩ => ⟨u,n⟩⟩

theorem Wall.available (t : Wall G p a R) :
    (neighbours G p (minus p a R)).card + (pins G p a).card ≤ (plus p a R).card := by
  have sub : neighbours G p (minus p a R) ⊆ (plus p a R).filter (· ∈ loose G p) := by
    intro j h
    obtain ⟨f,i,m,e⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨t.target m e,f⟩
  rw [t.pinned]
  exact (Nat.add_le_add_right (Finset.card_le_card sub) _).trans_eq
    (Finset.card_filter_add_card_filter_not _)

theorem fails (h : Good G p) (bad : ¬ Budget G p 0) :
    ∃ a : F2, ∃ S ⊆ loose G p, (∀ i ∈ S, p i ≠ a) ∧ (neighbours G p S).card < S.card := by
  by_contra! no
  apply bad
  refine ⟨h,?_⟩
  intro S sub
  let T := neighbours G p S
  have cover (a) : (minus p a S).card ≤ (plus p a T).card := by
    refine le_trans (no a (minus p a S) ((Finset.filter_subset _ _).trans sub)
      fun i hi => (Finset.mem_filter.mp hi).2) (Finset.card_le_card ?_)
    intro j b
    obtain ⟨f,i,m,e⟩ := Finset.mem_filter.mp b
    obtain ⟨k,n⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨f,i,k,e⟩,
      (show ∀ x y z : F2, x ≠ z → x ≠ y → y = z by decide +kernel)
        _ _ _ n (unequal (sub k) e)⟩
  have b := cover 0
  have l := cover 1
  have e : minus p 1 S = plus p 0 S := by
    ext i
    simp [plus,minus,show ∀ x : F2, x ≠ 1 ↔ x = 0 by decide +kernel]
  have z : plus p 1 T = minus p 0 T := by
    ext i
    simp [plus,minus,show ∀ x : F2, x ≠ 0 ↔ x = 1 by decide +kernel]
  rw [e,z] at l
  have u : (plus p 0 S).card + (minus p 0 S).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have v : (plus p 0 T).card + (minus p 0 T).card = T.card :=
    Finset.card_filter_add_card_filter_not _
  change S.card ≤ T.card + 0
  omega

end Fence

end
end FourColor.Augment.Local.Port.Height
