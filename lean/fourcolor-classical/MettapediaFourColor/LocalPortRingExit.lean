import MettapediaFourColor.LocalPortRingRoute

/-!
# The boundary of a system of crossings

An exit is witnessed by an actual triangle at the last hub.
Beside the six is a vertex of degree at least six or a five
touching a second high hub. No statement about colourability
at that boundary follows just from reaching it.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {H : V → Prop} {x y z u v : V}

def Boundary (G : SimpleGraph V) [G.LocallyFinite] (z : V) :=
  ∃ x u, G.Adj z x ∧ G.degree x = 6 ∧ G.Adj x u ∧ G.Adj z u ∧
    (6 ≤ G.degree u ∨ (G.degree u = 5 ∧ ∃ w, G.Adj u w ∧ w ≠ z ∧ 7 ≤ G.degree w))

def Fork (G : SimpleGraph V) [G.LocallyFinite] (z : V) :=
  ∃ u v, G.Adj z u ∧ G.Adj z v ∧ u ≠ v ∧ ¬G.Adj u v ∧
    7 ≤ G.degree u ∧ 7 ≤ G.degree v

theorem Exit.boundary (f : Exit G z) (low : ∀ v, 5 ≤ G.degree v) : Boundary G z := by
  obtain ⟨x,e,six,stuck⟩ := f
  by_contra no
  apply stuck
  refine ⟨e,six,?_⟩
  intro u xu zu
  have none := fun h => no ⟨x,u,e,six,xu,zu,h⟩
  have five : G.degree u = 5 := by
    have := low u
    have l := mt Or.inl none
    omega
  have lone : ¬2 ≤ Budget.contacts G u := by
    intro two
    obtain ⟨a,ma,b,mb,diff⟩ := Finset.one_lt_card.mp two
    obtain ⟨ha,au⟩ := Finset.mem_filter.mp ma
    obtain ⟨hb,bu⟩ := Finset.mem_filter.mp mb
    apply none
    refine .inr ⟨five,?_⟩
    by_cases ne : a = z
    · exact ⟨b,bu.symm,ne ▸ diff.symm,(Finset.mem_filter.mp hb).2⟩
    exact ⟨a,au.symm,ne,(Finset.mem_filter.mp ha).2⟩
  have one : ¬3 ≤ Budget.contacts G u := by omega
  exact ⟨five,by simp [Budget.fee,five,lone,one]⟩

theorem boundary_step (hi : 7 ≤ G.degree z) (f : Boundary G z) : Exit G z := by
  obtain ⟨x,u,e,six,xu,zu,kind⟩ := f
  refine ⟨x,e,six,fun c => ?_⟩
  obtain ⟨five,free⟩ := c.sides u xu zu
  rcases kind with high|⟨_,w,uw,ne,hw⟩
  · omega
  have := Budget.fee_one G five zu.symm hi uw hw ne.symm
  omega

end
end FourColor.Augment.Local.Port.Ring
