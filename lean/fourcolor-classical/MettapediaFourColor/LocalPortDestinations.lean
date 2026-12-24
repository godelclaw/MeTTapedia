import MettapediaFourColor.LocalPortAcross
import MettapediaFourColor.LocalPortOpenings
import MettapediaFourColor.LocalPortTileOrient

/-!
# An independent set of high vertices visible through sixes

At a fixed hub use all routes through sixes flanked by unpaid
fives. Each such spoke gives one distinct destination. The
geometric statement takes the second-neighbour law as a premise.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open CurvatureSixStarSupply
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
namespace Budget
variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {x y z u v : V} {n : ℕ}

def destinations (G : SimpleGraph V) [G.LocallyFinite] (y : V) : Finset V :=
  Finset.univ.filter fun z => ∃ x, Clear G y x ∧ Across G y x z

theorem reach : z ∈ destinations G y ↔ ∃ x, Clear G y x ∧ Across G y x z := by
  simp only [destinations,Finset.mem_filter,Finset.mem_univ,true_and]

variable (geo : WheelGeometricDomain.Data R)
include geo in
theorem independent (y : V) :
    ∀ z ∈ destinations G y, ∀ v ∈ destinations G y, ¬G.Adj z v := by
  intro z hz v hv link
  obtain ⟨x,clear,a⟩ := reach.mp hz
  obtain ⟨u,_,b⟩ := reach.mp hv
  by_cases e : x = u
  · subst u
    exact link.ne (a.unique geo b clear.six)
  exact a.independent geo b e link

theorem away (hz : z ∈ destinations G y) :
    7 ≤ G.degree z ∧ z ≠ y ∧ ¬G.Adj y z ∧
    ∀ v, G.Adj y v → 7 ≤ G.degree v → ¬G.Adj v z := by
  obtain ⟨x,c,a⟩ := reach.mp hz
  refine ⟨a.high,a.different,a.far,?_⟩
  intro v e hi link
  have eq := a.sole _ e link
  have := c.six
  subst v
  omega

variable (d : G.Dart) (deg : G.degree d.fst = n + 5)
local notation "P" => petal R d (n := n)
local notation "p" => Tile.degrees (n := n) R d
local notation "w" => fun i : Index n => fee G d.fst (P i)
open Tile

include geo deg

theorem clear_iff (i : Index n) : Clear G d.fst (P i) ↔ gate p (w) i = 1 := by
  have r := Fan.read geo d deg
  have edge := petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial
  have ok (j : Index n) :
      unpaid p (w) j = 1 ↔ G.degree (P j) = 5 ∧ fee G d.fst (P j) = 0 := by
    simp [unpaid,degrees]
  have read : gate p (w) i = 1 ↔ G.degree (P i) = 6 ∧
      unpaid p (w) (i-1) = 1 ∧ unpaid p (w) (i+1) = 1 := by
    simp [gate,degrees]
  rw [read,ok,ok]
  constructor
  · intro a
    refine ⟨a.six,a.sides _ ?_ (r.spoke _),a.sides _ (r.next i) (r.spoke _)⟩
    simpa only [sub_add_cancel] using (r.next (i-1)).symm
  rintro ⟨h,l,t⟩
  refine ⟨r.spoke _,h,?_⟩
  intro v adj mem
  obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic deg mem
  subst v
  rcases (edge i j).mp adj with e|e
  · exact e.symm ▸ t
  exact (eq_sub_of_add_eq e.symm).symm ▸ l

theorem count_destinations (hi : 7 ≤ G.degree d.fst)
    (supply : ∀ x, Clear G d.fst x → ∃ z, G.Adj x z ∧ z ≠ d.fst ∧ 7 ≤ G.degree z) :
    (∑ i, gate p (w) i) = (destinations G d.fst).card := by
  let I := Finset.univ.filter fun i => gate p (w) i = 1
  have mem (i : Index n) : i ∈ I ↔ Clear G d.fst (P i) := by
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,clear_iff geo d deg]
  have size : (∑ i, gate p (w) i) = I.card := by
    unfold I
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold gate
    split <;> simp
  have via : ∀ i ∈ I, ∃ z, Across G d.fst (P i) z := by
    intro i h
    obtain ⟨z,e,ne,tall⟩ := supply _ ((mem i).mp h)
    exact ⟨z,cross_of_clear geo hi ((mem i).mp h) e ne tall⟩
  choose dest hd using via
  rw [size]
  refine Finset.card_bij dest ?_ ?_ ?_
  · intro i h
    exact reach.mpr ⟨_,(mem i).mp h,hd i h⟩
  · intro i h j k eq
    apply petal_injective R d geo.cyclic deg
    exact (hd j k).sole _ (hd i h).first (eq ▸ (hd i h).second)
  intro z hz
  obtain ⟨x,c,a⟩ := reach.mp hz
  obtain ⟨i,e⟩ := WheelNeighborhood.covers R d geo.cyclic deg c.edge
  subst x
  have h := (mem i).mpr c
  exact ⟨i,h,(hd i h).unique geo a c.six⟩

end Budget
end
end FourColor.Augment.Local.Port.Wheel
