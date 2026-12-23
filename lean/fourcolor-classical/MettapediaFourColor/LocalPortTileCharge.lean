import MettapediaFourColor.LocalPortArcBound

/-!
# Charging two sides of the same five

Count the high neighbours of a five. When there are at least two,
each pays one. When there are at least three, a high neighbour with
a five on either flank pays a second unit. There can be at most one
such extra payment on a pentagon.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Budget
open CurvatureSixStarSupply
local instance (W : Type) : DecidableEq W := Classical.typeDecidableEq W

variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def flanked (y x : V) : Prop :=
  ∀ z, G.Adj x z → G.Adj y z → G.degree z = 5

def fee (y x : V) : ℕ :=
  if G.degree x = 5 then
    (if 2 ≤ contacts G x then 1 else 0) +
    (if 3 ≤ contacts G x ∧ flanked G y x then 1 else 0)
  else 0

def score (y : V) : ℕ :=
  2 * other G y + ∑ x ∈ G.neighborFinset y, fee G y x

theorem fee_one {x y z : V} (d : G.degree x = 5) (e : G.Adj x y) (hi : 7 ≤ G.degree y)
    (f : G.Adj x z) (hj : 7 ≤ G.degree z) (ne : y ≠ z) : 1 ≤ fee G y x := by
  have two : 2 ≤ contacts G x := (Finset.mem_filter.mp (twice d e hi f hj ne)).2
  simp only [fee,d,two,↓reduceIte]
  omega

theorem fee_two {x y z w : V} (d : G.degree x = 5) (e : G.Adj x y) (hi : 7 ≤ G.degree y)
    (f : G.Adj x z) (hj : 7 ≤ G.degree z) (g : G.Adj x w) (hk : 7 ≤ G.degree w)
    (ne : y ≠ z) (nf : y ≠ w) (ng : z ≠ w) (both : flanked G y x) : 2 ≤ fee G y x := by
  have sub : ({y,z,w} : Finset V) ⊆ (high G).filter (fun a => G.Adj a x) := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,e.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,f.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,g.symm⟩
  have three : 3 ≤ contacts G x := by
    have size : ({y,z,w} : Finset V).card = 3 := by simp [ne,nf,ng]
    exact size ▸ Finset.card_le_card sub
  simp [fee,d,show 2 ≤ contacts G x by omega,three,both]

variable {G} {R : Data G} (geo : WheelGeometricDomain.Data R)

include geo in
theorem only_extra (x : V) (five : G.degree x = 5) (three : 3 ≤ contacts G x) :
    (((high G).filter (fun y => G.Adj y x)).filter (fun y => flanked G y x)).card ≤ 1 := by
  let S := (high G).filter (fun y => G.Adj y x)
  apply Finset.card_le_one.mpr
  intro y hy z hz
  obtain ⟨ay,fy⟩ := Finset.mem_filter.mp hy
  obtain ⟨az,fz⟩ := Finset.mem_filter.mp hz
  by_contra ne
  have two : 2 ≤ (S.erase y).card := by
    rw [Finset.card_erase_of_mem ay]
    change 2 ≤ S.card - 1
    change 3 ≤ S.card at three
    omega
  obtain ⟨w,hw,wz⟩ := Finset.exists_mem_ne two z
  obtain ⟨wy,aw⟩ := Finset.mem_erase.mp hw
  have apart (u : V) (hu : flanked G u x) (v : V) (hv : v ∈ S) : ¬ G.Adj u v := by
    intro h
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hv
    have d : 7 ≤ G.degree v := (Finset.mem_filter.mp m).2
    have := hu v e.symm h
    omega
  let d : G.Dart := ⟨(x,y),(Finset.mem_filter.mp ay).2.symm⟩
  have deg : G.degree d.fst = 0 + 5 := five
  let P := fun i : Index 0 => petal R d i
  have edge (i j : Index 0) := (petal_edge_iff R d geo.cyclic deg
    geo.triangular geo.triangle_facial i j).mpr
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic deg (Finset.mem_filter.mp ay).2.symm
  obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic deg (Finset.mem_filter.mp az).2.symm
  obtain ⟨k,hk⟩ := WheelNeighborhood.covers R d geo.cyclic deg (Finset.mem_filter.mp aw).2.symm
  change P i = y at hi
  change P j = z at hj
  change P k = w at hk
  have cycle : ∀ a b c : Index 0, a ≠ b → c ≠ a → c ≠ b →
      (b = a+1 ∨ a = b+1) ∨ (c = a+1 ∨ a = c+1) ∨ (c = b+1 ∨ b = c+1) := by
    decide +kernel
  rcases cycle i j k (fun h => ne (hi.symm.trans ((congrArg P h).trans hj)))
    (fun h => wy (hk.symm.trans ((congrArg P h).trans hi)))
    (fun h => wz (hk.symm.trans ((congrArg P h).trans hj))) with e|e|e
  · exact apart y fy z az (hi ▸ hj ▸ show G.Adj (P i) (P j) from edge i j e)
  · exact apart y fy w aw (hi ▸ hk ▸ show G.Adj (P i) (P k) from edge i k e)
  exact apart z fz w aw (hj ▸ hk ▸ show G.Adj (P j) (P k) from edge j k e)

end Budget
end
end FourColor.Augment.Local.Port.Wheel
