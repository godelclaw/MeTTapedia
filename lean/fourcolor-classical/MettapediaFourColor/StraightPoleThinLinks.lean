import MettapediaFourColor.StraightPoleFourSeparated
import MettapediaFourColor.StraightPoleSevenPrices
import MettapediaFourColor.StraightPoleLastFor

/-!
# Read cliques and triangles in the actual link
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Selection Fin.NatCast
variable {s : Finset W}

include geo in
theorem thin_links (s : Finset W) : ThinLinks G s := by
  intro v _ x mx y my z mz xy xz yz
  let d : G.Dart := ⟨(v,x),(Finset.mem_filter.mp mx).2⟩
  let n := G.degree v - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree v)).symm
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic num
    (show G.Adj d.fst x from (Finset.mem_filter.mp mx).2)
  rw [← hi] at xy xz
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num (Finset.mem_filter.mp my).2
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num (Finset.mem_filter.mp mz).2
  have edge := petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial
  rcases (edge _ _).mp xy with a|a <;> rcases (edge _ _).mp xz with b|b
  · exact yz.ne (congrArg (petal R d) (a.trans b.symm))
  · rcases (edge _ _).mp yz with t|t
    · exact not_three k (by rw [← b,← a,← t])
    exact xy.ne (congrArg (petal R d) (b.trans t.symm))
  · rcases (edge _ _).mp yz with t|t
    · exact xz.ne (congrArg (petal R d) (a.trans t.symm))
    exact not_three j (by rw [← a,← b,← t])
  exact yz.ne (congrArg (petal R d) (add_right_cancel (a.symm.trans b)))

include geo in
theorem read_linked (sub : s ⊆ LargeFaces G)
    (d : G.Dart) (num : G.degree d.fst = 2+5) (corner : Linked G s d.fst) :
    AdjacentTops (rowTier R d) := by
  obtain ⟨x,mx,y,my,xy⟩ := corner
  obtain ⟨sx,ax⟩ := Finset.mem_filter.mp mx
  obtain ⟨sy,ay⟩ := Finset.mem_filter.mp my
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num ax
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num ay
  have hi (k : Index 2) (m : petal R d k ∈ s) : rowTier R d (-k) = 7 := by
    rw [rowTier,places,neg_neg]
    exact (tier_of (geo.minimum_degree _)).2.2.mpr (Finset.mem_filter.mp (sub m)).2
  rcases (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial _ _).mp xy with q|q
  · exact ⟨-j,hi _ sy,by rw [show -j+1 = -i by rw [q]; abel]; exact hi _ sx⟩
  exact ⟨-i,hi _ sx,by rw [show -i+1 = -j by rw [q]; abel]; exact hi _ sy⟩

end
end FourColor.Augment.Local.Straight.Surround
