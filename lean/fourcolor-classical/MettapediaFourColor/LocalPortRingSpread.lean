import MettapediaFourColor.LocalPortRingReturn

/-!
# A closed crossing system covers the sphere

Fill the closed stars of its high vertices. At a six the two
opposite hubs in the system account for all six neighbours.
At a five the two outside neighbours touch one of the sixes
beside it. There is no edge leaving the union of the stars.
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

namespace Circuit

def covered (G : SimpleGraph V) (H : V → Prop) (v : V) :=
  H v ∨ ∃ y, H y ∧ G.Adj y v

variable (f : Circuit G H) (geo : WheelGeometricDomain.Data R) (law : Budget.SingleSide G)

include f geo in
theorem six_cover (hy : H y) (yx : G.Adj y x) (six : G.degree x = 6) (xu : G.Adj x u) :
    covered G H u ∧ G.degree u ≠ 6 := by
  obtain ⟨cl,z,hz,a⟩ := f.send hy yx six
  have back := (f.send hz a.second.symm six).1
  let d : G.Dart := ⟨(x,y),yx.symm⟩
  let p := petal R d (n := 1)
  have size : G.degree d.fst = 1 + 5 := six
  have anchor : p 0 = y := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have opp : p 3 = z := a.opposite geo six
  have edge (i j : Index 1) : G.Adj (p i) (p j) ↔ j = i+1 ∨ i = j+1 :=
    petal_edge_iff R d geo.cyclic size geo.triangular geo.triangle_facial i j
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic size xu
  change covered G H (p i) ∧ G.degree (p i) ≠ 6
  have six_positions : ∀ i : Index 1, i = 0 ∨ i = 3 ∨
      (i = 0+1 ∨ 0 = i+1) ∨ (i = 3+1 ∨ 3 = i+1) := by decide +kernel
  rcases six_positions i with rfl|rfl|l|r
  · rw [anchor]
    exact ⟨.inl hy,by have := f.high hy; omega⟩
  · rw [opp]
    exact ⟨.inl hz,by have := f.high hz; omega⟩
  · have link : G.Adj y (p i) := anchor ▸ (edge 0 i).mpr l
    have low := (cl.sides _ (petal_adjacent R d i) link).1
    exact ⟨.inr ⟨y,hy,link⟩,fun h => (by decide : (5 : ℕ) ≠ 6) (low.symm.trans h)⟩
  have link : G.Adj z (p i) := opp ▸ (edge 3 i).mpr r
  have low := (back.sides _ (petal_adjacent R d i) link).1
  exact ⟨.inr ⟨z,hz,link⟩,fun h => (by decide : (5 : ℕ) ≠ 6) (low.symm.trans h)⟩

omit [Fintype V] in
include geo in
theorem via_rim [Finite V] (five : G.degree u = 5) (yu : G.Adj y u) (uv : G.Adj u v)
    (ne : v ≠ y) (off : ¬ G.Adj y v) :
    ∃ x, G.Adj y x ∧ G.Adj u x ∧ G.Adj x v := by
  let d : G.Dart := ⟨(u,y),yu.symm⟩
  let p := petal R d (n := 0)
  have size : G.degree d.fst = 0 + 5 := five
  have anchor : p 0 = y := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have edge (i j : Index 0) : G.Adj (p i) (p j) ↔ j = i+1 ∨ i = j+1 :=
    petal_edge_iff R d geo.cyclic size geo.triangular geo.triangle_facial i j
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic size uv
  change p i = v at hi
  have five_positions : ∀ i : Index 0, i = 0 ∨ (i = 0+1 ∨ 0 = i+1) ∨
      ∃ j, (j = 0+1 ∨ 0 = j+1) ∧ (i = j+1 ∨ j = i+1) := by decide +kernel
  rcases five_positions i with rfl|a|⟨j,b,c⟩
  · exact False.elim (ne (hi.symm.trans anchor))
  · exact False.elim (off (anchor ▸ hi ▸ (edge 0 i).mpr a))
  refine ⟨p j,?_,petal_adjacent R d j,?_⟩
  · rw [← anchor]
    exact (edge 0 j).mpr b
  rw [← hi]
  exact (edge j i).mpr c

include f geo law in
theorem closed (m : covered G H u) (e : G.Adj u v) : covered G H v := by
  rcases m with hu|⟨y,hy,a⟩
  · exact .inr ⟨u,hu,e⟩
  rcases f.rim law geo hy a with six|⟨five,_,side⟩
  · exact (f.six_cover geo hy a six e).1
  by_cases ne : v = y
  · exact .inl (ne.symm ▸ hy)
  by_cases adj : G.Adj y v
  · exact .inr ⟨y,hy,adj⟩
  obtain ⟨x,yx,ux,xv⟩ := via_rim geo five a e ne adj
  exact (f.six_cover geo hy yx (side x yx ux) xv).1

include f geo law in
theorem cover (con : G.Connected) (hy : H y) (v : V) : covered G H v := by
  have reach := con.preconnected y v
  rw [reachable_iff_reflTransGen] at reach
  induction reach with
  | refl => exact .inl hy
  | tail _ e ih => exact f.closed geo law ih e

end Circuit
end
end FourColor.Augment.Local.Port.Ring
