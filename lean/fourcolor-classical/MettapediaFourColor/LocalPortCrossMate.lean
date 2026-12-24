import MettapediaFourColor.LocalPortIncoming

/-!
# Where two incoming requests cannot meet

Around a six the order is y,u,v,z,v',u'. Thus each side at the
source corresponds to one side at the target. If two adjacent
sixes bring requests to z, the other common neighbour of the two
sixes is an unpaid five at both sources. Those sources coincide,
contradicting uniqueness of the intermediate six.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open CurvatureSixStarSupply EvenWheelBoundaryReading
set_option synthInstance.maxSize 4096
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
    {x y z u v : V}


def Arrival (G : SimpleGraph V) [G.LocallyFinite] (z x : V) :=
  ∃ y, 7 ≤ G.degree y ∧ Clear G y x ∧ Across G y x z

variable (geo : WheelGeometricDomain.Data R)
include geo

omit [Fintype V] in
theorem other_side [Finite V] {b c a : V} (e : G.Adj x v)
    (xb : G.Adj x b) (vb : G.Adj v b) (xc : G.Adj x c) (vc : G.Adj v c)
    (xa : G.Adj x a) (va : G.Adj v a) (bc : b ≠ c) (ba : b ≠ a) : c = a := by
  classical
  by_contra ca
  have sub : ({b,c,a} : Finset V) ⊆ G.neighborFinset x ∩ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    simp only [Finset.mem_inter,mem_neighborFinset]
    rcases hw with rfl|rfl|rfl
    · exact ⟨xb,vb⟩
    · exact ⟨xc,vc⟩
    exact ⟨xa,va⟩
  have h := (Finset.card_le_card sub).trans (sides geo e)
  simp [bc,ba,ca] at h

omit [Fintype V] in
theorem Across.mate [Finite V] (a : Across G y x z) (six : G.degree x = 6)
    (xu : G.Adj x u) (yu : G.Adj y u) :
    ∃ v, G.Adj x v ∧ G.Adj z v ∧ G.Adj u v := by
  let d : G.Dart := ⟨(x,y),a.first.symm⟩
  have deg : G.degree d.fst = 1+5 := six
  let p := petal R d (n := 1)
  have anchor : p 0 = y := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have far : p 3 = z := a.opposite geo six
  have edge (i j : Index 1) := petal_edge_iff R d geo.cyclic deg
    geo.triangular geo.triangle_facial i j
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic deg xu
  change p i = u at hi
  rw [← anchor,← hi] at yu
  have local_step : ∀ i : Index 1, (i = 0+1 ∨ 0 = i+1) →
      ∃ j, (j = 3+1 ∨ 3 = j+1) ∧ (j = i+1 ∨ i = j+1) := by decide +kernel
  obtain ⟨j,l,r⟩ := local_step i ((edge 0 i).mp yu)
  refine ⟨p j,petal_adjacent R d j,?_,?_⟩
  · rw [← far]
    exact (edge 3 j).mpr l
  rw [← hi]
  exact (edge i j).mpr r

theorem Arrival.low (h : Arrival G z x) (xv : G.Adj x v) (zv : G.Adj z v) :
    G.degree v = 5 ∨ G.degree v = 6 := by
  obtain ⟨y,hi,c,a⟩ := h
  obtain ⟨u,xu,yu,vu⟩ := (a.reverse hi).mate geo c.six xv zv
  obtain ⟨five,free⟩ := c.sides u xu yu
  have ne : y ≠ v := fun eq => a.far (eq ▸ zv.symm)
  have low : ¬7 ≤ G.degree v := fun hv =>
    Nat.not_lt_of_ge free.le (fee_one G five yu.symm hi vu.symm hv ne)
  have := geo.minimum_degree v
  omega

theorem Arrival.separate (a : Arrival G z x) (b : Arrival G z v) : ¬G.Adj x v := by
  intro e
  obtain ⟨y,hy,c,f⟩ := a
  obtain ⟨w,hw,g,h⟩ := b
  obtain ⟨u,xu,yu,vu⟩ := (f.reverse hy).mate geo c.six e h.second.symm
  obtain ⟨t,vt,wt,xt⟩ := (h.reverse hw).mate geo g.six e.symm f.second.symm
  obtain ⟨five,free⟩ := c.sides u xu yu
  have ft := (g.sides t vt wt).1
  have hz := f.high
  have ut := other_side geo e f.second h.second xu vu xt vt
    (by rintro rfl; omega) (by rintro rfl; omega)
  subst t
  have ne : y ≠ w := fun eq => e.ne (f.sole _ (eq ▸ h.first) h.second).symm
  exact Nat.not_lt_of_ge free.le (fee_one G five yu.symm hy wt.symm hw ne)

end
end FourColor.Augment.Local.Port.Wheel.Budget
