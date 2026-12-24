import MettapediaFourColor.LocalPortRegionExits

/-!
# Counting which circuits are encountered on the rim

Partition the first circuit through x according to the circuits of
the second complement. The two marked circuits are disjoint. The
remaining vertices belong to spare circuits. An inward chord used
by the second circuit at x forces a fourth vertex in the first part.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d w : V → V → Ink} {m : V} {R : V → V → V}

variable {u v : V}

def Patch (K F H : SimpleGraph V) (x u : V) :=
  side (fun i => (K \ F).Reachable x i ∧ (K \ H).Reachable u i)

def Rest (K F H : SimpleGraph V) (x y : V) :=
  side (fun i => (K \ F).Reachable x i ∧
    ¬ (K \ H).Reachable x i ∧ ¬ (K \ H).Reachable y i)

omit [DecidableEq V] [DecidableRel K.Adj] in
theorem split_count (n : ¬ (K \ H).Reachable x y) :
    (Patch K F H x x).card + (Patch K F H x y).card + (Rest K F H x y).card =
      (side ((K \ F).Reachable x)).card := by
  have a : Disjoint (Patch K F H x x) (Patch K F H x y) := by
    refine Finset.disjoint_left.mpr fun i l r => ?_
    exact n ((mem_side.mp l).2.trans (mem_side.mp r).2.symm)
  have b : Disjoint (Patch K F H x x ∪ Patch K F H x y) (Rest K F H x y) := by
    refine Finset.disjoint_left.mpr fun i l r => ?_
    rcases Finset.mem_union.mp l with h|h
    · exact (mem_side.mp r).2.1 (mem_side.mp h).2
    exact (mem_side.mp r).2.2 (mem_side.mp h).2
  rw [← Finset.card_union_of_disjoint a,← Finset.card_union_of_disjoint b]
  congr 1
  ext i
  simp only [Finset.mem_union,Patch,Rest,mem_side]
  tauto

omit [DecidableEq V] [DecidableRel K.Adj] in
theorem Out.source (a : Out K F H x u i j) : i ∈ Patch K F H x u :=
  mem_side.mpr ⟨a.1,a.2.2.2.1⟩

omit [DecidableEq V] [DecidableRel K.Adj] in
theorem two_sources (a : Out K F H x u i j) (b : Out K F H x u k l) (ne : i ≠ k) :
    2 ≤ (Patch K F H x u).card := by
  classical
  have h : ({i,k} : Finset V) ⊆ Patch K F H x u := by
    intro v e
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl
    · exact a.source
    exact b.source
  simpa [ne] using Finset.card_le_card h

omit [DecidableEq V] in
include g in
theorem far_source (five : Cap.Five K x y) (p : Partner K F H x y)
    (a : ¬ Belt.Success K F) : 2 ≤ (Patch K F H x y).card := by
  obtain ⟨i,u,v⟩ := five.touch g p a
  have n : ¬ (K \ H).Reachable y x := fun q => a ⟨_,_,_,p,.step p (.here q.symm)⟩
  obtain ⟨_,_,_,_,l,r,b,_⟩ := two_exits g p u (.refl _) v n
  exact two_sources l r b

omit [DecidableEq V] in
include g in
theorem four_near (p : Partner K F H x y)
    (z : Pierces K F H x y d i j) (h : (K \ F).Reachable x j) :
    4 ≤ (Patch K F H x x).card := by
  classical
  have f := z.2.1
  have e := z.2.2.2.2
  have xi : x ≠ i := by
    rintro rfl
    exact e.2 ((p.first.unique f p.mark.1).symm ▸ p.mark.2)
  have xj : x ≠ j := by
    rintro rfl
    exact e.2 ((p.first.unique f.symm p.mark.1).symm ▸ p.mark.2.symm)
  obtain ⟨u,v,b,c,l,r,q⟩ := arms g p.edge
  have rest : ∃ t, t ∈ Patch K F H x x ∧ t ≠ x ∧ t ≠ u ∧ t ≠ v := by
    by_cases w : K.Adj x i
    · have off : ¬ K.Adj x j := fun y => g.triangle w e.1 y.symm
      exact ⟨j,mem_side.mpr ⟨h,z.2.2.2.1.trans e.reachable⟩,xj.symm,
        fun a => off (a.symm ▸ b),fun a => off (a.symm ▸ c)⟩
    exact ⟨i,mem_side.mpr ⟨z.1,z.2.2.2.1⟩,xi.symm,
      fun a => w (a.symm ▸ b),fun a => w (a.symm ▸ c)⟩
  obtain ⟨t,mt,tx,tu,tv⟩ := rest
  have mem (a : V) (edge : K.Adj x a) (n : y ≠ a) : a ∈ Patch K F H x x :=
    mem_side.mpr ⟨(p.off_arm edge n.symm).reachable,(p.symm.off_arm edge n.symm).reachable⟩
  have mx : x ∈ Patch K F H x x := mem_side.mpr ⟨.refl _,.refl _⟩
  have sub : ({t,x,u,v} : Finset V) ⊆ Patch K F H x x := by
    intro z e
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl
    · exact mt
    · exact mx
    · exact mem _ b l
    exact mem _ c r
  simpa [tx,tu,tv,b.ne,c.ne,q] using Finset.card_le_card sub

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
