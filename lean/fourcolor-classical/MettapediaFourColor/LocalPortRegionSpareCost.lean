import MettapediaFourColor.LocalPortRegionPassage

/-!
# Moving the mark onto the other circuit

A pivot is a genuine change of partner at a different mark on the
first circuit. If no pivot works, the two edges leaving each of the
marked parts must have their other ends in spare circuits. Matching
uniqueness makes these four spare ends distinct.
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

def Pivot (K F H : SimpleGraph V) (x y i j : V) :=
  Out K F H x x i j ∧ (K \ H).Reachable y j ∧ ∃ M, Partner K H M i j ∧ M ≠ F

omit [DecidableEq V] in
include g in
theorem Out.pivot (p : Partner K F H x y) (n : ¬ (K \ H).Reachable x y)
    (a : Out K F H x x i j) (b : (K \ H).Reachable y j) : Pivot K F H x y i j := by
  obtain ⟨M,q⟩ := p.symm.move g n a.2.2.1 a.2.2.2.1 b
  exact ⟨a,b,M,q,by rintro rfl; exact a.2.1.2 q.mark.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Out.separate (p : Partner K F H x y) (n : ¬ (K \ H).Reachable x y)
    (a : Out K F H x x i j) (b : Out K F H x y k l) : j ≠ l := by
  rintro rfl
  have eq := p.second.unique a.2.2.1.symm b.2.2.1.symm
  exact n (a.2.2.2.1.trans (eq.symm ▸ b.2.2.2.1.symm))

omit [DecidableEq V] in
include g in
theorem Out.near_rest (p : Partner K F H x y) (n : ¬ (K \ H).Reachable x y)
    (no : ¬ ∃ i j, Pivot K F H x y i j) (a : Out K F H x x i j) :
    j ∈ Rest K F H x y :=
  mem_side.mpr ⟨a.1.trans a.2.1.reachable,a.2.2.2.2,fun b => no ⟨_,_,a.pivot g p n b⟩⟩

omit [DecidableEq V] in
include g in
theorem Out.far_rest (p : Partner K F H x y) (n : ¬ (K \ H).Reachable x y)
    (no : ¬ ∃ i j, Pivot K F H x y i j) (a : Out K F H x y i j) :
    j ∈ Rest K F H x y := by
  have z := a.1.trans a.2.1.reachable
  refine mem_side.mpr ⟨z,fun b => no ⟨j,i,?_⟩,a.2.2.2.2⟩
  have q := out_of_edge z a.2.1.symm b (fun e => n (e.trans a.2.2.2.1.symm))
  exact q.pivot g p n a.2.2.2.1

omit [DecidableEq V] in
include g in
theorem spare_cost (five : Cap.Five K x y) (p : Partner K F H x y)
    (a : ¬ Belt.Success K F) (no : ¬ ∃ i j, Pivot K F H x y i j) :
    4 ≤ (Rest K F H x y).card := by
  classical
  obtain ⟨i,u,v⟩ := five.touch g p a
  have n : ¬ (K \ H).Reachable x y := fun q => a ⟨_,_,_,p,.step p (.here q)⟩
  obtain ⟨_,b,_,c,l,r,_,bc⟩ := two_exits g p (.refl _) u (.refl x)
    (fun z => n (z.trans v.symm))
  obtain ⟨_,d,_,e,m,t,_,de⟩ := two_exits g p u (.refl _) v (fun z => n z.symm)
  have sub : ({b,c,d,e} : Finset V) ⊆ Rest K F H x y := by
    intro w h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact l.near_rest g p n no
    · exact r.near_rest g p n no
    · exact m.far_rest g p n no
    exact t.far_rest g p n no
  simpa [bc,de,l.separate p n m,l.separate p n t,r.separate p n m,r.separate p n t]
    using Finset.card_le_card sub

omit [DecidableEq V] in
include g in
theorem pivot_of_few_spares (five : Cap.Five K x y) (p : Partner K F H x y)
    (a : ¬ Belt.Success K F) (few : (Rest K F H x y).card < 4) :
    ∃ i j, Pivot K F H x y i j :=
  Classical.byContradiction fun no => (not_le.mpr few) (spare_cost g five p a no)

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
