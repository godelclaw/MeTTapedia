import MettapediaFourColor.LocalPortRegionReturn

/-!
# An inward return at each end of each matching

There are two alternatives. Either the second circuit takes a chord
of the first, or it traverses a region containing a spare circuit.
The latter requires at least thirteen edges leaving the first circuit.
The same shared pair of matchings witnesses all four tests.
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

def Crossed (K F H : SimpleGraph V) [DecidableRel K.Adj] (R : V → V → V) (x y : V) :=
  Long K F x ∧ ∀ d, Sides K R (Cap.wall K F x) d →
    ∃ i j, Pierces K F H x y d i j ∧
      ((K \ F).Reachable x j ∨
       (13 ≤ width K ((K \ F).Reachable x) ∧ ReturnArc K F H x y d i j ∧
        ∀ v, (K \ F).Reachable j v →
          Interior K F x d (d i j) v ∧ ¬ (K \ F).Reachable y v))

include sphere g in
theorem crossed (internal : CubicDualInternallySixConnected K) (five : Cap.Five K x y)
    (p : Partner K F H x y) (low : ∀ T, Isolated K F x y T → 7 ≤ width K T)
    (a : ¬ Belt.Success K F) : Crossed K F H (around D) x y := by
  refine ⟨obstruction sphere g internal five p low a,fun d s => ?_⟩
  obtain ⟨i,j,z⟩ := pierce sphere g five p s a
  refine ⟨i,j,z,?_⟩
  by_cases onWall : (K \ F).Reachable x j
  · exact .inl onWall
  have n : ¬ (K \ F).Reachable x y := fun b => a ⟨_,_,_,p,.here b⟩
  have r := around_rho D sphere g
  refine .inr ⟨le_of_not_gt fun h => onWall (z.chord g internal p r s n low h),
    z.returns g r s p onWall,fun v path => ?_⟩
  have q := (enter g r s z.2.2.2.2.1 onWall).spare g r s path
  exact ⟨q,q.excludes g r s p n z.2.2.1⟩

def Ends (K F H : SimpleGraph V) [DecidableRel K.Adj] (R : V → V → V) (x y : V) :=
  Crossed K F H R x y ∧ Crossed K F H R y x

include sphere g in
theorem ends (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j)
    (a : ¬ Belt.Success K F) (b : ¬ Belt.Success K H) : Ends K F H (around D) i j := by
  have low (T : V → Prop) (h : Isolated K F i j T) : 7 ≤ width K T :=
    le_of_not_gt fun s => b (escape sphere g internal large u t.symm h s)
  have five : Cap.Five K i j := ⟨m,l,k,u.mi.symm,u.lm.symm,u.kl.symm,u.jk.symm⟩
  refine ⟨crossed sphere g internal five t low a,
    crossed sphere g internal five.rev t.rev (fun T h => ?_) a⟩
  exact (low _ h.rev).trans_eq (width_compl K T)

def Interlocked (K F H : SimpleGraph V) [DecidableRel K.Adj] (R : V → V → V) (x y : V) :=
  Ends K F H R x y ∧ Ends K H F R x y

include sphere g in
theorem two_or_interlocked (internal : CubicDualInternallySixConnected K)
    (large : 13 ≤ Fintype.card V) (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) :
    Twice K F ∨ Interlocked K F H (around D) i j := by
  by_cases a : Belt.Success K F
  · exact .inl (.inl (once sphere g a))
  by_cases b : Belt.Success K H
  · exact .inl (.inr ⟨_,⟨_,_,t⟩,once sphere g b⟩)
  exact .inr ⟨ends sphere g internal large u t a b,ends sphere g internal large u t.symm b a⟩

include sphere g in
theorem crossing_gain {z : V → F2} {U : Finset V} (state : Narrow K z U)
    (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j)
    (someFree : ¬ Interlocked K F H (around D) i j) : ∃ v, Better K z v :=
  gain_of_tait g state
    (((two_or_interlocked sphere g internal large u t).resolve_right someFree).colour g)

include sphere g in
theorem all_cross {z : V → F2} {U : Finset V} (state : Residual K (around D) z U)
    (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j) :
    Interlocked K F H (around D) i j := by
  have stop {M : SimpleGraph V} : ¬ Belt.Success K M := by
    rintro ⟨_,_,_,p,w⟩
    exact state.no_escape p w
  exact ⟨ends sphere g internal large u t stop stop,ends sphere g internal large u t.symm stop stop⟩

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
