import MettapediaFourColor.LocalPortRegionOddCut

/-!
# Small cuts at a pentagon supply a real improvement

Only the two original matchings need to be given. In particular no
choice of a winning partner or a continuation is part of the input.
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
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem component (t : Partner K F H i j) (apart : ¬ (K \ H).Reachable i j) :
    Isolated K H i j ((K \ H).Reachable i) :=
  ⟨.refl _,apart,t.second,fun _ _ path e => path.trans e.reachable⟩

include sphere g in
theorem escape (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j)
    (h : Isolated K H i j S) (small : width K S < 7) : Belt.Success K F := by
  by_cases a : (K \ F).Reachable i j
  · exact ⟨_,_,_,t,.here a⟩
  obtain ⟨N,p|p,b⟩ := turn sphere g internal large u t a h (h.alternative g t internal small)
  · exact ⟨_,_,_,p,.step p (.here ((Five.ready_iff sphere g p.symm).mp b))⟩
  exact ⟨_,_,_,p,.step p (.here ((Five.ready_iff sphere g p.symm).mp b))⟩

include sphere g in
theorem gain {z : V → F2} {U : Finset V} (state : Narrow K z U)
    (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j)
    (h : Isolated K H i j S) (small : width K S < 7) : ∃ v, Better K z v :=
  gain_of_tait g state ((escape sphere g internal large u t h small).colour g)

include sphere g in
theorem residual {z : V → F2} {U : Finset V} (state : Residual K (around D) z U)
    (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j)
    (h : Isolated K H i j S) : 7 ≤ width K S := by
  by_contra! a
  obtain ⟨_,_,_,p,b⟩ := escape sphere g internal large u t h a
  exact state.no_escape p b

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
