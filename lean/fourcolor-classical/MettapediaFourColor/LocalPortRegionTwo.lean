import MettapediaFourColor.LocalPortRegionLong

/-!
# Two changes or four long marked circuits

The first mark is supplied on a facial pentagon. If needed, use its
partner as the new matching and choose the next mark afresh. A short
circuit at either end of either matching forces success. The result
retains a complete disjoint matching at the endpoint.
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

def Next (K F H : SimpleGraph V) := ∃ i j, Partner K F H i j

def Once (K F : SimpleGraph V) :=
  Ready K F ∨ ∃ H, Next K F H ∧ Ready K H

def Twice (K F : SimpleGraph V) :=
  Once K F ∨ ∃ H, Next K F H ∧ Once K H

include sphere g in
theorem once (a : Belt.Success K F) : Once K F := by
  obtain ⟨_,_,_,t,e⟩ := a
  cases e with
  | here path => exact .inl ((Five.ready_iff sphere g t).mpr path)
  | step q e =>
    cases e with
    | here path => exact .inr ⟨_,⟨_,_,q⟩,(Five.ready_iff sphere g q.symm).mpr path⟩

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Twice.actual (h : Twice K F) : ∃ N, Travel K F N ∧ Ready K N := by
  rcases h with (h|⟨_,⟨_,_,q⟩,h⟩)|⟨_,⟨_,_,q⟩,h|⟨_,⟨_,_,p⟩,h⟩⟩
  · exact ⟨_,.start,h⟩
  · exact ⟨_,.step .start q,h⟩
  · exact ⟨_,.step .start q,h⟩
  exact ⟨_,.step (.step .start q) p,h⟩

omit [DecidableEq V] in
include g in
theorem Twice.colour (h : Twice K F) : TaitColorable K := by
  obtain ⟨_,_,a,_,b,f⟩ := h.actual
  exact duet_finish g a b f

def Four (K F H : SimpleGraph V) [DecidableRel K.Adj] (i j : V) :=
  (Long K F i ∧ Long K F j) ∧ (Long K H i ∧ Long K H j)

include sphere g in
theorem two_or_long (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j) :
    Twice K F ∨ Four K F H i j := by
  by_cases a : Belt.Success K F
  · exact .inl (.inl (once sphere g a))
  by_cases b : Belt.Success K H
  · exact .inl (.inr ⟨_,⟨_,_,t⟩,once sphere g b⟩)
  exact .inr ⟨both sphere g internal large u t a b,both sphere g internal large u t.symm b a⟩

include sphere g in
theorem two_gain {z : V → F2} {U : Finset V} (state : Narrow K z U)
    (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j)
    (small : ¬ Four K F H i j) : ∃ v, Better K z v :=
  gain_of_tait g state (((two_or_long sphere g internal large u t).resolve_right small).colour g)

include sphere g in
theorem four_long {z : V → F2} {U : Finset V} (state : Residual K (around D) z U)
    (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j) : Four K F H i j := by
  have stop {M : SimpleGraph V} : ¬ Belt.Success K M := by
    rintro ⟨_,_,_,p,w⟩
    exact state.no_escape p w
  exact ⟨both sphere g internal large u t stop stop,
    both sphere g internal large u t.symm stop stop⟩

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
