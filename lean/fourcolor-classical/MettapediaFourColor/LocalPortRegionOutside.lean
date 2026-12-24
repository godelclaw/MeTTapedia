import MettapediaFourColor.LocalPortRegionGroups

/-!
# An exterior too small to split

When every isolating boundary costs at least seven, a second nonempty
part of the exterior costs at least five more. The boundary of a
marked circuit is odd. Below thirteen every exterior observation
constant along exterior edges is therefore constant everywhere outside.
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

variable {P : V → Prop}

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem ConstantOutside.part (a : ConstantOutside K S P)
    (h : Isolated K F x y S) (b : P y) : Isolated K F y x (group S P) :=
  ⟨⟨h.outside,b⟩,fun e => e.1 h.inside,h.full,fun _ _ l e => a.closed h l e⟩

include g in
theorem uniform_outside (internal : CubicDualInternallySixConnected K) (t : Partner K F H x y)
    (h : Isolated K F x y S) (low : ∀ T, Isolated K F x y T → 7 ≤ width K T)
    (small : width K S < 13) (a : ConstantOutside K S P)
    (b : P y) (c : ¬ S i) : P i := by
  by_contra n
  have one := low _ (a.part h b).rev
  rw [width_compl] at one
  have l := low _ h
  have r := h.thin.count (T := side S) (fun _ _ v _ _ => mem_side.mpr v)
  have two := a.neg.five g internal h (i := i) ⟨c,n⟩ (by omega)
  have sum := a.sum
  obtain ⟨k,e⟩ := h.odd_width g t.symm
  omega

variable {b : V → V → Ink}

def Matches (K : SimpleGraph V) (b : V → V → Ink) (x y i : V) :=
  ∀ j, K.Adj i j → b i j = b x y

omit [DecidableEq V] in
include g in
theorem constant (r : Rho K R) (s : Sides K R (Cap.wall K F x) b) :
    ConstantOutside K ((K \ F).Reachable x) (Matches K b x y) := by
  intro i j c d e
  have eq : b i j = b j i := by rw [← ink_zero,s.edge e,Cap.wall_quiet c]
  constructor
  · intro l v a
    exact (Cap.turn g r s a e.symm (Cap.wall_quiet d)).trans (eq.symm.trans (l j e))
  intro l v a
  exact (Cap.turn g r s a e (Cap.wall_quiet c)).trans (eq.trans (l i e.symm))

def Chord (K F : SimpleGraph V) (x : V) :=
  ∃ i j, (K \ F).Reachable x i ∧ F.Adj i j ∧ (K \ F).Reachable x j

include g in
theorem uniform (internal : CubicDualInternallySixConnected K) (t : Partner K F H x y)
    (r : Rho K R) (s : Sides K R (Cap.wall K F x) b)
    (apart : ¬ (K \ F).Reachable x y) (low : ∀ T, Isolated K F x y T → 7 ≤ width K T)
    (small : width K ((K \ F).Reachable x) < 13) (no : ¬ Chord K F x) :
    Uniform K F x y b := by
  intro i j l e
  have base : Matches K b x y y := fun _ a => Cap.off_side g r t.first s t.edge apart (.refl _) a
  have m := uniform_outside g internal t (component t.symm apart) low small
    (constant g r s) base (show ¬ (K \ F).Reachable x j from fun u => no ⟨_,_,l,e,u⟩)
  have eq : b j i = b i j := by
    rw [← ink_zero,s.edge (t.first.sub e).symm,Cap.wall_quiet
      (show ¬ (K \ F).Reachable x j from fun u => no ⟨_,_,l,e,u⟩)]
  exact eq.symm.trans (m _ (t.first.sub e).symm)

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
