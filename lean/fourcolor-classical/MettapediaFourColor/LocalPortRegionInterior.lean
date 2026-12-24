import MettapediaFourColor.LocalPortRegionFollow

/-!
# Inside a return arc

If a spoke from the first circuit does not end on that circuit,
all sectors at its far end have the same value. This remains true
along any walk avoiding the first circuit. In particular a whole
component of the first matching's complement lies there.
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

def Interior (K F : SimpleGraph V) (x : V) (d : V → V → Ink) (c : Ink) (v : V) :=
  ¬ (K \ F).Reachable x v ∧ ∀ k, K.Adj v k → d v k = c

variable {c : Ink}

omit [DecidableEq V] in
include g in
theorem enter (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (e : K.Adj i j) (n : ¬ (K \ F).Reachable x j) :
    Interior K F x d (d i j) j := by
  refine ⟨n,fun _ a => (Cap.turn g r s a e.symm (Cap.wall_quiet n)).trans ?_⟩
  rw [← ink_zero,s.edge e.symm,Cap.wall_quiet n]

omit [DecidableEq V] in
include g in
theorem Interior.step (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (h : Interior K F x d c i) (e : K.Adj i j) (n : ¬ (K \ F).Reachable x j) :
    Interior K F x d c j := h.2 j e ▸ enter g r s e n

omit [DecidableEq V] in
include g in
theorem Interior.spare (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (h : Interior K F x d c i) (path : (K \ F).Reachable i j) :
    Interior K F x d c j := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact h
  | @tail u v _ e ih =>
    exact ih.step g r s e.1 (fun a => ih.1 (a.trans e.reachable.symm))

omit [DecidableEq V] in
include g in
theorem Interior.excludes (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (p : Partner K F H x y) (n : ¬ (K \ F).Reachable x y)
    (h : Interior K F x d c i) (away : c.2 ≠ (d x y).2) : ¬ (K \ F).Reachable y i := by
  intro path
  obtain ⟨j,e⟩ := p.first.hit i
  exact away (congrArg Prod.snd ((h.2 _ (p.first.sub e)).symm.trans
    (Cap.off_side g r p.first s p.edge n path (p.first.sub e))))

include g in
theorem Pierces.chord (internal : CubicDualInternallySixConnected K) (p : Partner K F H x y)
    (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (n : ¬ (K \ F).Reachable x y) (low : ∀ T, Isolated K F x y T → 7 ≤ width K T)
    (small : width K ((K \ F).Reachable x) < 13) (z : Pierces K F H x y d i j) :
    (K \ F).Reachable x j := by
  by_contra off
  have base : Matches K d x y y := fun _ a => Cap.off_side g r p.first s p.edge n (.refl _) a
  have a := uniform_outside g internal p (component p.symm n) low small (constant g r s) base off
  have e := z.2.2.2.2.1
  exact z.2.2.1 (congrArg Prod.snd (((enter g r s e off).2 _ e.symm).symm.trans (a _ e.symm)))

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
