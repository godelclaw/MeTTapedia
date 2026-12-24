import MettapediaFourColor.LocalPortRegionGrid

/-!
# Relaying the two odd regions through another old region

If two intersections survive, their new regions must coincide.
If four survive, the same joint pairing test as for two gaps
applies. They may connect in either order through an old region
which was even before the change.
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
variable {N : SimpleGraph V} {a b c d : Face D × Face D}

private theorem distribute (P : Prop) [Decidable P] (u v : Ink) :
    (if P then u+v else 0) = (if P then u else 0) + (if P then v else 0) := by
  split <;> simp

include sphere g in
theorem two (n : Local.Full K N) (cells : (grid D M N).val = ↑[a, b]) :
    Ready K N ↔ (seams D N).Reachable a.2 b.2 := by
  rw [← clean_iff sphere g n,← one_iff (show ((0,1) : Ink) ≠ 0 by decide +kernel)]
  unfold Clean Balanced
  apply forall_congr'
  intro u
  rw [tag_sum,columns M (tag_flat u)]
  simp only [ends,Pi.add_apply,distribute,Finset.sum_add_distrib,read_pin]
  change ((grid D M N).val.map (fun z => tag D N u z.2)).sum = 0 ↔ _
  rw [cells]
  simp [tag]

include sphere g in
theorem four (n : Local.Full K N) (cells : (grid D M N).val = ↑[a, b, c, d]) :
    Ready K N ↔ Pairing (seams D N) a.2 b.2 c.2 d.2 := by
  rw [← clean_iff sphere g n,← two_iff (show ((0,1) : Ink) ≠ 0 by decide +kernel)]
  unfold Clean Balanced
  apply forall_congr'
  intro u
  rw [tag_sum,columns M (tag_flat u)]
  simp only [ends,Pi.add_apply,distribute,Finset.sum_add_distrib,read_pin]
  change ((grid D M N).val.map (fun z => tag D N u z.2)).sum = 0 ↔ _
  rw [cells]
  simp [tag,add_assoc]

include sphere g in
theorem relay {B : Face D → F2} (m : Local.Full K M) (l : Legal D M B)
    (cells : (grid D M (exchange M (free D B))).val = ↑[a, b, c, d])
    (paths : Pairing (seams D (exchange M (free D B))) a.2 b.2 c.2 d.2)
    {z : V → F2} {U : Finset V} (state : Narrow K z U) :
    ∃ t, Better K z t := by
  have n := ((legal_iff sphere g m).mp l).full m
  exact l.gain sphere g m ((l.repair sphere g m).mpr ((four sphere g n cells).mpr paths)) state

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
