import MettapediaFourColor.TwoTipRepeatedExtraShores
import MettapediaFourColor.FourCycleNativeDisk

/-!
# Both repeated-extra shores are supplied actual smaller native disks

The same original spherical map supplies the two complementary face-side
cuts. Both retained disk maps, simple boundary faces and strict actual dart
inequalities are proved before any colouring is selected. Triangulating
the caps and establishing the restricted induction's resource bounds remain
separate from this geometric disk supply.
-/
namespace FourColor.TwoTipRepeatedExtraDisks

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TwoTipRepeatedExtraCut

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (shared : extra N = otherExtra N)
  (positive : 1 ≤ N.k) (proper : N.k ≤ 3)

theorem supplied :
    let C := TwoTipRepeatedExtraShores.cycle N shared positive proper
    ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
    ∃ cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FourCycleNativeDisk.cut C),
    ∃ reverse : NativeFaceSideRotation.Cut N.rotation.toRotationSystem (fun f => ¬ side f)
      (FourCycleNativeDisk.cut C),
      TriangularDiskDouble.DiskGeometry (FourCycleNativeDisk.raw N.rotation C side cut) ∧
      TriangularDiskDouble.DiskGeometry
        (FourCycleNativeDisk.raw N.rotation C (fun f => ¬ side f) reverse) ∧
      Nat.card (FourCycleNativeDisk.raw N.rotation C side cut).D + 10 ≤ Nat.card G.Dart ∧
      Nat.card (FourCycleNativeDisk.raw N.rotation C (fun f => ¬ side f) reverse).D + 10 ≤
        Nat.card G.Dart := by
  let C := TwoTipRepeatedExtraShores.cycle N shared positive proper
  have low : ∀ v, 5 ≤ G.degree v := by
    intro v
    by_cases atCore : v = N.d.fst
    · have arity : G.degree N.d.fst = 10 :=
        (G.degree_instance_independent N.d.fst _ _).trans N.arity
      rw [atCore,arity]
      decide
    · rcases N.profile v atCore with five | six
      · have exactDegree : G.degree v = 5 :=
          (G.degree_instance_independent v _ _).trans five
        omega
      · have exactDegree : G.degree v = 6 :=
          (G.degree_instance_independent v _ _).trans six
        omega
  obtain ⟨side,_width,separates,inside,outside⟩ := NativeSphericalCycleCut.exists_cut
    N.rotation N.sphere (fun v => (by
      convert (show 3 ≤ 5 by decide).trans (low v) using 1
      all_goals first | rfl | exact G.degree_instance_independent v _ _))
    (InducedFourCycleShores.walk C)
      (InducedFourCycleShores.walk_cycle C)
  have cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FourCycleNativeDisk.cut C) :=
    fun d => (FourCycleNativeDisk.cut_member N.rotation C d).trans (separates d)
  have reverse : NativeFaceSideRotation.Cut N.rotation.toRotationSystem (fun f => ¬ side f)
      (FourCycleNativeDisk.cut C) := by
    intro d
    rw [cut d]
    simp only [not_not,and_comm,or_comm]
  have twice : Nonempty {f // ¬¬ side f} := by simpa only [not_not] using inside
  exact ⟨side,cut,reverse,FourCycleNativeDisk.disk N.rotation N.sphere C side cut,
    FourCycleNativeDisk.disk N.rotation N.sphere C _ reverse,
    FourCycleNativeDisk.boundary_budget N.rotation N.sphere C side cut 5 low inside outside,
    FourCycleNativeDisk.boundary_budget N.rotation N.sphere C _ reverse 5 low outside twice⟩

end
end FourColor.TwoTipRepeatedExtraDisks
