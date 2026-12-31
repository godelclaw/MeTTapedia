import MettapediaFourColor.LocalPortPrismDrain
import MettapediaFourColor.LocalPortAxesDisk

/-!
# Consecutive windows on the facial dual

The marked-edge argument uses the actual punctured sphere. The
centre may have arbitrarily large degree. The region theorem uses
the additional local degree and internal neighbour bounds.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

open Fin.NatCast
variable {h : Face D} {n : ℕ} [NeZero n] {p : Face D → Ink}

include g

theorem prism_disk (long : 3 ≤ n) : Prism.LocalCuts H R h n := by
  intro z row
  have two (i : Fin n) : i + 1 + 1 ≠ i := by
    intro e
    have same : (1:Fin n) + 1 = 0 := by
      rw [add_assoc] at e
      exact add_eq_left.mp e
    have bad : ((2 : ℕ) : Fin n) = 0 := by
      simpa only [Nat.cast_ofNat,one_add_one_eq_two] using same
    have q := Fin.natCast_eq_zero.mp bad
    have := Nat.le_of_dvd (by decide : 0 < 2) q
    omega
  refine planar_disk D sph uniq g (I := (· = h)) rfl (row.spoke 0)
    (fun _ a => .inl a) row.dist two (fun i => (row.spoke i).symm.ne)
    (fun i => ⟨h,rfl,row.order i⟩) ?_
  rintro _ _ _ rfl _ _ c
  exact row.account c

theorem prism_window {z : Fin n → Face D} (row : RimAt R h z) (long : 3 ≤ n)
    (ok : Prism.At H h p) (d : Fin n) {k : ℕ} (pos : 0 < k) (kn : k ≤ n) :
    ∃ q, Prism.Rounds (erase H (· = h)) 2 p q ∧ Prism.At H h q ∧
      (Prism.portion (fun i => q (z (i+d))) k).sum ≠ 0 :=
  Prism.window (prism_disk D sph uniq g long _ (row.add d)) ok pos kn

theorem prism_send {z : Fin n → Face D} (row : RimAt R h z)
    (ok : Prism.At H h p) (lo : 5 ≤ n) (hi : n ≤ 8) :
    Prism.Moves H h z p (Prism.goal n) :=
  Prism.dispatch row (prism_disk D sph uniq g (by omega)) ok lo hi

include geo in
theorem prism_exit {s : Finset (Face D)} (loose : Prism.Loose H s)
    (ok : Prism.At H h p) : Prism.Exit H s h p :=
  Prism.drain geo (fun _ lo _ => prism_disk D sph uniq g (by omega)) loose ok

end
end Sphere
end FourColor.Augment.Local.Straight
