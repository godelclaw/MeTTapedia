import Mettapedia.GraphTheory.FourColor.StoppedRowC32RingOccurrence
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationBridgeFace

/-!
# Geometry of the actual six-port stopping source

Face labels are verified against the literal facial permutation and its
cycles. They classify all quotient faces, so the Euler identity is derived
from the actual embedding. Parent edges supply connectedness. Distinct
facial sides exclude bridges by the existing combinatorial bridge theorem.
These are geometric checks of one base, independent of its colourings.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowC32Geometry

open CubicRotationByteCertificate StoppedRowCommandConsumers.ChordedC32
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceOrbitPartitionBridge GoertzelV24OrbitFaceTwoSided
open GoertzelV24TwoEdgeCutMinimality GoertzelV24RotationEdgeBridge
open GoertzelV24RotationBridgeFace GoertzelV24OrbitFaceCurvatureBulk

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def faceWord : ByteArray := ByteArray.mk #[
  0, 1, 2, 1, 0, 3, 2, 1, 4, 0, 2, 5, 3, 0, 6, 1,
  3, 7, 4, 1, 8, 2, 4, 9, 5, 2, 10, 0, 5, 6, 3, 6,
  11, 7, 3, 11, 1, 7, 8, 4, 8, 12, 9, 4, 12, 2, 9, 10,
  5, 10, 13, 6, 5, 13, 11, 6, 14, 7, 11, 15, 8, 7, 15, 12,
  8, 15, 9, 12, 16, 10, 9, 16, 13, 10, 16, 6, 13, 14, 11, 14,
  17, 15, 11, 17, 12, 15, 17, 16, 12, 17, 13, 16, 14, 17, 14, 16
]

def representativeWord : ByteArray := ByteArray.mk #[
  0, 1, 2, 5, 8, 11, 14, 17, 20, 23, 26, 32, 41, 50, 56, 59, 68, 80
]

def faceLabel (d : RS.D) : Fin 18 :=
  Fin.ofNat 18 ((faceWord.get! (index d)).toNat)

def faceRepresentative (f : Fin 18) : RS.D :=
  position 32 ((representativeWord.get! f.val).toNat)

theorem faces_checked :
    (∀ d, faceLabel (RS.phi d) = faceLabel d) ∧
      (∀ f, faceLabel (faceRepresentative f) = f) ∧
      (∀ d, ∃ n : Fin 6, (RS.phi ^ n.val) d = faceRepresentative (faceLabel d)) ∧
      (∀ d, faceLabel d ≠ faceLabel (RS.alpha d)) := by
  decide +kernel

theorem label_pow (n : Nat) (d : RS.D) : faceLabel ((RS.phi ^ n) d) = faceLabel d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, faces_checked.1]
    exact ih

theorem label_sameCycle {d e : RS.D} (h : RS.phi.SameCycle d e) :
    faceLabel d = faceLabel e := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hp := label_pow n d
  rw [hn] at hp
  exact hp.symm

theorem representative_sameCycle (d : RS.D) :
    RS.phi.SameCycle d (faceRepresentative (faceLabel d)) := by
  obtain ⟨n, hn⟩ := faces_checked.2.2.1 d
  refine ⟨(n.val : Int), ?_⟩
  simpa only [zpow_natCast] using hn

def quotientLabel : OrbitFace RS → Fin 18 :=
  Quotient.lift faceLabel (fun _ _ h => label_sameCycle h)

noncomputable def faces : OrbitFace RS ≃ Fin 18 :=
  Equiv.ofBijective quotientLabel ⟨by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro d e h
    change faceLabel d = faceLabel e at h
    apply Quotient.sound
    exact (representative_sameCycle d).trans
      (by rw [h]; exact (representative_sameCycle e).symm), by
    intro f
    exact ⟨dartOrbitFace RS (faceRepresentative f), faces_checked.2.1 f⟩⟩

theorem face_count : Fintype.card (OrbitFace RS) = 18 := by
  simpa using Fintype.card_congr faces

theorem source_euler :
    (Fintype.card (Fin 32) : Int) - Fintype.card (Fin 48) +
      Fintype.card (OrbitFace RS) = 2 := by
  rw [face_count]
  norm_num

def parent (v : Fin 32) : Fin 32 := RS.vertOf (RS.alpha (v, 0))

theorem parent_checked : ∀ v : Fin 32, v ≠ 0 → (parent v).val < v.val := by
  decide +kernel

theorem parent_adj (v : Fin 32) : (rotationPrimalGraph RS).Adj v (parent v) :=
  ⟨(v, 0), rfl, rfl⟩

theorem root_reachable (v : Fin 32) : (rotationPrimalGraph RS).Reachable 0 v := by
  have go : ∀ n : Nat, ∀ w : Fin 32, w.val = n →
      (rotationPrimalGraph RS).Reachable 0 w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw
      by_cases hz : w = 0
      · subst w
        exact .rfl
      · have hp := ih (parent w).val (hw ▸ parent_checked w hz) (parent w) rfl
        exact hp.trans (parent_adj w).reachable.symm
  exact go v.val v rfl

theorem source_connected : (rotationPrimalGraph RS).Connected :=
  ⟨fun v w => (root_reachable v).symm.trans (root_reachable w)⟩

theorem rotation_checked : ∀ d e : RS.D, RS.vertOf d = RS.vertOf e →
    ∃ n : Fin 3, (RS.rho ^ n.val) d = e := by
  decide +kernel

theorem source_rotationCyclic : VertexRotationCyclic RS := by
  intro d e h
  obtain ⟨n, hn⟩ := rotation_checked d e h
  refine ⟨(n.val : Int), ?_⟩
  simpa only [zpow_natCast] using hn

theorem source_twoSided : OrbitFacesTwoSided RS := by
  intro d h
  exact faces_checked.2.2.2 d (label_sameCycle (Quotient.exact h))

theorem source_bridgeFree : EdgeBridgeFree RS := by
  intro d
  by_contra h
  exact faces_checked.2.2.2 d
    (label_sameCycle (phi_sameCycle_alpha_of_not_edgeDeleted_reachable RS d h))

/-- Every geometric field is proved on the actual literal source. -/
theorem source_class : BridgelessSphericalCubicMapData RS := {
  spherical := { cubic := source.cubic source_valid, euler := source_euler }
  primalConnected := source_connected
  vertexRotationCyclic := source_rotationCyclic
  edgeBridgeFree := source_bridgeFree }

theorem face_size_checked : ∀ f : Fin 18,
    (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 5 ∨
      (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 6 := by
  decide +kernel

theorem source_face_sizes (f : OrbitFace RS) :
    (orbitFaceDarts RS f).card = 5 ∨ (orbitFaceDarts RS f).card = 6 := by
  have hf : orbitFaceDarts RS f = Finset.univ.filter (fun d : RS.D => faceLabel d = faces f) := by
    ext d
    simp only [GoertzelV24FaceOrbitIncidence.orbitFaceDarts,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact faces.injective.eq_iff.symm
  rw [hf]
  exact face_size_checked (faces f)

theorem source_fullerene : OrbitFaceFullerene RS := by
  intro f
  rw [orbitFaceBoundarySimple_of_twoSided RS source_twoSided f]
  exact source_face_sizes f

theorem assembled_class : BridgelessSphericalCubicMapData
    StoppedRowC32RingOccurrence.assembled :=
  StoppedRowC32RingOccurrence.assembly_class source_class

end Mettapedia.GraphTheory.FourColor.StoppedRowC32Geometry
