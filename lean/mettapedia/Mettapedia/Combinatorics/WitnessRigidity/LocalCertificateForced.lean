import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificatePair
import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateReplay

/-!
# A correct decision always determines two complete blocks
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Majority
open Blocks Cylinder
variable {J : Type*} [Fintype J]

theorem certificate_lower {x : Data J} {s : Finset (Index J)}
    (h : Ready (verdict ∘ Blocks.decode) x s) :
    2 * (Fintype.card J + 1) ≤ s.card := by
  rw [ready_iff,vote_ready] at h
  obtain ⟨i,hi,j,hj,hij,_⟩ := h
  have he : ({i,j} : Finset Axis) ⊆ complete s :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  change i ≠ j at hij
  have hc : 2 ≤ (complete s).card := by simpa [hij] using card_le_card he
  exact (Nat.mul_le_mul_right _ hc).trans (complete_le s)

theorem certificate_upper (x : Data J) :
    ∃ s : Finset (Index J), s.card = 2 * (Fintype.card J + 1) ∧
      Ready (verdict ∘ Blocks.decode) x s := by
  let v := Blocks.decode x
  have hw : verdict v (decide (wins true v)) := (verdict_iff ..).mpr (by simp)
  obtain ⟨i,j,h,hi,hj⟩ := (win_pair _ _).mp hw
  refine ⟨{i,j} ×ˢ univ,by simp [h],?_⟩
  rw [ready_iff,vote_ready]
  exact ⟨i,by simp [complete],j,by simp [complete],h,hi.trans hj.symm⟩

theorem forced {Q : Data J → Finset (Index J)} (ha : Replay (passes J) Q)
    (x : Data J) : 2 * (Fintype.card J + 1) ≤ (Q x).card := by
  apply certificate_lower (x := x)
  refine ⟨decide (passes J x),fun y he => (verdict_iff ..).mpr ?_⟩
  rw [decide_eq_true_eq]
  exact (ha x y he).2

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
