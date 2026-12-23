import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentPartition
import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateBlocks

/-!
# Parity blocks with one candidate per block
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate.Blocks
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
def vote (z : Option I × Option J → Bool) (a : Option I) := decode z a = true

def reads (_z : Option I × Option J → Bool) (a : Option I) :=
  univ.image (fun j : Option J => (a,j))

omit [Fintype I] in
theorem vote_local : Local (reads (I := I) (J := J)) (unit vote) := by
  apply replay.mpr
  intro z y a ha he
  have hh : (fun j => z (a,j)) = (fun j => y (a,j)) := by
    funext j
    exact he _ (mem_image_of_mem (fun j : Option J => (a,j)) (mem_univ j))
  refine ⟨rfl,?_⟩
  simpa only [vote,decode,decide_eq_true_eq,hh] using ha

omit [Fintype I] in
theorem vote_cost (z : Option I × Option J → Bool) (a : Option I) :
    (reads z a).card = Fintype.card J + 1 := by
  rw [reads,card_image_of_injective _ (fun j k h => congrArg Prod.snd h)]
  simp

def anyVote (z : Option I → Bool) := ∃ i, z i = true

omit [Fintype I] in
theorem vote_difference (s : Finset I) :
    JointTest.bit anyVote (Parity.output false s) - JointTest.bit anyVote (Parity.output true s) =
      if s = ∅ then 1 else 0 := by
  by_cases hs : s = ∅
  · subst s
    have h : ¬anyVote (Parity.output true (∅ : Finset I)) := by
      rintro ⟨_|i,hi⟩ <;> simp [Parity.output] at hi
    have h' : anyVote (Parity.output false (∅ : Finset I)) := ⟨none,by simp [Parity.output]⟩
    simp [JointTest.bit,h,h']
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hs
  have h (b : Bool) : anyVote (Parity.output b s) := ⟨some a,by simp [Parity.output,ha]⟩
  simp [JointTest.bit,h,hs]

theorem vote_base : LocalCertificate.bias (Parity.uniform I) (Parity.uniform I)
    (Parity.output false) (Parity.output true) anyVote = 1 / (2 : ℝ)^Fintype.card I := by
  rw [LocalCertificate.bias,← mean_sub]
  simp [mean,vote_difference,Parity.uniform]

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
