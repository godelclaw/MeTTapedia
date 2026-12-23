import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentVotes

/-!
# Sharpness at every pair of positive widths and spectrum sizes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate.Blocks
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
open LocalCertificate

def source (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] :=
  tensor (Parity.uniform I) (tape (Option I) J)

def ballots (I J : Type*) [DecidableEq I] (d : Bool) :=
  expand (encode (I := Option I) (J := J)) (Parity.output d)

theorem legal : Law (source I J) := tensor_law Parity.law tape_law

theorem deletion : Deletions (source I J) (source I J) (ballots I J false) (ballots I J true) :=
  expand_deletions Parity.law Parity.law Parity.deleted hides

theorem exact_gap : contrast (source I J) (source I J) (ballots I J false) (ballots I J true)
    (accepted vote) = 1 / (2 : ℝ)^Fintype.card I := by
  exact (expand_bias _ _ tape_law anyVote _ _ inverse).trans vote_base

omit [DecidableEq I] [Fintype J] in
theorem vote_upper (z : Option I × Option J → Bool) (hz : 0 < weak vote z) :
    weak vote z ∈ Icc 1 (Fintype.card I + 1) := by
  exact mem_Icc.mpr ⟨hz, (card_le_univ _).trans (by simp)⟩

theorem vote_lower (s : Finset ℕ)
    (hs : ∀ z, mass (source I J) (ballots I J false) z ≠ mass (source I J) (ballots I J true) z →
      0 < weak vote z → weak vote z ∈ s) :
    Fintype.card I + 1 ≤ s.card := by
  have hh := width legal legal deletion vote_local s hs (fun z a _ => (vote_cost z a).le)
    (by rw [exact_gap]; positivity)
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_option] at hh
  exact Nat.le_of_mul_le_mul_right hh (Nat.succ_pos _)

theorem exact_spectrum :
    ∀ a ∈ Icc 1 (Fintype.card I + 1), ∃ z,
      mass (source I J) (ballots I J false) z ≠ mass (source I J) (ballots I J true) z ∧
        weak vote z = a := by
  intro a ha
  by_contra! h
  have hh := vote_lower ((Icc 1 (Fintype.card I + 1)).erase a)
    (I := I) (J := J) (fun z hz hp => mem_erase.mpr ⟨h z hz,vote_upper z hp⟩)
  rw [card_erase_of_mem ha,Nat.card_Icc] at hh
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
