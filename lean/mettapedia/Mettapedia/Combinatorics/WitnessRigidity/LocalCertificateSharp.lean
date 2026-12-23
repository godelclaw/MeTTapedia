import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateMajority

/-!
# An infinite family attaining the two-sided bound

For three blocks of length d, certifying either outcome costs at most
2d. The maximum difference of acceptance rates is exactly one half.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Majority

variable (J : Type*) [Fintype J]

abbrev Input (J : Type*) := Finset Bool × (Axis → Finset J)
abbrev Index (J : Type*) := Axis × Option J
abbrev Data (J : Type*) := Index J → Bool

def sample := tensor law (Blocks.tape Axis J)
def report (d : Bool) : Input J → Data J := expand Blocks.encode (base d)
def passes : Data J → Prop := wins true ∘ Blocks.decode

theorem count : Fintype.card (Index J) = 3 * (Fintype.card J + 1) := by
  simp [Index,Axis]

theorem valid : Law (sample J) := tensor_law Parity.law Blocks.tape_law

theorem hides : Deletions (sample J) (sample J) (report J true) (report J false) :=
  expand_deletions Parity.law Parity.law (fun i => (Parity.deleted i).symm) Blocks.hides

theorem gap_one : gap (sample J) (sample J) (report J true) (report J false) = 1 :=
  expand_separated Parity.law Parity.law Blocks.tape_law
    (fun x y _ _ => Ne.symm (Parity.disjoint y x)) Blocks.inverse

theorem advantage :
    bias (sample J) (sample J) (report J true) (report J false) (passes J) = 1/2 :=
  (expand_bias _ _ Blocks.tape_law (wins true) _ _ Blocks.inverse).trans rate

theorem yes : Bounded (report J true) (report J false) (passes J)
    (2 * (Fintype.card J + 1)) :=
  expand_certificates (bounded _ _ true) Blocks.local_block Blocks.inverse

theorem no : Bounded (report J false) (report J true) (reject (passes J))
    (2 * (Fintype.card J + 1)) := by
  change Bounded _ _ (reject (wins true) ∘ Blocks.decode) _
  rw [other]
  exact expand_certificates (bounded _ _ false) Blocks.local_block Blocks.inverse

theorem tight :
    (2 * (Fintype.card (Index J) : ℝ) - 2 * (Fintype.card J + 1 : ℝ)) *
      bias (sample J) (sample J) (report J true) (report J false) (passes J) =
      2 * (Fintype.card J + 1 : ℝ) *
        gap (sample J) (sample J) (report J true) (report J false) := by
  rw [count,advantage,gap_one]
  push_cast
  ring

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
