import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateProcedure

/-!
# The same tree attains both expected cost lower bounds
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Majority
variable {J : Type*} [Fintype J]

theorem tie_rate (d : Bool) : mean law (JointTest.bit tie ∘ base d) = 1/2 := by
  have he : (univ : Finset (Finset Bool)) = {∅,{false},{true},{false,true}} := by decide
  have hs (f : Finset Bool → ℝ) : ∑ x, f x =
      f ∅ + (f {false} + (f {true} + f {false,true})) := by
    rw [he,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  cases d <;> norm_num [mean,hs,law,base,JointTest.bit,Parity.uniform,Parity.output,tie]

theorem tie_total (d : Bool) :
    mean (sample J) (JointTest.bit tie ∘ Blocks.decode ∘ report J d) = 1/2 :=
  (expand_mean _ Blocks.tape_law _ (JointTest.bit tie) Blocks.inverse).trans (tie_rate d)

variable [DecidableEq J]

theorem attains (d : Bool) :
    reads (procedure J).trace d = 5 * (Fintype.card J + 1 : ℝ) / 2 := by
  let c : ℝ := Fintype.card J + 1
  have he : work (procedure J).trace d = (fun _ => 2*c) +
      c • (JointTest.bit tie ∘ Blocks.decode ∘ report J d) := by
    funext x
    rw [work,(proc_spec _).2]
    by_cases h : tie (Blocks.decode (report J d x))
    · rw [ite_eq_left h,card_univ,count]
      simp [JointTest.bit,h,c]
      ring
    rw [ite_eq_right h,stages.1]
    simp [JointTest.bit,h,c]
  rw [reads, he,mean_add,mean_const (valid J),mean_scale,tie_total]
  unfold c
  ring

theorem optimal {k : ℕ} (t : QueryTree (Index J) Bool Bool k)
    (ht : ∀ z, t.run z = true ↔ passes J z) (d : Bool) :
    ((∀ z, (procedure J).run z = true ↔ passes J z) ∧
      reads (procedure J).trace d ≤ reads t.trace d) ∧
      0 + (last J).toList.length + (first J).toList.length ≤ k := by
  rw [attains]
  exact ⟨⟨fun z => (proc_spec z).1,tree_lower t ht d⟩,depth_exact.trans_le (depth_lower t ht)⟩

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
