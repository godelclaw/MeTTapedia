import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateOptimum

/-!
# Exact construction costs even for unnamed votes

The output consists of two distinct indices whose votes agree. There
is no requirement to output a vote, bit values or a transcript.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
namespace Majority
open Cylinder
variable {J : Type*} [Fintype J]
variable [DecidableEq J] {k : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem correct_iff (t : QueryTree (Index J) Bool Bool k) :
    Solves (verdict ∘ Blocks.decode) t ↔ (∀ x, t.run x = true ↔ passes J x) :=
  forall_congr' fun _ => verdict_iff ..

theorem search_lower (t : QueryTree (Index J) Bool (Axis × Axis) k)
    (ht : Solves (pair ∘ Blocks.decode) t) :
    3 * (Fintype.card J + 1) ≤ k ∧
      ∀ d, 5 * (Fintype.card J + 1 : ℝ) / 2 ≤ reads t.trace d := by
  obtain ⟨u,hu,hs⟩ := transfer (S := verdict ∘ Blocks.decode)
    (fun x s => (both x s).mpr) ht
  have he := (correct_iff u).mp hs
  rw [show t.trace = u.trace from funext hu.trace]
  exact ⟨depth_lower u he,tree_lower u he⟩

theorem search_upper (J : Type*) [Fintype J] [DecidableEq J] :
    ∃ t : QueryTree (Index J) Bool (Axis × Axis) (3 * (Fintype.card J + 1)),
      Solves (pair ∘ Blocks.decode) t ∧
      ∀ d, reads t.trace d = 5 * (Fintype.card J + 1 : ℝ) / 2 := by
  have hh := (correct_iff (procedure J)).mpr (fun x => (proc_spec x).1)
  obtain ⟨u,hu,hs⟩ := transfer (S := pair ∘ Blocks.decode)
    (fun x s => (both x s).mp) hh
  rw [← depth_exact]
  refine ⟨u,hs,?_⟩
  rw [← show (procedure J).trace = u.trace from funext hu.trace]
  exact attains

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
