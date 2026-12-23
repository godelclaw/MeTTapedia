import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateExpected

/-!
# Two stages for deciding a majority of parity blocks
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Majority
variable {J : Type*} [Fintype J]

def first (J : Type*) [Fintype J] : Finset (Index J) :=
  {none,some false} ×ˢ univ

def last (J : Type*) [Fintype J] : Finset (Index J) :=
  {some true} ×ˢ univ

theorem cover [DecidableEq J] : first J ∪ last J = univ := by
  ext ⟨i,j⟩
  rcases i with _|(_|_) <;> simp [first,last]

theorem stages : (first J).card = 2 * (Fintype.card J + 1) ∧
    (last J).card = Fintype.card J + 1 := by
  simp [first,last]

def tie (v : Vote) := v none ≠ v (some false)

theorem stage_one {z w : Data J} (h : ∀ k ∈ first J, z k = w k) :
    (tie (Blocks.decode z) ↔ tie (Blocks.decode w)) ∧
    (¬ tie (Blocks.decode z) → (passes J z ↔ passes J w)) := by
  have ha (i : Axis) (hi : i ∈ ({none,some false} : Finset Axis)) (j : Option J) :
      z (i,j) = w (i,j) := h _ (mem_product.mpr ⟨hi,mem_univ _⟩)
  have he (i : Axis) (hi : i ∈ ({none,some false} : Finset Axis)) :
      Blocks.decode z i = Blocks.decode w i := by
    have hh : (fun j => z (i,j)) = fun j => w (i,j) := funext (ha i hi)
    rw [Blocks.decode,Blocks.decode,hh]
  refine ⟨?_,fun hn => ?_⟩
  · rw [tie,tie,he none (by simp),he (some false) (by simp)]
  have hh : Blocks.decode z none = Blocks.decode z (some false) := not_not.mp hn
  simp only [passes,Function.comp_apply,wins,← he none (by simp),← he (some false) (by simp),hh]
  tauto

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
