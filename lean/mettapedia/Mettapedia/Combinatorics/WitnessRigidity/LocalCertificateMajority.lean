import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateBlocks

/-!
# Three votes give equality in the two-sided certificate bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Majority

abbrev Axis := Option Bool
abbrev Vote := Axis → Bool

def wins (b : Bool) (z : Vote) :=
  (z none = b ∧ z (some false) = b) ∨ (z none = b ∧ z (some true) = b) ∨
    (z (some false) = b ∧ z (some true) = b)

theorem other : reject (wins true) = wins false := by
  ext z
  cases h₀ : z none <;> cases h₁ : z (some false) <;> cases h₂ : z (some true) <;>
    simp [reject,wins,h₀,h₁,h₂]

theorem bounded {X Y : Type*} (f : X → Vote) (g : Y → Vote) (b : Bool) :
    Bounded f g (wins b) 2 := by
  rintro x (⟨h₀,h₁⟩|⟨h₀,h₂⟩|⟨h₁,h₂⟩)
  · refine ⟨{none,some false},by simp,fun y h => Or.inl ⟨?_,?_⟩⟩
    · exact (h none (by simp)).symm.trans h₀
    exact (h (some false) (by simp)).symm.trans h₁
  · refine ⟨{none,some true},by simp,fun y h => Or.inr (Or.inl ⟨?_,?_⟩)⟩
    · exact (h none (by simp)).symm.trans h₀
    exact (h (some true) (by simp)).symm.trans h₂
  refine ⟨{some false,some true},by simp,fun y h => Or.inr (Or.inr ⟨?_,?_⟩)⟩
  · exact (h (some false) (by simp)).symm.trans h₁
  exact (h (some true) (by simp)).symm.trans h₂

abbrev law := Parity.uniform Bool
abbrev base (d : Bool) := Parity.output (I := Bool) d

theorem rate : bias law law (base true) (base false) (wins true) = 1/2 := by
  have he : (univ : Finset (Finset Bool)) = {∅,{false},{true},{false,true}} := by decide
  have hs (f : Finset Bool → ℝ) : ∑ x, f x =
      f ∅ + (f {false} + (f {true} + f {false,true})) := by
    rw [he,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [bias,mean,hs,law,base,bit,Parity.uniform,Parity.output,wins]

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
