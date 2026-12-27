import MettapediaFourColor.StraightExample

/-!
# No sequence of quotient exchanges can release this start
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Rigid

namespace Seventeen

private theorem pair01 : Together folded field (0,0) (0,1) := by
  apply together 0 [(5,11),(11,12),(12,9),(9,4),(4,0),(2,0)]
  · simp only [Attached]
    decide +kernel
  decide +kernel

private theorem pair02 : Together folded field (0,0) (1,0) := by
  apply together 0 [(11,1),(9,7),(7,0),(3,0),(1,0)]
  · simp only [Attached]
    decide +kernel
  decide +kernel

private theorem pair03 : Together folded field (0,0) (1,1) := by
  apply together 0 [(8,9),(9,10),(10,11),(11,6),(6,0)]
  · simp only [Attached]
    decide +kernel
  decide +kernel

private theorem pair12 : Together folded field (0,1) (1,0) := by
  apply together 1 [(12,7),(7,2),(5,1),(2,3),(3,4),(4,1)]
  · simp only [Attached]
    decide +kernel
  decide +kernel

private theorem pair13 : Together folded field (0,1) (1,1) := by
  apply together 2 [(6,12),(12,10),(5,10),(10,4),(4,8),(8,2)]
  · simp only [Attached]
    decide +kernel
  decide +kernel

private theorem pair23 : Together folded field (1,0) (1,1) := by
  apply together 1 [(10,1),(3,8),(8,7),(7,6),(6,1)]
  · simp only [Attached]
    decide +kernel
  decide +kernel

theorem frozen : Solid folded field := by
  intro c d h
  have cases : ∀ a b : Ink, a ≠ b →
      (a = (0,0) ∧ b = (0,1)) ∨
      (a = (0,1) ∧ b = (0,0)) ∨
      (a = (0,0) ∧ b = (1,0)) ∨
      (a = (1,0) ∧ b = (0,0)) ∨
      (a = (0,0) ∧ b = (1,1)) ∨
      (a = (1,1) ∧ b = (0,0)) ∨
      (a = (0,1) ∧ b = (1,0)) ∨
      (a = (1,0) ∧ b = (0,1)) ∨
      (a = (0,1) ∧ b = (1,1)) ∨
      (a = (1,1) ∧ b = (0,1)) ∨
      (a = (1,0) ∧ b = (1,1)) ∨
      (a = (1,1) ∧ b = (1,0)) := by decide +kernel
  rcases cases c d h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pair01
  · exact pair01.symm
  · exact pair02
  · exact pair02.symm
  · exact pair03
  · exact pair03.symm
  · exact pair12
  · exact pair12.symm
  · exact pair13
  · exact pair13.symm
  · exact pair23
  · exact pair23.symm

theorem trapped {q} (steps : Vertex.Route folded field q) : ¬rim.Fill (q ∘ label) :=
  blocked rim label frozen bad steps

end Seventeen

end Rigid

end
end FourColor.Augment.Local.Straight
