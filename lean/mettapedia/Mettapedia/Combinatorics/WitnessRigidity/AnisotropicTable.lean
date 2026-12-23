import Mettapedia.Combinatorics.WitnessRigidity.TwinsPairs

/-!
# Further constraints for paired equal squares
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins


def balanced (a : Triple) : Prop := a.1 = a.2.1

def side (a b w : Triple) : Prop :=
  balanced w ∧ fits 1 0 a w ∧ fits 1 0 a (a+w) ∧ fits 0 0 b (a-w)

def top (a b w : Triple) : Prop :=
  balanced w ∧ fits 0 1 w (a+b) ∧ fits 0 1 w (b-a)

instance (a : Triple) : Decidable (balanced a) := by unfold balanced; infer_instance

instance (a b w : Triple) : Decidable (side a b w) := by unfold side; infer_instance

instance (a b w : Triple) : Decidable (top a b w) := by unfold top; infer_instance

theorem aligned : ∀ a b : Triple, balanced a → balanced b → pass a b →
    a ≠ 0 ∨ b ≠ 0 → ∀ w : Triple, side a b w ∨ top a b w → w.1 + w.2.2 = 0 := by
  decide +kernel

theorem radial : ∀ w : Triple, top 0 0 w → w.1 = 0 := by decide +kernel

def linked (v w : Triple) : Prop :=
  (side 0 0 w ∧ side 0 0 (v+w)) ∨ (top 0 0 w ∧ fits 0 1 w v)
instance (v w : Triple) : Decidable (linked v w) := by unfold linked; infer_instance

theorem forced : ∀ v : Triple, side 0 0 v → v.1 ≠ v.2.2 → ∀ w : Triple,
    linked v w → w.1 + w.2.2 = 0 := by
  decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
