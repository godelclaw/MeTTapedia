import MettapediaFourColor.LocalPortFloodMultipleGain

/-!
# A ball with one exceptional face
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] {a b v : W}

def ExceptBall (H : SimpleGraph W) [H.LocallyFinite] (v : W) : ℕ → W → Prop
  | 0, x => 7 ≤ H.degree x → x = v
  | n + 1, x => (7 ≤ H.degree x → x = v) ∧ ∀ y, H.Adj x y → ExceptBall H v n y

theorem ExceptBall.here {n} (s : ExceptBall H v n a) : 7 ≤ H.degree a → a = v := by
  cases n with
  | zero => exact s
  | succ n => exact s.1

theorem ExceptBall.low {n} (s : ExceptBall H v n a) (e : a ≠ v) : H.degree a ≤ 6 :=
  Nat.le_of_not_gt (fun t => e (s.here t))

theorem ExceptBall.step {n} (s : ExceptBall H v (n + 1) a) (e : H.Adj a b) :
    ExceptBall H v n b := s.2 b e

theorem ExceptBall.of_global {n} (s : ∀ x, 7 ≤ H.degree x → x = v) :
    ExceptBall H v n a := by
  induction n generalizing a with
  | zero => exact s a
  | succ m ih => exact ⟨s a,fun _ _ => ih⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
