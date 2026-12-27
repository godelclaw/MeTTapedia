import MettapediaFourColor.LocalPortFloodThin

/-!
# A neighbourhood condition stated before choosing the repair
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {S : Set W} {U Y : Finset W} {a b d v : W}

variable [H.LocallyFinite]

/-- Every vertex reached in at most n steps from x has degree at most six. -/
def SmallBall (H : SimpleGraph W) [H.LocallyFinite] : ℕ → W → Prop
  | 0, x => H.degree x ≤ 6
  | n + 1, x => H.degree x ≤ 6 ∧ ∀ y, H.Adj x y → SmallBall H n y

theorem SmallBall.here {n} (s : SmallBall H n a) : H.degree a ≤ 6 := by
  cases n with
  | zero => exact s
  | succ n => exact s.1

theorem SmallBall.step {n} (s : SmallBall H (n + 1) a) (e : H.Adj a b) :
    SmallBall H n b := s.2 b e

theorem SmallBall.down {n} (s : SmallBall H (n + 1) a) : SmallBall H n a := by
  induction n generalizing a with
  | zero => exact s.here
  | succ n ih => exact ⟨s.here,fun _ e => ih (s.step e)⟩

open FourColor.Augment.Local.Port.Wheel

theorem SmallBall.edge {x} (s : SmallBall H 3 x) (t : a ∈ Wheel.core H x)
    (e : H.Adj a b) : SmallBall H 1 b := by
  rcases t with rfl|u
  · exact (s.step e).down
  exact (s.step u).step e

end Flood

end
end FourColor.Augment.Local.Port.Height
