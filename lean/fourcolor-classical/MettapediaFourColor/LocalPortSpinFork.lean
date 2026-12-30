import MettapediaFourColor.LocalPortSpinCollar

/-!
# The same two cuts colour the entire tube, leaving the repeat untouched
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

open Port.Dual
open Binary.Restore
namespace Mix
open Tally.Triad
variable {n : ℕ} {H : SimpleGraph (Point n)} {p q : Point n → Ink}

namespace Fork
open Swirl (Pt Time)
open Tally.Triad.Strand

theorem reached (n : ℕ) (t : Time) :
    Vertex.Route (net n chosen) (before 0) (shade t) := by
  have u := as_route (initial (n := n) limits (Swirl.tick t))
  unfold shade
  generalize names (Swirl.tick t) = b
  induction b using Equiv.Perm.swap_induction_on with
  | one => exact u
  | swap_mul o i j _ ih =>
    exact ih.trans (Port.Dual.swap_route (Vertex.route_proper (proper limits _) ih) i j)

def repaired (i : Point n) := Swirl.Fork.repaint project (shade 1) i

theorem outside {i : Point n} (far : 30 < (project i).val) : repaired i = shade 1 i :=
  (Patch.remote far _).2.2

theorem independent_of_length (n : ℕ) :
    (∀ t : Fin 3, Vertex.Route (net n chosen) (before 0) (shade ⟨t.val,by omega⟩)) ∧
    Vertex.Proper (source n) repaired ∧
    (∀ (k : Fin n) (i : Band), repaired (Spin.window k i) = shade 1 (Spin.window k i)) ∧
    (∀ ⦃i j⦄, (source n).Adj i j → repaired i + repaired j =
      Tally.Triad.decode (Strand.splice (shifts (foot 0) (shade 0)) (extend (foot 0) (shade 1))
        (shifts (foot 0) (shade 2)) (Swirl.Fork.west ∘ project) (Swirl.Fork.east ∘ project)) i j) :=
  ⟨fun _ => reached n _,(fit n).transfer.complete.1,
    fun k i => outside (remote_window k i),(fit n).transfer.complete.2⟩

end Fork
end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
