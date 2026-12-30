import MettapediaFourColor.LocalPortBinaryRestore
import MettapediaFourColor.StraightEraseFill
import MettapediaFourColor.LocalPortMomentMass

/-!
# Counting restorations within a closed family
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

attribute [local instance] Classical.propDecidable

theorem sum_keep (S : Finset (W → Ink)) (K : SimpleGraph W) (f : (W → Ink) → ℤ) :
    ∑ p ∈ keep K S, f p = ∑ p ∈ S, if Vertex.Proper K p then f p else 0 := by
  simp only [keep,Finset.sum_filter]

variable [Finite W] [DecidableEq W]

theorem at_site (cl : Moment.Closed (erase G I) S) (hx : I x) (p : W → Ink) (a : Ink) :
    Function.update p x a ∈ S ↔ p ∈ S := by
  have same (v) (hv : ¬ I v) : Function.update p x a v = p v :=
    Function.update_of_ne (show v ≠ x from fun e => hv (e.symm ▸ hx)) a p
  exact ⟨fun h => along cl h (Straight.Surround.fill_erased fun v hv => (same v hv).symm),
    fun h => along cl h (Straight.Surround.fill_erased same)⟩

/-- Each of the four possible names at an erased site occurs with
the very same exterior, even inside one Kempe class. -/
theorem sum_site (cl : Moment.Closed (erase G I) S) (hx : I x) (f : (W → Ink) → ℤ) :
    ∑ p ∈ S, ∑ a : Ink, f (Function.update p x a) = 4 * ∑ p ∈ S, f p := by
  let _ := Fintype.ofFinite W
  have expand (g : (W → Ink) → ℤ) :
      ∑ p, (if p ∈ S then g p else 0) = ∑ p ∈ S, g p := by
    rw [← Finset.sum_filter]
    congr 1
    ext
    simp
  have h := fourfold x fun p => if p ∈ S then f p else 0
  simp only [at_site cl hx,← Finset.ite_sum_zero,expand] at h
  exact h

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
