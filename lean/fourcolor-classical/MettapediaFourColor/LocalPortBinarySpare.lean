import MettapediaFourColor.LocalPortBinaryMeasure

/-!
# How often each part of the six-ring can be filled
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

def spare (a b c d t : Ink) := t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d

instance (a b c d t : Ink) : Decidable (spare a b c d t) := by
  unfold spare
  infer_instance

/-- On a proper four-vertex path every repeat frees one more
colour, even when the path is alternating. -/
theorem room (a b c d : Ink) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) :
    (∑ t, if spare a b c d t then (1:ℤ) else 0) = eqFee a c + eqFee a d + eqFee b d := by
  rw [← Moment.Triangle.four_eq]
  exact (show ∀ a b c d : Ink, a ≠ b → b ≠ c → c ≠ d →
    (Moment.Triangle.four fun t => if spare a b c d t then (1:ℤ) else 0) =
      eqFee a c + eqFee a d + eqFee b d by decide +kernel) _ _ _ _ ab bc cd

def arc (b : Bool) (w : Word 6) : Ink → Prop :=
  if b then spare (w 0) (w 1) (w 2) (w 3)
  else spare (w 3) (w 4) (w 5) (w 0)

instance (b : Bool) (w : Word 6) (a : Ink) : Decidable (arc b w a) := by
  unfold arc
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

def arcFee (b : Bool) (k : ℕ) :=
  if b then flag 2 k + flag 4 k + flag 64 k
  else flag 8192 k + flag 4 k + flag 8 k

theorem measure_arc (b : Bool) (ok : RimWord.Proper w) :
    (∑ t, if arc b w t then (1:ℤ) else 0) = arcFee b (Six.signature w) := by
  obtain ⟨e0,e1,e2,e3,_,_,e6⟩ := marks w
  cases b
  · have h := room (w 3) (w 4) (w 5) (w 0) (ok 3) (ok 4) (ok 5)
    rw [show eqFee (w 3) (w 0) = eqFee (w 0) (w 3) by simp [eqFee,eq_comm],
        show eqFee (w 4) (w 0) = eqFee (w 0) (w 4) by simp [eqFee,eq_comm],
        ← e6,← e1,← e2] at h
    exact h
  have h := room (w 0) (w 1) (w 2) (w 3) (ok 0) (ok 1) (ok 2)
  rw [← e0,← e1,← e3] at h
  exact h

variable {u : ℤ}

theorem Profile.slots (c : Profile S z u) (b : Bool) :
    (∑ p ∈ S, ∑ t, if arc b (p ∘ z) t then (1:ℤ) else 0) = 10 * u := by
  have fee : average (arcFee b) = 10 := by cases b <;> decide +kernel
  rw [Finset.sum_congr rfl fun p hp => measure_arc b (c.ok p hp), c.read, fee]

theorem Profile.equal_sides (c : Profile S z u) :
    (∑ p ∈ S, eqFee (p (z 1)) (p (z 5))) = 7 * u := by
  have fee : average (flag 256) = 7 := by decide +kernel
  have g (p : W → Ink) : eqFee (p (z 1)) (p (z 5)) = flag 256 (Six.signature (p ∘ z)) :=
    (marks (p ∘ z)).2.2.2.2.1.symm
  simp_rw [g]
  rw [c.read,fee]

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
