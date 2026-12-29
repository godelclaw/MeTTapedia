import MettapediaFourColor.LocalPortTrailPairing
import MettapediaFourColor.LocalPortTrailSecond

/-!
# Which prescribed outputs can a second phase reach?
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {a b : Ink} {w : Fin k → Ink}

theorem can_finish (disk : PlanarCuts H z) (ne : a ≠ b) (nb : b ≠ 0)
    (fst : Cube.Phase H p q a) :
    (∃ t, Cube.Phase H q t b ∧ t ∘ z = w) ↔
      Meets q b (rim z w b) ∧ Closed H z (bit b ∘ q) (flipBit p z w a) := by
  constructor
  · rintro ⟨t,s,rfl⟩
    refine ⟨on_rim.mpr (fun _ => steady s _),?_⟩
    let mask (x) := bit a (q x) + bit a (t x)
    refine closed disk (v := mask) ?_ ?_
    · intro i j e f
      have h : (graph H (bit b ∘ q)).Adj i j := ⟨e,f⟩
      rw [← layer fst.2.1 nb] at h
      have eq := s.constant fst.2.1 h.reachable
      exact (show ∀ a x y u v : Ink, a ≠ 0 → x+y = u+v →
        bit a x + bit a y = bit a u + bit a v by decide +kernel) _ _ _ _ _ fst.1 eq
    intro i
    unfold flipBit mask
    rw [steady fst]
    rfl
  rintro ⟨m,s⟩
  apply (final_phase fst.1 nb ne fst).mpr
  obtain ⟨_,flat,read⟩ := restore disk.divides s
  refine ⟨m,?_⟩
  rintro i j ⟨_,d⟩ path
  exact d ((read i).symm.trans ((along_bit path flat).trans (read j)))

end
end FourColor.Augment.Local.Port.Vertex.Trail
