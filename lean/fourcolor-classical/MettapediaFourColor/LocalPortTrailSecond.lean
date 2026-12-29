import MettapediaFourColor.LocalPortTrailBridge
import MettapediaFourColor.LocalPortTrailRequest

/-!
# The last phase only checks splits of incompatible requests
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

/-- A desired output word asks each site to change a specific bit. -/
def flipBit (p : W → Ink) (z : Fin k → W) (w : Fin k → Ink) (a : Ink) (i : Fin k) :=
  bit a (p (z i)) + bit a (w i)

def Conflict (p : W → Ink) (z : Fin k → W) (w : Fin k → Ink) (a b : Ink) (i j : Fin k) :=
  bit b (w i) = bit b (w j) ∧ flipBit p z w a i ≠ flipBit p z w a j

def rim (z : Fin k → W) (w : Fin k → Ink) (b : Ink) (v : W) (x : F2) :=
  ∃ i, z i = v ∧ bit b (w i) = x

omit [NeZero k] in
theorem on_rim :
    Meets q b (rim z w b) ↔ ∀ i, bit b (q (z i)) = bit b (w i) := by
  refine ⟨fun m i => m ⟨i,rfl,rfl⟩,?_⟩
  rintro h _ _ ⟨i,rfl,rfl⟩
  exact h i

theorem steady (h : Cube.Phase H p q a) (x) : bit a (p x) = bit a (q x) := by
  rcases h.2.2 x with e|e
  · rw [e]
  rw [← e]
  exact (show ∀ x a : Ink, a ≠ 0 → bit a x = bit a (x+a) by decide +kernel) _ _ h.1

theorem layer (ok : Vertex.Proper H q) (nb : b ≠ 0) :
    chains H q b = graph H (bit b ∘ q) := by
  ext i j
  refine ⟨fun e => ⟨e.1,?_⟩,fun e => ⟨e.1,?_⟩⟩
  · exact (show ∀ b x y : Ink, b ≠ 0 → x+y = b → bit b x = bit b y by
      decide +kernel) _ _ _ nb e.2
  exact (show ∀ b x y : Ink, b ≠ 0 → x ≠ y → bit b x = bit b y → x+y = b by
    decide +kernel) _ _ _ nb (ok e.1) e.2

omit [NeZero k] in
theorem final_phase (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) (fst : Cube.Phase H p q a) :
    (∃ t, Cube.Phase H q t b ∧ t ∘ z = w) ↔
      Meets q b (rim z w b) ∧ ∀ i j, Conflict p z w a b i j →
        ¬ (graph H (bit b ∘ q)).Reachable (z i) (z j) := by
  constructor
  · rintro ⟨t,s,rfl⟩
    refine ⟨on_rim.mpr (fun _ => steady s _),?_⟩
    rintro i j ⟨_,bad⟩ path
    rw [← layer fst.2.1 nb] at path
    apply bad
    unfold flipBit
    rw [steady fst _,steady fst _]
    exact consistent na fst.2.1 s
      (((on_rim (w := t ∘ z) (b := a) (q := t)).mpr (fun _ => rfl))) path
      ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
  rintro ⟨pins,no⟩
  have m := on_rim.mp pins
  have valid : Consistent H q b a (rim z w a) := by
    rintro _ _ _ _ path ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    rw [layer fst.2.1 nb] at path
    rw [← steady fst _,← steady fst _]
    by_contra clash
    exact no i j ⟨(m i).symm.trans ((Chamber.Layer.mono path).trans (m j)),clash⟩ path
  obtain ⟨t,step,hit⟩ := assign fst.2.1 nb na ne.symm valid
  refine ⟨t,step,?_⟩
  funext i
  exact (show ∀ a b x y : Ink, a ≠ 0 → b ≠ 0 → a ≠ b →
    bit a x = bit a y → bit b x = bit b y → x = y by decide +kernel)
    _ _ _ _ na nb ne (on_rim.mp hit i) ((steady step _).symm.trans (m i))

end
end FourColor.Augment.Local.Port.Vertex.Trail
