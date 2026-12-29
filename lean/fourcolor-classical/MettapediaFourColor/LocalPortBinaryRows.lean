import MettapediaFourColor.LocalPortBinaryExchange

/-!
# Forced transitions on the rim of two erased adjacent pentagons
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

/-- Seven labelled cuts of the six-cycle. The first rim bit is fixed at zero. -/
def west : Bits := ![0,1,0,0,0,1]
def hinge : Bits := ![0,1,1,0,1,1]
def east : Bits := ![0,0,1,0,1,0]
def alt : Bits := ![0,1,0,1,0,1]
def mid : Bits := ![0,1,0,0,1,0]
def low : Bits := ![0,0,0,1,0,1]
def high : Bits := ![0,1,0,0,1,1]

theorem sum_west : west + hinge = east := by decide +kernel
theorem sum_east : east + hinge = west := by decide +kernel

variable {z : Fin 6 → W} {x y u : Bits}

theorem Tight.force (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = x)
    (h : Offer H z X y) (i : Fin 6) (m : x i ≠ x (i + 1))
    (rule : ∀ j, Along x y i j → Yields x y i j u) : Offer H z X u := by
  obtain ⟨j,s,r⟩ := t.step d e h m
  exact accept d e h s (rule j r)

theorem Tight.depart (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = hinge)
    (h : Offer H z X west) : Offer H z X alt ∨ Offer H z X mid := by
  obtain ⟨j,s,r⟩ := t.step d e h (i := 0) (by decide +kernel)
  have f : ∀ j, Along hinge west 0 j →
      Yields hinge west 0 j alt ∨ Yields hinge west 0 j mid := by decide +kernel
  exact (f j r).imp (accept d e h s) (accept d e h s)

theorem Tight.fork (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = alt)
    (h : Offer H z X hinge) : Offer H z X west ∨ Offer H z X east := by
  obtain ⟨j,s,r⟩ := t.step d e h (i := 0) (by decide +kernel)
  have f : ∀ j, Along alt hinge 0 j → Yields alt hinge 0 j west ∨ j = 1 := by decide +kernel
  rcases f j r with a | rfl
  · exact Or.inl (accept d e h s a)
  obtain ⟨k,g,b⟩ := t.step d e h (i := 2) (by decide +kernel)
  have f' : ∀ k, Along alt hinge 2 k → Yields alt hinge 2 k east ∨ k = 1 := by decide +kernel
  rcases f' k b with a | rfl
  · exact Or.inr (accept d e h g a)
  exact absurd (s.symm.unique d.divides g.symm) (by decide)

theorem Tight.westStep (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = west)
    (h : Offer H z X alt) : Offer H z X hinge :=
  t.force d e h 0 (by decide +kernel) (by decide +kernel)

theorem Tight.eastStep (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = east)
    (h : Offer H z X alt) : Offer H z X hinge :=
  t.force d e h 1 (by decide +kernel) (by decide +kernel)

theorem Tight.midStep (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = mid)
    (h : Offer H z X hinge) : Offer H z X low :=
  t.force d e h 0 (by decide +kernel) (by decide +kernel)

theorem Tight.lowStep (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = low)
    (h : Offer H z X mid) : Offer H z X high :=
  t.force d e h 2 (by decide +kernel) (by decide +kernel)

theorem Tight.highStep (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = high)
    (h : Offer H z X low) : Offer H z X alt :=
  t.force d e h 0 (by decide +kernel) (by decide +kernel)

theorem Tight.altStep (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = alt)
    (h : Offer H z X high) : Offer H z X west :=
  t.force d e h 4 (by decide +kernel) (by decide +kernel)


end
end FourColor.Augment.Local.Port.Vertex.Binary
