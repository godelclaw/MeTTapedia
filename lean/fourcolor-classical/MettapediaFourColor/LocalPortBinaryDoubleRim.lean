import MettapediaFourColor.LocalPortBinaryForkRim

/-!
# The restored pair and both possible third vertices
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

open Wheel Wheel.Parallel Vertex.Exchange Vertex.Exchange.Star.Double
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable [G.LocallyFinite] {R : Data G} [Finite W] (geo : WheelGeometricDomain.Data R)

variable {v : Fin 8 → W} (h : disk.Chart R v)

include geo h

theorem chart_window (d : Divides (disk.chartGraph G v) (v ∘ disk.rim)) :
    PairPatch G (v 0) (v 1) (v ∘ disk.rim) := by
  have inj := Star.Double.distinct geo h
  have ne {i j : Fin 8} (r : i ≠ j) : v i ≠ v j := fun e => r (inj e)
  have ax {i : Fin 8} (a : disk.AtCell (0 : Fin 2) i) : G.Adj (v 0) (v i) := h.adj a
  have ay {i : Fin 8} (a : disk.AtCell (1 : Fin 2) i) : G.Adj (v 1) (v i) := h.adj a
  refine ⟨ax (by decide +kernel),?_,?_,?_,?_,?_⟩
  · intro p c
    change avoid _ _ _ _ ↔ c ≠ p (v 2) ∧ c ≠ p (v 3) ∧ c ≠ p (v 4) ∧ c ≠ p (v 5)
    constructor
    · intro m
      exact ⟨m _ ⟨ne (by decide),ne (by decide),ax (by decide +kernel)⟩,
        m _ ⟨ne (by decide),ne (by decide),ax (by decide +kernel)⟩,
        m _ ⟨ne (by decide),ne (by decide),ax (by decide +kernel)⟩,
        m _ ⟨ne (by decide),ne (by decide),ax (by decide +kernel)⟩⟩
    rintro ⟨a,b,c',d'⟩ i e
    obtain ⟨l,rfl⟩ := h.cover geo (c := (0 : Fin 2)) e.2.2
    change Fin 5 at l
    fin_cases l
    exacts [(e.2.1 rfl).elim,d',c',b,a]
  · intro p c
    change avoid _ _ _ _ ↔ c ≠ p (v 5) ∧ c ≠ p (v 6) ∧ c ≠ p (v 7) ∧ c ≠ p (v 2)
    constructor
    · intro m
      exact ⟨m _ ⟨ne (by decide),ne (by decide),ay (by decide +kernel)⟩,
        m _ ⟨ne (by decide),ne (by decide),ay (by decide +kernel)⟩,
        m _ ⟨ne (by decide),ne (by decide),ay (by decide +kernel)⟩,
        m _ ⟨ne (by decide),ne (by decide),ay (by decide +kernel)⟩⟩
    rintro ⟨a,b,c',d'⟩ i e
    obtain ⟨l,rfl⟩ := h.cover geo (c := (1 : Fin 2)) e.2.2
    change Fin 5 at l
    fin_cases l
    exacts [a,(e.2.1 rfl).elim,d',c',b]
  · intro i
    exact ⟨fun e => h.outside geo Star.Double.room i ⟨(0 : Fin 2),e.symm⟩,
      fun e => h.outside geo Star.Double.room i ⟨(1 : Fin 2),e.symm⟩⟩
  · rw [← chart_outside]
    exact h.sides geo Star.Double.room
  rwa [← chart_outside]

theorem tips (a : G.Adj (v 0) t) (b : G.Adj (v 1) t) :
    t = v 2 ∨ t = v 5 := by
  obtain ⟨i,rfl⟩ := h.cover geo (c := (0 : Fin 2)) a
  change Fin 5 at i
  fin_cases i
  · exact (b.ne rfl).elim
  · exact .inr rfl
  · exact (h.no_chord geo (c := (0 : Fin 2)) (i := (1 : Fin 8)) (j := (4 : Fin 8))
      (by decide +kernel) b).elim
  · exact (h.no_chord geo (c := (0 : Fin 2)) (i := (1 : Fin 8)) (j := (3 : Fin 8))
      (by decide +kernel) b).elim
  exact .inl rfl

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
