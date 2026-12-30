import MettapediaFourColor.LocalPortBinaryRestock
import MettapediaFourColor.LocalPortExchangeDouble

/-!
# The three surviving neighbours of a common pentagon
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

include geo in
theorem fork_rim {i j : W} (five : G.degree t = 5)
    (a : Corner R t x i) (b : Corner R t y x) (c : Corner R t j y) :
    ∃ k, Fork (away2 G x y) t i j k := by
  obtain ⟨r,o,r0⟩ := RimAt.around geo five a.2.1
  have r1 : r 1 = x := corner_left_unique (o.order 0) (r0.symm ▸ a)
  have r2 : r 2 = y := corner_left_unique (o.order 1) (show Corner R t y (r 1) by rwa [r1])
  have r3 : r 3 = j := corner_left_unique (o.order 2) (show Corner R t j (r 2) by rwa [r2])
  subst i x y j
  have d {m n : Fin 5} (h : m ≠ n) : r m ≠ r n := fun e => h (o.dist e)
  have e (k : Fin 5) (k1 : k ≠ 1) (k2 : k ≠ 2) :
      (away2 G (r 1) (r 2)).Adj t (r k) :=
    ⟨(o.spoke 1).ne,d k1,(o.spoke 2).ne,d k2,o.spoke k⟩
  refine ⟨r 4,?_,⟨d (by decide),d (by decide),d (by decide),d (by decide),
    (o.edge geo.triangular 4).symm⟩,⟨d (by decide),d (by decide),d (by decide),
    d (by decide),(o.edge geo.triangular 3).symm⟩⟩
  intro v
  constructor
  · intro h
    obtain ⟨m,rfl⟩ := o.covers h.2.2.2.2
    have q : m ≠ 1 := fun k => h.2.1 (congrArg r k)
    have l : m ≠ 2 := fun k => h.2.2.2.1 (congrArg r k)
    fin_cases m <;> first | contradiction | exact Or.inl rfl | exact Or.inr (.inl rfl)
                          | exact Or.inr (.inr rfl)
  rintro (rfl|rfl|rfl) <;> exact e _ (by decide) (by decide)

omit [Finite W] in
theorem Fork.rev {H : SimpleGraph W} {i j k : W} (f : Fork H t i j k) : Fork H t j i k :=
  ⟨by intro a; rw [f.row]; tauto,f.right.symm,f.left.symm⟩

omit [G.LocallyFinite] [Finite W] in
theorem chart_outside {z : Fin 8 → W} :
    disk.chartGraph G z = away2 G (z 0) (z 1) := by
  have m (i : W) : ¬ disk.support z i ↔ i ≠ z 0 ∧ i ≠ z 1 := by
    refine ⟨fun h => ⟨fun e => h ⟨(0 : Fin 2),e.symm⟩,fun e => h ⟨(1 : Fin 2),e.symm⟩⟩,?_⟩
    rintro ⟨a,b⟩ ⟨c,e⟩
    change Fin 2 at c
    fin_cases c
    · exact a e.symm
    exact b e.symm
  ext i j
  change (¬disk.support z i ∧ ¬disk.support z j ∧ G.Adj i j) ↔
    (i ≠ z 0 ∧ j ≠ z 0 ∧ i ≠ z 1 ∧ j ≠ z 1 ∧ G.Adj i j)
  rw [m,m]
  tauto

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
