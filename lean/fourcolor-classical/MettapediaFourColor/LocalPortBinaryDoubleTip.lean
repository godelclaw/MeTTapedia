import MettapediaFourColor.LocalPortBinaryDoubleRim

/-!
# Rigid counts on every common corner of a pair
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

theorem chart_fork (a : G.Adj (v 0) t) (b : G.Adj (v 1) t) (five : G.degree t = 5) :
    ∃ i j k, Fork (away2 G (v 0) (v 1)) t i j k ∧
      ((i = v 3 ∧ j = v 7) ∨ (i = v 4 ∧ j = v 6)) := by
  have rot {p q r} : Corner R p q r → Corner R q r p := Corner.rotate R geo.triangular
  have x {i j : Fin 8} (s : disk.Step (0 : Fin 2) i j) :
      Corner R (v 0) (v i) (v j) := h.corner s
  have y {i j : Fin 8} (s : disk.Step (1 : Fin 2) i j) :
      Corner R (v 1) (v i) (v j) := h.corner s
  rcases tips geo h a b with rfl|rfl
  · have l : Corner R (v 2) (v 0) (v 3) :=
      rot (rot (x (i := 3) (j := 2) (by decide +kernel)))
    have m : Corner R (v 2) (v 1) (v 0) :=
      rot (x (i := 2) (j := 1) (by decide +kernel))
    have r : Corner R (v 2) (v 7) (v 1) :=
      rot (y (i := 2) (j := 7) (by decide +kernel))
    obtain ⟨k,g⟩ := fork_rim geo five l m r
    exact ⟨_,_,k,g,.inl ⟨rfl,rfl⟩⟩
  have l : Corner R (v 5) (v 1) (v 6) :=
    rot (rot (y (i := 6) (j := 5) (by decide +kernel)))
  have m : Corner R (v 5) (v 0) (v 1) :=
    rot (y (i := 5) (j := 0) (by decide +kernel))
  have r : Corner R (v 5) (v 4) (v 0) :=
    rot (x (i := 5) (j := 4) (by decide +kernel))
  obtain ⟨k,g⟩ := fork_rim geo five l m r
  rw [away2,swap] at g
  exact ⟨_,_,k,g.rev,.inr ⟨rfl,rfl⟩⟩

theorem third (d : Divides (disk.chartGraph G v) (v ∘ disk.rim))
    (a : G.Adj (v 0) t) (b : G.Adj (v 1) t) (five : G.degree t = 5)
    (cl : Moment.Closed (holeAt (away2 G (v 0) (v 1)) t) S)
    (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    ∃ u : ℤ, (S.card : ℤ) = 58 * u ∧
      ((keep (away2 G (v 0) (v 1)) S).card : ℤ) = 18 * u := by
  have c := closed (sub _ _) cl
  obtain ⟨u,m⟩ := (chart_window geo h d).measure c fun q hq => miss q (mem.mp hq).1
  obtain ⟨i,j,k,g,which⟩ := chart_fork geo h a b five
  exact ⟨u,g.three cl m which,m.size⟩

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
