import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.LocalPortZoneSides

/-!
# A patch specified by cyclic lists of neighbours
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
/-- Interior stars and exterior positions. The image of the rim
may have repeated vertices. -/
structure Plate where
  n : ℕ
  k : ℕ
  long : 0 < k
  row : Fin n → List (Fin (n+k))
  positive : ∀ c, 0 < (row c).length

namespace Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap

variable (P : Plate)
abbrev Cell := Fin P.n
abbrev Site := Fin P.k
abbrev Label := Fin (P.n + P.k)
instance : NeZero P.k := ⟨P.long.ne'⟩

def base (i : P.Cell) : P.Label := i.castAdd P.k
def rim (i : P.Site) : P.Label := i.natAdd P.n
def count (c : P.Cell) := (P.row c).length
def tip (c : P.Cell) (i : Fin (P.count c)) := (P.row c).get i
def succ (c : P.Cell) := WheelNeighborhood.next (P.positive c)

def Step (c : P.Cell) (x y : P.Label) :=
  ∃ i : Fin (P.count c), P.tip c i = x ∧ P.tip c (P.succ c i) = y

def AtCell (c : P.Cell) (x : P.Label) := ∃ i, P.tip c i = x

instance (c : P.Cell) (x y : P.Label) : Decidable (P.Step c x y) := by
  unfold Step
  infer_instance

instance (c : P.Cell) (x : P.Label) : Decidable (P.AtCell c x) := by
  unfold AtCell
  infer_instance

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

structure Chart (R : Data G) (z : P.Label → W) : Prop where
  size : ∀ c, G.degree (z (P.base c)) = P.count c
  turn : ∀ c i, Corner R (z (P.base c)) (z (P.tip c i)) (z (P.tip c (P.succ c i)))

variable {P} {z : P.Label → W} {c : P.Cell} {i j : P.Label}
omit [G.LocallyFinite] in
theorem distinct_next (R : Data G) {v a b d : W}
    (h : Corner R v a b) (t : Corner R v a d) : b = d :=
  congrArg (fun e : G.Dart => e.snd) (h.2.2.symm.trans t.2.2)

theorem Chart.adj (h : Chart P R z) (m : P.AtCell c i) : G.Adj (z (P.base c)) (z i) := by
  obtain ⟨t,rfl⟩ := m
  exact (h.turn c t).1

theorem Chart.corner (h : Chart P R z) (m : P.Step c i j) :
    Corner R (z (P.base c)) (z i) (z j) := by
  obtain ⟨t,rfl,rfl⟩ := m
  exact h.turn c t

end Plate
end
end FourColor.Augment.Local.Port.Wheel.Parallel
