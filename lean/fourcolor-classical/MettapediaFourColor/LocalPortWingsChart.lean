import MettapediaFourColor.LocalPortWings

/-!
# The rotations on two joined wings
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

abbrev Cell := Fin 8
abbrev Label := Fin 18

def base (i : Cell) : Label := i.castLE (by decide)
def rim (i : Site) : Label := ⟨8 + i.val,by omega⟩

/-- The order on each interior star. The first four cells are P, Q,
A, X. Cells 4 and 5 form one wing and cells 6 and 7 form the other.
The ten remaining labels follow the outer circuit. -/
def row : Cell → List Label := ![
  [2, 1, 3, 5, 4],
  [2, 6, 7, 3, 0],
  [9, 8, 6, 1, 0, 4, 10],
  [0, 1, 7, 14, 5],
  [2, 0, 5, 12, 11, 10],
  [0, 3, 14, 13, 12, 4],
  [2, 8, 17, 16, 7, 1],
  [1, 6, 16, 15, 14, 3]]

def count (c : Cell) := (row c).length
theorem pos : ∀ c, 0 < count c := by decide +kernel
def tip (c : Cell) (i : Fin (count c)) := (row c).get i
def succ (c : Cell) := WheelNeighborhood.next (pos c)

def Step (c : Cell) (x y : Label) :=
  ∃ i : Fin (count c), tip c i = x ∧ tip c (succ c i) = y

def AtCell (c : Cell) (x : Label) := ∃ i, tip c i = x

instance (c : Cell) (x y : Label) : Decidable (Step c x y) := by
  unfold Step
  infer_instance

instance (c : Cell) (x : Label) : Decidable (AtCell c x) := by
  unfold AtCell
  infer_instance

structure Chart (R : Data G) (z : Label → W) : Prop where
  size : ∀ c, G.degree (z (base c)) = count c
  turn : ∀ c i, Corner R (z (base c)) (z (tip c i)) (z (tip c (succ c i)))

variable {z : Label → W} {c : Cell} {i j : Label}
omit [G.LocallyFinite] in
theorem distinct_next (R : Data G) {v a b d : W}
    (h : Corner R v a b) (t : Corner R v a d) : b = d :=
  congrArg (fun e : G.Dart => e.snd) (h.2.2.symm.trans t.2.2)

theorem Chart.adj (h : Chart R z) (m : AtCell c i) : G.Adj (z (base c)) (z i) := by
  obtain ⟨t,rfl⟩ := m
  exact (h.turn c t).1

theorem Chart.corner (h : Chart R z) (m : Step c i j) :
    Corner R (z (base c)) (z i) (z j) := by
  obtain ⟨t,rfl,rfl⟩ := m
  exact h.turn c t

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
