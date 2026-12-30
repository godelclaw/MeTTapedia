import MettapediaFourColor.LocalPortSwirlWord

/-!
# Realising the weighted square test on triangles of the graph
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}


def faces : Fin 20 → Pt × Pt × Pt := ![
  (0,1,2), (1,2,7), (6,7,17), (32,46,47), (46,62,63), (61,62,76), (106,121,135),
  (107,121,122), (121,122,137), (121,135,150), (121,136,137), (121,136,150),
  (122,123,137), (136,150,165), (136,151,152), (136,151,165), (151,152,167),
  (151,165,180), (151,166,167), (196,210,225)]

def baseEdge (u v : Pt) : Prop :=
  wire core u v ∨ (u = 0 ∧ Rim v) ∨ (v = 0 ∧ Rim u)

theorem base_edge (e : baseEdge u v) : source.Adj u v := by
  rcases e with h|⟨rfl,k⟩|⟨rfl,k⟩
  · exact (limits.lower h).2.2
  · exact (at_zero _).mpr k
  · exact ((at_zero _).mpr k).symm

theorem base_shift (e : baseEdge u v) : baseEdge (shift u) (shift v) := by
  rcases e with h|⟨rfl,k⟩|⟨rfl,k⟩
  · exact .inl (rotated stable_core h)
  · exact .inr (.inl ⟨rfl,(rim_shift _).mpr k⟩)
  · exact .inr (.inr ⟨rfl,(rim_shift _).mpr k⟩)

def place (x : Mark) : Pt → Pt := shift^[x.2.val]

theorem leg (x : Mark) (e : baseEdge u v) : source.Adj (place x u) (place x v) := by
  apply base_edge
  unfold place
  generalize x.2.val = n
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [Function.iterate_succ']
    exact base_shift ih

set_option maxRecDepth 8192 in
theorem actual : ∀ i, let d := faces i
    baseEdge d.1 d.2.1 ∧ baseEdge d.2.1 d.2.2 ∧ baseEdge d.2.2 d.1 := by
  unfold baseEdge Rim
  decide +kernel

def spot (x : Mark) : Gram.Spot source where
  i := place x (faces x.1).1
  j := place x (faces x.1).2.1
  k := place x (faces x.1).2.2
  ij := leg x (actual x.1).1
  jk := leg x (actual x.1).2.1
  ki := leg x (actual x.1).2.2

def readEdge (t : Time) (i j : Pt) : Trit :=
  if i = 0 then Triad.spoke (word t j)
  else if j = 0 then Triad.spoke (word t i)
  else hue (word t) i j

theorem read_field : field = readEdge := by
  funext t i j
  by_cases a : i = 0 <;> by_cases b : j = 0 <;> simp [field,extend,readEdge,a,b]

set_option maxRecDepth 8192 in
theorem values : ∀ x t, Gram.sample (spot x) (field t) = sign x t := by
  rw [read_field]
  decide +kernel

end
end FourColor.Augment.Local.Port.Vertex.Swirl
