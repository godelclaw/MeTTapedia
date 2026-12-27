import MettapediaFourColor.StraightPoleArcFinish
import MettapediaFourColor.LocalPortArcRule

/-!
# A repair with one retained petal from the exposed exterior
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port Port.Wheel Port.Dual RimWord Fin.NatCast
variable {n s : ℕ} (O : Layout n (s + 2)) (span : Arc.Span O)
  (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (run : ∀ i : Index n, i ≠ Arc.last n →
    G.degree (petal R d (-i)) = O.width i + 4)

local notation "Y" => petal R d (-Arc.last n)

def Divided (O : Layout n (s + 2)) (geo : WheelGeometricDomain.Data R)
    (d : G.Dart) (degree : G.degree d.fst = n + 5) :=
  ∀ {k : ℕ} [NeZero k] {L : Layout n k} (a : Arc.Align O L)
    (prof : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4),
    Divides (Arc.graph G d.fst (petal R d (-Arc.last n)))
      (Arc.shrink (s := s) (petal R d (-Arc.last n)) (L.z geo d degree prof a.order))

include span run in
theorem exposed_route (divide : Divided O geo d degree)
    (win : ∀ w, RimWord.Proper w → Reaches (Arc.Ready O) w)
    {field : W → Ink} (ok : Vertex.Proper (Arc.graph G d.fst Y) field) :
    ∃ q, Vertex.Route (Arc.graph G d.fst Y) field q ∧ Vertex.Proper G q := by
  let u := fun i : Index n => G.degree (petal R d (-i)) - 4
  have low (i : Index n) : 5 ≤ G.degree (petal R d (-i)) := geo.minimum_degree _
  have pos (i) : 0 < u i := by
    have := low i
    unfold u
    omega
  have same (i) (hi : i ≠ Arc.last n) : u i = O.width i := by
    unfold u
    rw [run i hi,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := Arc.fit O span u pos same
  have prof (i : Index n) : G.degree (petal R d (-i)) = L.width i + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm
  exact finish_arc a geo d degree prof (divide a prof) win ok

end
end FourColor.Augment.Local.Straight.Surround
