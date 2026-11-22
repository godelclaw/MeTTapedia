import MettapediaFourColor.OddSingleSixPorts
import MettapediaFourColor.OddSingleSixIndices

/-!
# Independent hats and the complete retained tip at every odd width

Alternate actual outer vertices are independent in the supplied disk.
The retained six-valent tip has precisely its two end hats and the extra
outer vertex in the complete induced exterior. These geometric facts
supply the hypotheses of the shared closed-fan repair.
-/
namespace FourColor.OddSingleSixRecognition

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open SingleSixRimStars (A boundary extra)
open OddSingleSixPorts (Exterior keep graph)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private def outerSlot (m : ℕ) (i : Fin (m + 3)) : Fin (2 * m + 6) :=
  ⟨2 * i.val + 1,by omega⟩

private theorem nonconsecutive (m : ℕ) (i j : Fin (m + 3)) :
    outerSlot m i ≠ outerSlot m j + 1 := by
  intro same
  have value := congrArg Fin.val same
  change 2 * i.val + 1 = (2 * j.val + 1 + 1) % (2 * m + 6) at value
  by_cases bounded : 2 * j.val + 1 + 1 < 2 * m + 6
  · rw [Nat.mod_eq_of_lt bounded] at value
    omega
  · have last : 2 * j.val + 1 + 1 = 2 * m + 6 := by omega
    rw [last,Nat.mod_self] at value
    omega

private theorem alternating (m : ℕ) (i j : Fin (m + 3)) :
    ¬ (cycleGraph (2 * m + 6)).Adj (outerSlot m i) (outerSlot m j) := by
  intro edge
  rcases cycleGraph_adj.mp edge with first | second
  · exact nonconsecutive m i j (by simpa only [add_comm] using sub_eq_iff_eq_add.mp first)
  · exact nonconsecutive m j i (by simpa only [add_comm] using sub_eq_iff_eq_add.mp second)

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev ports := OddSingleSixPorts.port rotation d cyclic arity tri five six sphere minimum
local notation "P" => ports rotation d cyclic arity tri five six sphere minimum
local notation "R" => A rotation d (n := 2 * m)
local notation "B" => boundary rotation d cyclic arity tri

def nativePetal (p : Petal (m + 2)) : V := R (OddSingleSixIndices.slot p)

include degrees in
theorem independent (i j : Fin (m + 3)) :
    ¬ (graph (G := G) rotation d (m := m)).Adj
      ((P) (hat (m := m + 2) i)) ((P) (hat (m := m + 2) j)) := by
  intro edge
  change G.Adj ((P) (hat (m := m + 2) i)).val ((P) (hat (m := m + 2) j)).val at edge
  rw [OddSingleSixPorts.hat_value,OddSingleSixPorts.hat_value] at edge
  have observed := (SingleSixOuterDisk.boundary_adj rotation d cyclic arity tri
    five six sphere minimum degrees
    (⟨2 * i.val,by omega⟩ : Fin (2 * m + 5)).succ
    (⟨2 * j.val,by omega⟩ : Fin (2 * m + 5)).succ).mp edge
  exact alternating m i j observed

theorem extra_edge : (graph (G := G) rotation d (m := m)).Adj
    ((P) (tip (m := m + 2)))
    (OddSingleSixPorts.extraVertex rotation d cyclic arity tri five six sphere minimum) := by
  change G.Adj (R 0) (extra rotation d cyclic arity tri)
  have edge := (SingleSixRimStars.turn rotation d cyclic arity tri 0 4).adj
  rwa [FiveRimAnnulus.source] at edge

theorem tip_star (v : Exterior rotation d (m := m))
    (edge : (graph (G := G) rotation d (m := m)).Adj ((P) (tip (m := m + 2))) v) :
    v = (P) (hat (m := m + 2) 0) ∨
      v = (P) (hat (m := m + 2) (Fin.last (m + 2))) ∨
      v = OddSingleSixPorts.extraVertex rotation d cyclic arity tri five six sphere minimum := by
  change G.Adj (R 0) v.val at edge
  rcases SingleSixRimStars.neighbours_six rotation d cyclic arity tri five six v.val edge with
    next | hub | previous | left | middle | right
  · exact (v.property.2 0 next).elim
  · exact (v.property.1 hub).elim
  · let j : Fin (2 * m + 4) := ⟨2 * m + 3,by omega⟩
    have index : (⟨j.val + 1,by omega⟩ : Fin (2 * m + 5)) = -1 := by
      apply Fin.ext
      simp only [j,Fin.val_neg,Fin.val_one,one_ne_zero,ite_false]
      omega
    exact (v.property.2 j (previous.trans (congrArg R index.symm))).elim
  · apply Or.inr ∘ Or.inl
    apply Subtype.ext
    rw [OddSingleSixPorts.hat_value]
    have index : (⟨2 * (Fin.last (m + 2)).val,by omega⟩ : Fin (2 * m + 5)) = -1 := by
      apply Fin.ext
      simp only [Fin.val_last,Fin.val_neg,Fin.val_one,one_ne_zero,ite_false]
      omega
    rw [index]
    exact left
  · exact Or.inr (Or.inr (Subtype.ext middle))
  · exact Or.inl (Subtype.ext (by rw [OddSingleSixPorts.hat_value]; exact right))

end
end FourColor.OddSingleSixRecognition
