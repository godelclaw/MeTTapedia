import MettapediaFourColor.FiveRimOuterGeometry
import MettapediaFourColor.OddSingleSixModel
import MettapediaFourColor.ClosedFanRetainedHatQuotient

/-!
# Actual retained-hat ports at every odd all-five wheel width

The complete exterior retains one rim tip and the entire outer circuit.
Only the first alternating hats are selected. The final hat and its
closing edge remain, preserving a genuine exterior colouring. The tip's
complete exterior star has exactly the two end hats.
-/
namespace FourColor.OddFivePorts

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open OddSingleSixPorts (keep Exterior graph)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private def outerSlot (m : ℕ) (i : Fin (m + 2)) : Fin (2 * m + 5) :=
  ⟨2 * i.val,by omega⟩

private theorem nonconsecutive (m : ℕ) (i j : Fin (m + 2)) :
    outerSlot m i ≠ outerSlot m j + 1 := by
  intro same
  have value := congrArg Fin.val same
  change 2 * i.val = (2 * j.val + 1) % (2 * m + 5) at value
  rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)] at value
  omega

private theorem alternating (m : ℕ) (i j : Fin (m + 2)) :
    ¬ (cycleGraph (2 * m + 5)).Adj (outerSlot m i) (outerSlot m j) := by
  intro edge
  rcases cycleGraph_adj.mp edge with first | second
  · exact nonconsecutive m i j (by simpa only [add_comm] using sub_eq_iff_eq_add.mp first)
  · exact nonconsecutive m j i (by simpa only [add_comm] using sub_eq_iff_eq_add.mp second)

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5),
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => PuncturedStarReturns.rim rotation d (n := 2 * m)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri

include five sphere minimum in
theorem outer_kept (i : Fin (2 * m + 5)) : B i ∈ keep rotation d (m := m) :=
  ⟨FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i,
    fun j => FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri five sphere minimum
      i ⟨j.val + 1,by omega⟩⟩

def port : Fin (2 * m + 6) → Exterior rotation d (m := m) :=
  Fin.cases ⟨R 0,OddSingleSixPorts.tip_kept rotation d cyclic arity⟩
    (fun i => ⟨B i,outer_kept rotation d cyclic arity tri five sphere minimum i⟩)

local notation "P" => port rotation d cyclic arity tri five sphere minimum

theorem tip_value : ((P) (tip (m := m + 2))).val = R 0 := rfl

theorem hat_value (i : Fin (m + 3)) :
    ((P) (hat (m := m + 2) i)).val = B ⟨2 * i.val,by omega⟩ := by
  have same : hat (m := m + 2) i = (⟨2 * i.val,by omega⟩ : Fin (2 * m + 5)).succ :=
    Fin.ext rfl
  rw [same]
  rfl

theorem free_value (i : Fin (m + 2)) :
    ((P) (free (m := m + 2) i)).val = B ⟨2 * i.val + 1,by omega⟩ := by
  have same : free (m := m + 2) i = (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 5)).succ :=
    Fin.ext rfl
  rw [same]
  rfl

include degrees in
theorem injective : Function.Injective (P) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro _; rfl
    · intro same
      exact (FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri five sphere minimum
        b 0 (congrArg Subtype.val same).symm).elim
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro same
      exact (FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri five sphere minimum
        a 0 (congrArg Subtype.val same)).elim
    · intro same
      exact congrArg Fin.succ (FiveRimAnnulus.boundary_injective rotation d cyclic arity tri
        five sphere minimum degrees (congrArg Subtype.val same))

include degrees in
theorem independent (i j : Fin (m + 2)) :
    ¬ (graph (G := G) rotation d (m := m)).Adj
      ((P) (hat (m := m + 2) i.castSucc)) ((P) (hat (m := m + 2) j.castSucc)) := by
  intro edge
  change G.Adj ((P) (hat (m := m + 2) i.castSucc)).val
    ((P) (hat (m := m + 2) j.castSucc)).val at edge
  rw [hat_value,hat_value] at edge
  exact alternating m i j ((FiveRimOuterGeometry.boundary_adj rotation d cyclic arity tri
    five sphere minimum degrees _ _).mp edge)

theorem tip_edge : (graph (G := G) rotation d (m := m)).Adj
    ((P) (tip (m := m + 2))) ((P) (hat (m := m + 2) (Fin.last (m + 2)))) := by
  change G.Adj (R 0) ((P) (hat (m := m + 2) (Fin.last (m + 2)))).val
  rw [hat_value]
  have index : (⟨2 * (Fin.last (m + 2)).val,by omega⟩ : Fin (2 * m + 5)) = -1 := by
    apply Fin.ext
    simp only [Fin.val_last,Fin.val_neg,Fin.val_one,one_ne_zero,ite_false]
    omega
  rw [index]
  simpa only [zero_sub] using (FiveRimAnnulus.inner_corner rotation d cyclic arity tri five 0).1

theorem last_edge : (graph (G := G) rotation d (m := m)).Adj
    ((P) (free (m := m + 2) (Fin.last (m + 1))))
    ((P) (hat (m := m + 2) (Fin.last (m + 2)))) := by
  change G.Adj ((P) (free (m := m + 2) (Fin.last (m + 1)))).val
    ((P) (hat (m := m + 2) (Fin.last (m + 2)))).val
  rw [free_value,hat_value]
  have edge := (FiveRimAnnulus.outer_first rotation d cyclic arity tri five
    (⟨2 * m + 3,by omega⟩ : Fin (2 * m + 5))).1
  have index : (⟨2 * m + 3,by omega⟩ : Fin (2 * m + 5)) + 1 =
      ⟨2 * m + 4,by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_one]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [index] at edge
  exact edge

theorem tip_star (v : Exterior rotation d (m := m))
    (edge : (graph (G := G) rotation d (m := m)).Adj ((P) (tip (m := m + 2))) v) :
    v = (P) (hat (m := m + 2) 0) ∨
      v = (P) (hat (m := m + 2) (Fin.last (m + 2))) := by
  change G.Adj (R 0) v.val at edge
  rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five 0 v.val edge with
    next | hub | previous | left | right
  · exact (v.property.2 0 next).elim
  · exact (v.property.1 hub).elim
  · let j : Fin (2 * m + 4) := ⟨2 * m + 3,by omega⟩
    have index : (⟨j.val + 1,by omega⟩ : Fin (2 * m + 5)) = -1 := by
      apply Fin.ext
      simp only [j,Fin.val_neg,Fin.val_one,one_ne_zero,ite_false]
      omega
    exact (v.property.2 j (previous.trans (congrArg R index.symm))).elim
  · apply Or.inr
    apply Subtype.ext
    rw [hat_value]
    have index : (⟨2 * (Fin.last (m + 2)).val,by omega⟩ : Fin (2 * m + 5)) = -1 := by
      apply Fin.ext
      simp only [Fin.val_last,Fin.val_neg,Fin.val_one,one_ne_zero,ite_false]
      omega
    rw [index]
    exact left
  · exact Or.inl (Subtype.ext (by rw [hat_value]; exact right))

end
end FourColor.OddFivePorts
