import MettapediaFourColor.TwoTipFourPartition
import MettapediaFourColor.PairedArcGeometry

/-!
# Complete recognition of the actual two-tip paired wheel

The two actual paths share one hub and the entire induced exterior.
Complete source stars supply every attachment and every edge of the
model. Repeated outer labels are permitted. The resulting whole-graph
isomorphism is independent of colouring, attachment independence and
the geometry of any later quotient.
-/
namespace FourColor.TwoTipFourModel

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open TwoTipFourPorts (Exterior slot tip)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private theorem leftStop (k : ℕ) (bound : k ≤ 4) : 0 + 2 * k + 1 ≤ 5 + 5 := by omega
private theorem rightStop (k : ℕ) (bound : k ≤ 4) : 2 * k + 1 + 2 * (4 - k) + 1 ≤ 5 + 5 := by omega

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (k : ℕ) (bound : k ≤ 4)
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 10)
  (tri : Triangular rotation)
  (lower : ∀ i : Fin 10, 5 ≤ G.degree (PuncturedStarReturns.rim rotation d i))
  (chordless : ∀ i j : Fin 10,
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)

abbrev leftTip := TwoTipFourPorts.first rotation d k bound cyclic arity
abbrev rightTip := TwoTipFourPorts.second rotation d k bound cyclic arity
abbrev leftHat := TwoTipFourPorts.hatA rotation d k bound cyclic arity tri lower chordless
abbrev leftFree := TwoTipFourPorts.freeA rotation d k bound cyclic arity tri lower chordless
abbrev rightHat := TwoTipFourPorts.hatB rotation d k bound cyclic arity tri lower chordless
abbrev rightFree := TwoTipFourPorts.freeB rotation d k bound cyclic arity tri lower chordless

local notation "R" => PuncturedStarReturns.rim rotation d (n := 5)
local notation "B" => MixedRimStars.boundary rotation d cyclic arity tri
local notation "a" => leftTip rotation d k bound cyclic arity
local notation "b" => rightTip rotation d k bound cyclic arity
local notation "ha" => leftHat rotation d k bound cyclic arity tri lower chordless
local notation "fa" => leftFree rotation d k bound cyclic arity tri lower chordless
local notation "hb" => rightHat rotation d k bound cyclic arity tri lower chordless
local notation "fb" => rightFree rotation d k bound cyclic arity tri lower chordless

private theorem index_left (p : Petal k) :
    PairedArcGeometry.index 0 (leftStop k bound) p = TwoTipFourIndices.first k bound p := by
  apply Fin.ext
  simp only [PairedArcGeometry.index,TwoTipFourIndices.first,Fin.val_mk,Nat.zero_add]

private theorem index_right (p : Petal (4 - k)) :
    PairedArcGeometry.index (2 * k + 1) (rightStop k bound) p =
      TwoTipFourIndices.second k bound p := by
  apply Fin.ext
  simp only [PairedArcGeometry.index,TwoTipFourIndices.second,Fin.val_mk]
  omega

private theorem left_hat_value (positive : 0 < k) (i : Fin (k + 1)) :
    (ha i).val = PairedArcGeometry.hat rotation d cyclic arity tri 0 (leftStop k bound) i := by
  simpa only [PairedArcGeometry.hat,PairedArcGeometry.hatIndex,Nat.zero_add] using
    TwoTipFourPorts.hatA_value rotation d k bound cyclic arity tri lower chordless positive i

private theorem left_free_value (i : Fin k) :
    (fa i).val = PairedArcGeometry.free rotation d cyclic arity tri 0 (leftStop k bound) i := by
  simpa only [PairedArcGeometry.free,PairedArcGeometry.freeIndex,Nat.zero_add] using
    TwoTipFourPorts.freeA_value rotation d k bound cyclic arity tri lower chordless i

private theorem right_hat_value (positive : k < 4) (i : Fin (4 - k + 1)) :
    (hb i).val = PairedArcGeometry.hat rotation d cyclic arity tri (2 * k + 1)
      (rightStop k bound) i := by
  simpa only [PairedArcGeometry.hat,PairedArcGeometry.hatIndex] using
    TwoTipFourPorts.hatB_value rotation d k bound cyclic arity tri lower chordless positive i

private theorem right_free_value (i : Fin (4 - k)) :
    (fb i).val = PairedArcGeometry.free rotation d cyclic arity tri (2 * k + 1)
      (rightStop k bound) i := by
  rw [TwoTipFourPorts.freeB_value]
  apply congrArg B
  apply Fin.ext
  simp only [PairedArcGeometry.freeIndex,Fin.val_mk]
  omega

private theorem left_initial : Subtype.val a = PairedArcGeometry.initial rotation d 0
    (leftStop k bound) := rfl

private theorem right_initial : Subtype.val b = PairedArcGeometry.initial rotation d (2 * k + 1)
    (rightStop k bound) := rfl

private theorem left_terminal : Subtype.val b = PairedArcGeometry.terminal rotation d 0
    (leftStop k bound) := by
  apply congrArg R
  apply Fin.ext
  simp only [TwoTipFourIndices.tip,PairedArcGeometry.terminalIndex,Fin.val_mk,Nat.zero_add]
  rw [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 10)]

private theorem right_terminal : Subtype.val a = PairedArcGeometry.terminal rotation d (2 * k + 1)
    (rightStop k bound) := by
  have finish : 2 * k + 1 + 2 * (4 - k) + 1 = 10 := by omega
  apply congrArg R
  apply Fin.ext
  simp only [PairedArcGeometry.terminalIndex,Fin.val_mk,Fin.val_zero,finish,Nat.mod_self]

variable (five : ∀ p : TwoTipFourPorts.Petals k,
  G.degree (PuncturedStarReturns.rim rotation d (TwoTipFourIndices.slot k bound p)) = 5)

include five in
theorem petal_left (p : Petal k) (v : Exterior rotation d k bound) :
    G.Adj (R (slot k bound (.inl p))) v.val ↔ v ∈ attachments b a ha fa p := by
  have positive : 0 < k := by have := p.1.isLt; omega
  have degrees (q : Petal k) :
      G.degree (R (PairedArcGeometry.index 0 (leftStop k bound) q)) = 5 := by
    rw [index_left k bound q]
    exact five (.inl q)
  have outside (q : Petal k) : v.val ≠ R (PairedArcGeometry.index 0 (leftStop k bound) q) := by
    rw [index_left k bound q]
    exact v.property.2 (.inl q)
  have exactStar := PairedArcGeometry.attachments_iff rotation d cyclic arity tri 0
    (leftStop k bound) degrees p v.val v.property.1 outside
  rw [index_left k bound p] at exactStar
  rcases p with ⟨i,c⟩
  cases c
  all_goals
    simpa only [attachments,Set.mem_ofPred_eq,Subtype.ext_iff,TwoTipFourPorts.slot,
      TwoTipFourIndices.slot,Sum.elim_inl,Sum.elim_inr,
      left_hat_value rotation d k bound cyclic arity tri lower chordless positive,
      left_free_value rotation d k bound cyclic arity tri lower chordless,
      left_initial rotation d k bound cyclic arity,left_terminal rotation d k bound cyclic arity]
      using exactStar

include five in
theorem petal_right (p : Petal (4 - k)) (v : Exterior rotation d k bound) :
    G.Adj (R (slot k bound (.inr p))) v.val ↔ v ∈ attachments a b hb fb p := by
  have positive : k < 4 := by have := p.1.isLt; omega
  have degrees (q : Petal (4 - k)) :
      G.degree (R (PairedArcGeometry.index (2 * k + 1) (rightStop k bound) q)) = 5 := by
    rw [index_right k bound q]
    exact five (.inr q)
  have outside (q : Petal (4 - k)) :
      v.val ≠ R (PairedArcGeometry.index (2 * k + 1) (rightStop k bound) q) := by
    rw [index_right k bound q]
    exact v.property.2 (.inr q)
  have exactStar := PairedArcGeometry.attachments_iff rotation d cyclic arity tri (2 * k + 1)
    (rightStop k bound) degrees p v.val v.property.1 outside
  rw [index_right k bound p] at exactStar
  rcases p with ⟨i,c⟩
  cases c
  all_goals
    simpa only [attachments,Set.mem_ofPred_eq,Subtype.ext_iff,TwoTipFourPorts.slot,
      TwoTipFourIndices.slot,Sum.elim_inl,Sum.elim_inr,
      right_hat_value rotation d k bound cyclic arity tri lower chordless positive,
      right_free_value rotation d k bound cyclic arity tri lower chordless,
      right_initial rotation d k bound cyclic arity,right_terminal rotation d k bound cyclic arity]
      using exactStar

include cyclic arity tri chordless in
private theorem rim_adj (i j : Fin 10) : G.Adj (R i) (R j) ↔ (cycleGraph 10).Adj i j := by
  constructor
  · intro edge
    rcases chordless i j edge with previous | next
    · exact cycleGraph_adj.mpr (Or.inl (by rw [previous]; ring))
    · exact cycleGraph_adj.mpr (Or.inr (by rw [next]; ring))
  · intro edge
    rcases cycleGraph_adj.mp edge with previous | next
    · have same : i = j + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp previous
      rw [same]
      exact (Corner.rotate rotation tri
        (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity j)).1.symm
    · have same : j = i + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp next
      rw [same]
      exact (Corner.rotate rotation tri
        (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity i)).1

abbrev Model := TwoTipPairedFan.graph (TwoTipFourPorts.graph (G := G) rotation d k bound)
  b a ha fa hb fb

def iso : Model rotation d k bound cyclic arity tri lower chordless ≃g G where
  toEquiv := TwoTipFourPartition.equiv rotation d k bound cyclic arity
  map_rel_iff' := by
    have active (p q : TwoTipFourPorts.Petals k) :
        G.Adj (R (slot k bound p)) (R (slot k bound q)) ↔
          match p,q with
          | .inl p,.inl q => row p q
          | .inr p,.inr q => row p q
          | _,_ => False :=
      (rim_adj rotation d cyclic arity tri chordless _ _).trans
        (TwoTipFourIndices.slot_row k bound p q)
    rintro (u | (_ | (p | p))) (v | (_ | (q | q)))
    · rfl
    · exact (G.adj_comm u.val d.fst).trans
        ((TwoTipFourPartition.hub_exterior rotation d k bound cyclic arity u).trans or_comm)
    · exact (G.adj_comm u.val _).trans
        (petal_left rotation d k bound cyclic arity tri lower chordless five q u)
    · exact (G.adj_comm u.val _).trans
        (petal_right rotation d k bound cyclic arity tri lower chordless five q u)
    · exact (TwoTipFourPartition.hub_exterior rotation d k bound cyclic arity v).trans or_comm
    · exact iff_false_intro (G.loopless.irrefl _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _)
    · exact petal_left rotation d k bound cyclic arity tri lower chordless five p v
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _).symm
    · exact active (.inl p) (.inl q)
    · exact active (.inl p) (.inr q)
    · exact petal_right rotation d k bound cyclic arity tri lower chordless five p v
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _).symm
    · exact active (.inr p) (.inl q)
    · exact active (.inr p) (.inr q)

end
end FourColor.TwoTipFourModel
