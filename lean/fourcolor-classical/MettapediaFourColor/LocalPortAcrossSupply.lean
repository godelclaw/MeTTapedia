import MettapediaFourColor.LocalPortFlankedRule
import MettapediaFourColor.LocalPortOpenFork
import MettapediaFourColor.LocalPortArcRun
import MettapediaFourColor.LocalPortTileExclusion

/-!
# Geometric supply across the unpaid sixes

At an arbitrary high hub, the number of distinct destinations covers
degree minus score, plus all direct high contacts and all double
demands. On long rims with zero fees, either the matched wheel
reconstructs or every non-five yields a distinct destination.
-/

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance acrossRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance acrossRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance acrossRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance acrossRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)

open CurvatureSixStarSupply

theorem destination_count {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    (hi : 7 ≤ (G).degree d.fst) :
    let p := Tile.degrees (n := n) R d
    let w := fun i : Index n => Budget.fee G d.fst (petal R d i)
    (∑ i, Tile.gate p w i) = (Budget.destinations G d.fst).card := by
  apply Budget.count_destinations
    (Native.geometry (original A small pt) (native A small pt)) d deg hi
  intro x h
  exact second_high_six A small pt h.six h.edge.symm fun _ a b => (h.sides _ a b).1

theorem destination_bound {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    (hi : 7 ≤ (G).degree d.fst) :
    let p := Tile.degrees (n := n) R d
    let w := fun i : Index n => Budget.fee G d.fst (petal R d i)
    (G).degree d.fst + Budget.contacts G d.fst + (∑ i, Tile.double p w i) ≤
      Budget.score G d.fst + (Budget.destinations G d.fst).card := by
  let p := Tile.degrees (n := n) R d
  let w := fun i : Index n => Budget.fee G d.fst (petal R d i)
  have geo := Native.geometry (original A small pt) (native A small pt)
  have need : Tile.Middle G d.fst := fun x f e => second_high A small pt f e
  obtain ⟨b,e⟩ := Tile.read geo d deg hi need
  have count : (∑ i, Tile.hot p i) = Budget.contacts G d.fst := by
    let f := fun v => if 7 ≤ (G).degree v then 1 else 0
    change (∑ i : Index n, f (petal R d i)) = _
    rw [Tile.sum_spokes geo d deg f]
    unfold f Budget.contacts
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [high,and_comm,adj_comm]
  have h := Tile.openings b
  rw [count,e,destination_count A small pt d deg hi] at h
  rw [deg]
  exact h

theorem no_fee_destinations {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    (hi : 7 ≤ (G).degree d.fst)
    (free : Budget.score G d.fst = 2 * Budget.other G d.fst)
    (long : 3 * Budget.other G d.fst ≤ (G).degree d.fst + 2) :
    (Budget.destinations G d.fst).card = Budget.other G d.fst ∧
    ∀ x, (G).Adj d.fst x → (G).degree x ≠ 5 → Budget.Clear G d.fst x := by
  let p := Tile.degrees (n := n) R d
  let w := fun i : Index n => Budget.fee G d.fst (petal R d i)
  have geo := Native.geometry (original A small pt) (native A small pt)
  have need : Tile.Middle G d.fst := fun x f e => second_high A small pt f e
  obtain ⟨b,e⟩ := Tile.read geo d deg hi need
  have count : (∑ i, Tile.c p i) = Budget.other G d.fst := by
    let f := fun v => if (G).degree v = 5 then 0 else 1
    change (∑ i : Index n, f (petal R d i)) = _
    rw [Tile.sum_spokes geo d deg f,Budget.row,Finset.card_filter]
    simp only [f,ite_not]
  rw [count,free] at e
  have fees (i : Index n) : w i = 0 := by
    have le : w i ≤ ∑ j, w j :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have no : (∑ j, w j) = 0 := Nat.add_left_cancel (e.trans (Nat.add_zero _).symm)
    exact Nat.eq_zero_of_le_zero (le.trans no.le)
  rw [deg] at long
  rcases Tile.fork b fees (by rw [count]; exact long) with all|⟨used,paired⟩
  · constructor
    · rw [← destination_count A small pt d deg hi,← count]
      exact Finset.sum_congr rfl fun i _ => all i
    intro x adj ne
    obtain ⟨i,h⟩ := WheelNeighborhood.covers R d geo.cyclic deg adj
    subst x
    exact (Budget.clear_iff geo d deg i).mpr ((all i).trans (ite_eq_right ne))
  exact False.elim (exclude A small pt d deg _ paired (Tile.disjoint b) used)

end
end FourColor.Augment.Local.Port.Wheel
