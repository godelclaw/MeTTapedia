import MettapediaFourColor.LocalPortFewContacts

/-!
# One third per incidence of a tight triangle

A high hub of score eight with two high neighbours asks each for
one third. Every payer has a high neighbour that makes no request
and a five that pays a fee. At score nine this allows only one
request. All sums below are in thirds.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

open CurvatureSixStarSupply
variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def asks (x : V) := score G x = 8 ∧ 2 ≤ contacts G x

def exposed (x : V) := score G x = 8 ∧ contacts G x ≤ 1

def debit (y : V) := ((high G).filter fun x => G.Adj x y ∧ asks G x).card

def credit (x : V) := if asks G x then contacts G x else 0

def extra (y : V) := 12 ≤ score G y ∧ score G y ≤ 13 ∧ 0 < debit G y

theorem transfer_sum : (∑ y ∈ high G, debit G y) = ∑ x ∈ high G, credit G x := by
  simp only [debit,credit,contacts,Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : asks G x
  · simp [a,adj_comm]
  simp [a]

theorem contact_bound (y : V) : contacts G y ≤ other G y := by
  rw [row]
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨hi,e⟩ := Finset.mem_filter.mp hx
  have big : 7 ≤ G.degree x := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,by omega⟩

theorem debit_bound {y z p : V}
    (yz : G.Adj y z) (highZ : 7 ≤ G.degree z) (no : ¬ asks G z)
    (yp : G.Adj y p) (pay : 1 ≤ fee G y p) :
    debit G y < contacts G y ∧ 2 * contacts G y + 1 ≤ score G y := by
  have subset : ((high G).filter fun x => G.Adj x y ∧ asks G x) ⊆
      ((high G).filter fun x => G.Adj x y) := by
    intro x hx
    obtain ⟨h,e,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h,e⟩
  have strict : debit G y < contacts G y := by
    apply Finset.card_lt_card
    refine ⟨subset,fun sub => no ?_⟩
    exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,highZ⟩,yz.symm⟩))).2.2
  have le : fee G y p ≤ ∑ v ∈ G.neighborFinset y, fee G y v :=
    Finset.single_le_sum (f := fee G y) (fun _ _ => Nat.zero_le _)
      ((G.mem_neighborFinset _ _).mpr yp)
  exact ⟨strict,Nat.add_le_add (Nat.mul_le_mul_left 2 (contact_bound G y)) (pay.trans le)⟩

theorem local_balance (y : V)
    (floor : 8 ≤ score G y)
    (fees : 0 < debit G y → 9 ≤ score G y ∧ debit G y < contacts G y ∧
      2 * contacts G y + 1 ≤ score G y)
    (few : score G y ≤ 9 → contacts G y ≤ 2) :
    26 + debit G y ≤ 3 * score G y + credit G y + 2 * (if exposed G y then 1 else 0) := by
  unfold credit exposed asks
  split_ifs <;> omega

theorem count_shares
    (total : (∑ y ∈ high G, score G y) + 24 ≤ 12 * highCount G)
    (floor : ∀ y ∈ high G, 8 ≤ score G y)
    (fees : ∀ y ∈ high G, 0 < debit G y → 9 ≤ score G y ∧ debit G y < contacts G y ∧
      2 * contacts G y + 1 ≤ score G y)
    (few : ∀ y ∈ high G, score G y ≤ 9 → contacts G y ≤ 2) :
    72 ≤ 10 * (selected G).card + 2 * ((high G).filter (fun y => exposed G y)).card +
      4 * ((high G).filter (fun y => extra G y)).card ∧
    72 ≤ 10 * highCount G + 2 * ((high G).filter (fun y => exposed G y)).card := by
  have bound (y : V) (hy : y ∈ high G) := local_balance G y (floor y hy) (fees y hy) (few y hy)
  have lower := Finset.sum_le_sum bound
  have upper : (∑ y ∈ high G, (36 + debit G y)) ≤
      ∑ y ∈ high G, (3 * score G y + credit G y + 2 * (if exposed G y then 1 else 0) +
        10 * (if score G y ≤ 11 then 1 else 0) + 4 * (if extra G y then 1 else 0)) := by
    refine Finset.sum_le_sum fun y hy => ?_
    have h := bound y hy
    specialize fees y hy
    unfold extra
    split_ifs at h ⊢ <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,
    ← Finset.card_filter,transfer_sum] at lower upper
  unfold highCount at *
  unfold selected
  constructor <;> omega

end
end FourColor.Augment.Local.Port.Wheel.Budget
