import MettapediaFourColor.StraightIsolatedTransfer

/-!
# A closed walk must return to the same charged view
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace Transfer

def digit (a : ℕ) := if a = 5 then 0 else 1

def tag (x : View) := 4 * digit x.c + 2 * digit x.size + digit x.a


/-- Only the three nearby degrees and the mode are passed between
steps. A potential may redistribute cost between neighbouring steps. -/
structure Machine where
  mode : View → ℕ
  height : View → ℤ
  width : ℕ → ℕ
  links : ℕ → ℕ → List (List (ℕ × ℕ))

namespace Machine
variable (M : Machine)

def cost (x y : View) := (View.bill x y + 12 + M.height x - M.height y).toNat

def permits (x y : View) : Bool :=
  match (M.links (tag x) (tag y))[M.mode y]? with
  | Option.none => false
  | Option.some es => es.any fun e => e.1 == M.mode x && decide (M.cost x y ≤ e.2)

def Supports (x y : View) : Prop :=
  M.mode x < M.width (tag x) ∧ M.permits x y = true

def pass (r : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => pin start
  | i+1 => action (pass r start i) (M.links (r i) (r (i+1)))

def closes (r : ℕ → ℕ) (d : ℕ) : Bool :=
  (List.range (M.width (r 0))).all fun j =>
    slot (M.pass r j d) j ≤ 1 + d * 48 - 216

theorem advance (x y : View) (e : M.permits x y) (a p : ℕ)
    (lo : min 1023 (1 + a) ≤ slot p (M.mode x)) :
    min 1023 (1 + (a + M.cost x y)) ≤
      slot (action p (M.links (tag x) (tag y))) (M.mode y) := by
  unfold permits at e
  split at e
  · contradiction
  next row eq =>
    obtain ⟨⟨j,c⟩,h,b⟩ := List.any_eq_true.mp e
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b
    obtain ⟨rfl,z⟩ := b
    rw [read_row p eq]
    exact le_trans (by gcongr) (take_edge h lo)

variable (r : ℕ → ℕ) (u : ℕ → View)
    (support : ∀ i, M.Supports (u i) (u (i + 1)))
    (pat : ∀ i, tag (u i) = r i)

include support pat

theorem reached (k : ℕ) :
    min 1023 (1 + ∑ i ∈ Finset.range k, M.cost (u i) (u (i+1))) ≤
      slot (M.pass r (M.mode (u 0)) k) (M.mode (u k)) := by
  induction k with
  | zero => simp [pass,slot_pin]
  | succ k ih =>
    rw [Finset.sum_range_succ,pass,← pat k,← pat (k+1)]
    exact M.advance _ _ (support k).2 _ _ ih

theorem circuit (d : ℕ) (lo : 7 ≤ d) (hi : d ≤ 12)
    (back : u d = u 0) (ok : M.closes r d) :
    (∑ i ∈ Finset.range d, View.bill (u i) (u (i+1))) + 216 ≤ 36 * d := by
  have v := M.reached r u support pat d
  have j := (support 0).1
  rw [pat] at j
  have b := of_decide_eq_true (List.all_eq_true.mp ok (M.mode (u 0)) (List.mem_range.mpr j))
  rw [back] at v
  have z : (∑ i ∈ Finset.range d, M.cost (u i) (u (i+1))) + 216 ≤ d * 48 := by omega
  have each (i : ℕ) : View.bill (u i) (u (i+1)) + 12 -
      (M.height (u (i+1)) - M.height (u i)) ≤ (M.cost (u i) (u (i+1)) : ℤ) := by
    unfold cost
    omega
  have t := Finset.sum_le_sum (s := Finset.range d) (fun i _ => each i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_range_sub
    (fun j => M.height (u j)),back] at t
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Nat.cast_sum] at t
  omega

end Machine
end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
