import MettapediaFourColor.StraightIsolatedMachines

/-!
# An odd circuit loses at least three units

The seven-mode account for an all-six rim needs no fixed length.
In modes 0, 4, 5 and 6 one of two alternating potentials
changes by three units on an odd return. In the remaining modes
every three steps cost at least one unit in aggregate on a circuit.
The inequalities use doubled units to avoid division.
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
open Fin.NatCast

namespace Alternating

def price (i : ℕ) : ℤ := [4,7,6,6,3,0,6][i]?.getD 0

def phase (a b : Bool) (i : ℕ) : ℤ :=
  let v : List ℤ := match a, b with
    | false, false => [0,3,2,2,3,3,3]
    | false, true  => [3,2,3,3,3,3,0]
    | true, false  => [0,0,1,1,0,3,0]
    | true, true   => [0,1,0,0,3,0,0]
  v[i]?.getD 0

def third (i : ℕ) : ℤ := if i = 1 then 1 else if i = 2 then 2 else 0
abbrev inner (i : ℕ) := 1 ≤ i ∧ i ≤ 3

private theorem split :
    ∀ i : Fin 7, ¬ inner i.val → ∃ a b : Bool, phase a (!b) i.val = phase a b i.val + 3 := by
  decide +kernel

abbrev fits (i j c : ℕ) :=
  (∀ a b : Bool, (c:ℤ) + 2 * price i + 2 * phase a (!b) j ≤
    18 + 2 * price j + 2 * phase a b i) ∧
  (inner i → inner j → 3 * (((c:ℤ) + 1) / 2 + price i) + 1 + third j ≤
    3 * (9 + price j) + third i)

private theorem local_check :
    ∀ j : Fin 7, ((sevenSteps 7 7)[j.val]?.getD []).all
      (fun e => decide (fits e.1 j.val e.2)) = true := by
  decide +kernel

def height (x : View) := seven.height x + 2 * price (seven.mode x)
def watch (a b : Bool) (x : View) := height x - 2 * phase a b (seven.mode x)
def drift (x : View) := -third (seven.mode x)

/-- Round each charge *up* before summing. The step bounds are even. -/
def half (x y : View) := (View.bill x y - (height y - height x) + 1) / 2

theorem step {x y : View} (hx : single x) (hy : single y)
    (link : seven.Supports x y) (small : seven.mode y < 7) :
    (∀ a b, View.bill x y - (watch a (!b) y - watch a b x) ≤ 6) ∧
    (inner (seven.mode x) → inner (seven.mode y) →
      3 * half x y - (drift y - drift x) ≤ 8) := by
  have t := link.2
  unfold Machine.permits at t
  rw [hx, hy] at t
  split at t
  · contradiction
  next row eq =>
    obtain ⟨⟨i,c⟩,h,b⟩ := List.any_eq_true.mp t
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b
    obtain ⟨rfl,z⟩ := b
    have chk := local_check ⟨_,small⟩
    change ((seven.links 7 7)[seven.mode y]?.getD []).all _ = true at chk
    rw [eq] at chk
    have hit : fits (seven.mode x) (seven.mode y) c :=
      of_decide_eq_true (List.all_eq_true.mp chk _ h)
    unfold Machine.cost at z
    constructor
    · intro a p
      have := hit.1 a p
      unfold watch height
      omega
    · intro x' y'
      have := hit.2 x' y'
      unfold drift half height
      omega

def tick (p : Bool) (k : ℕ) := if k % 2 = 0 then p else !p

theorem next (p : Bool) (k : ℕ) : tick p (k + 1) = !tick p k := by
  unfold tick
  split_ifs <;> first | omega | simp

variable {n : ℕ}

/-- The bound on a closed walk is strict at every odd length from seven on.
An odd return interchanges the two phases at the chosen starting mode. -/
theorem circuit (u : Index n → View)
    (link : ∀ i, seven.Supports (u i) (u (i + 1)))
    (tagged : ∀ i, single (u i))
    (large : 7 ≤ n + 5) (odd : (n + 5) % 2 = 1) :
    (∑ i, View.bill (u i) (u (i + 1))) + 6 ≤ 6 * ((n:ℤ) + 5) := by
  have sm (i) : seven.mode (u i) < 7 := by
    have := (link i).1
    rw [tagged i] at this
    exact this
  have every (i) := step (tagged i) (tagged _) (link i) (sm _)
  by_cases light : ∀ i, inner (seven.mode (u i))
  · have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (every i).2 (light i) (light _))
    have unchanged := Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun j => drift (u j))
    simp only [Equiv.coe_addRight] at unchanged
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,unchanged,← Finset.mul_sum] at t
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    have up (i : Index n) : View.bill (u i) (u (i+1)) -
        (height (u (i+1)) - height (u i)) ≤ 2 * half (u i) (u (i+1)) := by
      unfold half
      omega
    have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => up i)
    have he := Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun j => height (u j))
    simp only [Equiv.coe_addRight] at he
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,he,← Finset.mul_sum] at r
    omega
  push Not at light
  obtain ⟨k, bad⟩ := light
  obtain ⟨a,p,hit⟩ := split ⟨_,sm k⟩ bad
  let v : ℕ → View := fun j => u (k + j)
  let score : ℕ → ℤ := fun j => watch a (tick p j) (v j)
  have each (j : ℕ) :
      View.bill (v j) (v (j + 1)) - (score (j+1) - score j) ≤ 6 := by
    simp only [score,next,v,Nat.cast_add_one,← add_assoc]
    exact (every _).1 a _
  have debt : score (n + 5) = score 0 - 6 := by
    have ret : v (n + 5) = u k := by simp [v]
    have start : v 0 = u k := by simp [v]
    simp only [score,ret,start,tick,odd,show (0:ℕ) % 2 = 0 from rfl,one_ne_zero,
      ↓reduceIte,watch]
    change phase a (!p) (seven.mode (u k)) = phase a p (seven.mode (u k)) + 3 at hit
    omega
  have t := Finset.sum_le_sum (s := Finset.range (n+5)) (fun j _ => each j)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub score,debt] at t
  have r := Equiv.sum_comp (Equiv.addLeft k) (fun j => View.bill (u j) (u (j + 1)))
  simp only [Equiv.coe_addLeft,add_assoc] at r
  rw [← Fin.sum_univ_eq_sum_range] at t
  simp only [v,Nat.cast_add_one,Fin.cast_val_eq_self,r,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at t
  omega

end Alternating
end Transfer

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
