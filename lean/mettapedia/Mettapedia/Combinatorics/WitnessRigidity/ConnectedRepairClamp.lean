import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairConnect

/-!
# Clamping to any replicated box is nonexpansive
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
variable {a c e : ℤ}


def clamp (k : ℕ) (x : Clock) : Clock := fun i => min (full k i) (max 0 (x i))

def Allowed (n k r : ℕ) (x : Clock) := Inside n k x ∧ bill n x ≤ r

def Edge (n k r : ℕ) (x y : Clock) := Allowed n k r x ∧ Allowed n k r y ∧ Near n x y

abbrev Link (n k r : ℕ) := Relation.TransGen (Edge n k r)

theorem doubled (k i : ℕ) : full k (i+1) = 2*full k i := by
  unfold full finish
  rw [pow_succ]
  ring

theorem clamp_fee (n k : ℕ) (x : Clock) : bill n (clamp k x) ≤ bill n x := by
  refine sum_le_sum fun i _ => ?_
  unfold drift clamp
  rw [doubled]
  omega

theorem clamp_near (k : ℕ) (h : Near n x y) : Near n (clamp k x) (clamp k y) := by
  obtain ⟨i,hi,he,ha⟩ := h
  refine ⟨i,hi,by unfold clamp; omega,?_⟩
  intro j hj hji
  simp [clamp,ha _ hj hji]

theorem in_box (k : ℕ) (h : bill n x ≤ r) : Allowed n k r (clamp k x) :=
  ⟨fun _ _ => ⟨le_min (by unfold full finish; positivity) (le_max_left ..),min_le_left ..⟩,
    (clamp_fee n k x).trans h⟩

theorem project (k : ℕ) (h : Path n r x y) : Link n k r (clamp k x) (clamp k y) := by
  have he {x y} (h : Step n r x y) : Edge n k r (clamp k x) (clamp k y) :=
    ⟨in_box k h.1,in_box k h.2.1,clamp_near k h.2.2⟩
  induction h with
  | single h => exact .single (he h)
  | tail _ h ih => exact ih.tail (he h)

theorem adjust_tail (hx : Allowed n k r x) : Edge n k r x (clamp k x) := by
  have hh (i) (hi : i ≤ n) : x i = clamp k x i := by
    rw [clamp,max_eq_right (hx.1 _ hi).1,min_eq_right (hx.1 _ hi).2]
  exact ⟨hx,in_box k hx.2,⟨0,Nat.zero_le _,by rw [← hh _ (Nat.zero_le _)]; simp,
    fun j hj _ => hh j hj⟩⟩

theorem box (hn : 2 ≤ n) (hr : allowance n ≤ r)
    (hx : Allowed n k r x) (hy : Allowed n k r y) : Link n k r x y := by
  have ht := project k (connect hn hr hx.2 hy.2)
  have he := adjust_tail hy
  exact ((Relation.TransGen.single (adjust_tail hx)).trans ht).tail
    ⟨he.2.1,he.1,he.2.2.symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
