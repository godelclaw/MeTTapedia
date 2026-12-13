import MettapediaFourColor.FiveCylinderPalette

/-!
# Sharp cost of the fourth colour on capped five-column cylinders

An alternating pair of words, shifted one column after each pair, realizes
the lower bound from disjoint end regions and intermediate bands. Only
the last row of an even-height cylinder changes.
-/

namespace FourColor.FiveCylinderPalette
open CylinderDarts FiveCylinder FiveBandPalette
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem paired {n : ℕ} (f : Fin n → ℕ)
    (pair : ∀ i j, j.val = i.val + 1 → 1 ≤ f i + f j) : n / 2 ≤ ∑ i, f i := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    have step := pair 0 (Fin.succ 0) rfl
    have tail := ih (fun i => f i.succ.succ) (fun i j h =>
      pair _ _ (by simp only [Fin.val_succ,h]))
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    omega

private theorem interior {k : ℕ} {c : V k → Fin 4} (h : Fits c)
    (i j : Row k) (neighbor : j.val = i.val + 1) :
    1 ≤ cost (row c i) + cost (row c j) := by
  let r : Band k := ⟨i.val,by omega⟩
  have eq : upper r = j := Fin.ext neighbor.symm
  rw [← eq]
  exact band_cost (h.2.2 r)

private theorem lower_bound_fits {k : ℕ} {c : V k → Fin 4} (h : Fits c) :
    (k+2)/2 + 2 ≤ weight c := by
  rw [split_weight]
  have front := end_cost (h.2.2 0) h.1
  have back := other_end_cost (h.2.2 (Fin.last k)) h.2.1
  match k with
  | 0 =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_one]
    exact both_cost (h.2.2 0) h.1 h.2.1
  | 1 =>
    have last := pole_cost (h.2.2 (Fin.last 1)).2.1 h.2.1
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change 2 ≤ unitCost _ + cost (row c 0) + cost (row c (Fin.succ 0)) at front
    change 1 ≤ unitCost _ + cost (row c (Fin.succ (Fin.succ 0))) at last
    omega
  | n+2 =>
    let middle (i : Fin n) : Row (n+2) := i.castSucc.castSucc.succ.succ
    have mid := paired (fun i : Fin n => cost (row c (middle i))) (fun i j e =>
      interior h _ _ (by simp only [middle,Fin.val_succ,Fin.val_castSucc,e]))
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    change 2 ≤ unitCost _ + cost (row c 0) + cost (row c (Fin.succ 0)) at front
    change 2 ≤ unitCost _ + cost (row c (Fin.last (n+1)).succ.succ) +
      cost (row c (Fin.last n).castSucc.succ.succ) at back
    unfold middle at mid
    omega

theorem lower_bound {k : ℕ} (C : (G k).Coloring (Fin 4)) :
    (k+2)/2 + 2 ≤ weight (k := k) C := lower_bound_fits (fits C)

def first : Word := ![0,1,0,1,2]
def across : Word := ![2,3,2,0,1]
def finish : Word := ![2,3,2,0,3]
def turn (a : Word) (j : ℕ) : Word := fun i => a (i+(j : Column))

private theorem turn_cost (a : Word) (j : ℕ) : cost (turn a j) = cost a :=
  rotate_cost a (j : Column)

def layer (k r : ℕ) : Word :=
  turn (if r%2 = 0 then first else if r = k+1 then finish else across) (r/2)

def layout (k : ℕ) : V k → Fin 4
  | .inl (r,i) => layer k r.val i
  | .inr false => 3
  | .inr true => if (k+1)%2 = 0 then 3 else 1

private theorem turn_joins {a b : Word} (h : joins a b) (j : ℕ) :
    joins (turn a j) (turn b j) := by
  unfold joins rim turn
  simp only [add_right_comm _ (1 : Column) (j : Column)]
  exact ⟨fun i => h.1 _,fun i => h.2.1 _,fun i => h.2.2 _⟩

private theorem start_step (j : ℕ) : joins (turn first j) (turn across j) :=
  turn_joins (by unfold joins rim; decide +kernel) j

private theorem last_step (j : ℕ) : joins (turn first j) (turn finish j) :=
  turn_joins (by unfold joins rim; decide +kernel) j

private theorem advance (j : ℕ) : joins (turn across j) (turn first (j+1)) := by
  have step : joins across (fun i => first (i+1)) := by unfold joins rim; decide +kernel
  have eq : turn first (j+1) = turn (fun i => first (i+1)) j := by
    funext i
    simp only [turn,Nat.cast_add,Nat.cast_one,add_assoc]
  rw [eq]
  exact turn_joins step j

private theorem layered (k : ℕ) : Fits (layout k) := by
  refine ⟨?_,?_,?_⟩
  · change cap 3 (layer k (0 : Row k).val)
    simp only [Fin.val_zero,layer,Nat.zero_mod,ite_true]
    exact fun _ => (by decide +kernel : ∀ i, (3 : Fin 4) ≠ first i) _
  · change cap (if (k+1)%2 = 0 then 3 else 1) (layer k (k+1))
    by_cases even : (k+1)%2 = 0
    · simp only [layer,even,ite_true]
      exact fun _ => (by decide +kernel : ∀ i, (3 : Fin 4) ≠ first i) _
    · simp only [layer,even,ite_false,ite_true]
      exact fun _ => (by decide +kernel : ∀ i, (1 : Fin 4) ≠ finish i) _
  · intro r
    change joins (layer k r.val) (layer k (r.val+1))
    have less := r.isLt
    by_cases even : r.val%2 = 0
    · simp only [layer,even,show (r.val+1)%2 ≠ 0 by omega,ite_true,ite_false,
        show (r.val+1)/2 = r.val/2 by omega]
      split
      · exact last_step _
      · exact start_step _
    · simp only [layer,even,show r.val ≠ k+1 by omega,show (r.val+1)%2 = 0 by omega,
        ite_true,ite_false,show (r.val+1)/2 = r.val/2+1 by omega]
      exact advance _

private theorem alternating (n : ℕ) : (∑ i : Fin n, i.val%2) = n/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    omega

theorem optimum (k : ℕ) : weight (layout k) = (k+2)/2 + 2 := by
  have normal (r : Fin (k+1)) : cost (row (layout k) r.castSucc) = r.val%2 := by
    change cost (layer k r.val) = _
    simp only [layer,turn_cost,show r.val ≠ k+1 by omega,ite_false]
    split
    · rw [show cost first = 0 by decide +kernel]; omega
    · rw [show cost across = 1 by decide +kernel]; omega
  rw [split_weight,Fin.sum_univ_castSucc]
  simp only [normal,alternating]
  change (k+1)/2 + cost (layer k (k+1)) +
    (1 + unitCost (if (k+1)%2 = 0 then 3 else 1)) = _
  simp only [layer,turn_cost,ite_true]
  split
  · rw [show cost first = 0 by decide +kernel,show unitCost 3 = 1 from rfl]; omega
  · rw [show cost finish = 2 by decide +kernel,show unitCost 1 = 0 from rfl]; omega

def optimal (k : ℕ) := assemble (layout k) (layered k)

end
end FourColor.FiveCylinderPalette
