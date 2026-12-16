import Mettapedia.Combinatorics.WitnessRigidity.FiberHistory

/-!
# Balancing all convex costs of the fiber sizes

When a step adds one to dimension k, its cost relative to
duplication is φ(2^(k+1)) − 2φ(2^k). The unweighted sum of these
increments depends only on the two dimensions. Subtracting it
turns the score recurrence into a positive combination of these
prefix sums.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b : Bool} {r : Code D.Live}
variable {d : Bool → ℕ} {m i j : ℕ}
variable {S : Statistic} {φ : ℕ → ℤ} {c : ℕ}

def increment (φ : ℕ → ℤ) (i : ℕ) := φ (2^(i+1)) - 2*φ (2^i)

def total (φ : ℕ → ℤ) (i : ℕ) := ∑ k ∈ range i, increment φ k

theorem total_succ (φ : ℕ → ℤ) (i : ℕ) :
    total φ (i+1) = total φ i + increment φ i := sum_range_succ _ _

theorem total_max (h : Monotone (increment φ)) (i j : ℕ) :
    total φ i + total φ j ≤ total φ (i+j) := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [← Nat.add_assoc,total_succ φ j,total_succ φ (i+j)]
    have := h (Nat.le_add_left j i)
    omega

def middle (φ : ℕ → ℤ) (n : ℕ) := total φ (n/2) + total φ ((n+1)/2)

theorem total_min_ordered (h : Monotone (increment φ)) (le : j ≤ i) :
    middle φ (i+j) ≤ total φ i + total φ j := by
  induction i generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact le_rfl
  | succ i ih =>
    by_cases g : j + 1 ≤ i
    · have l := ih g
      rw [total_succ φ j, show i+(j+1) = i+1+j by omega] at l
      rw [total_succ]
      have := h (by omega : j ≤ i)
      omega
    unfold middle
    rw [show (i+1+j)/2 = j by omega,show (i+1+j+1)/2 = i+1 by omega,add_comm]

theorem total_min (h : Monotone (increment φ)) (i j : ℕ) :
    middle φ (i+j) ≤ total φ i + total φ j := by
  rcases le_total j i with e|e
  · exact total_min_ordered h e
  rw [Nat.add_comm i,add_comm (total φ i)]
  exact total_min_ordered h e

def paid (φ : ℕ → ℤ) (d : Bool → ℕ) := total φ (d false) + total φ (d true)

theorem paid_next (φ : ℕ → ℤ) (d : Bool → ℕ) (a : Bool) :
    paid φ (bump d a 1) = paid φ d + increment φ (d a) := by
  cases a <;> simp [paid,bump,total_succ] <;> ring

def best : ℕ → Statistic
  | 0 => fun φ => 2 * φ 1
  | c+1 => update (best c) (c/2) 1

def worst : ℕ → Statistic
  | 0 => fun φ => 2 * φ 1
  | c+1 => update (worst c) c 1

def balanced (n : ℕ) := raw (n/2) ((n+1)/2)

theorem best_history (c : ℕ) : History (balanced c) (best c) := by
  induction c with
  | zero =>
    have e : balanced 0 = fun _ => 0 := by funext b; cases b <;> rfl
    rw [e,best]
    exact .start
  | succ c ih =>
    let a := decide (c%2 = 0)
    have i : balanced c a = c/2 := by
      unfold balanced raw a
      by_cases e : c%2 = 0 <;> simp [e]
      omega
    have e : bump (balanced c) a 1 = balanced (c+1) := by
      funext b
      cases b <;> simp [balanced,raw,bump,a] <;> split <;> omega
    rw [best,← e,← i]
    exact .next a ih

theorem worst_history (c : ℕ) : History (raw c 0) (worst c) := by
  induction c with
  | zero =>
    have e : raw 0 0 = fun _ => 0 := by funext b; cases b <;> rfl
    rw [e,worst]
    exact .start
  | succ c ih =>
    have e : bump (raw c 0) false 1 = raw (c+1) 0 := by
      funext b
      cases b <;> rfl
    rw [worst,← e]
    exact ih.next false

theorem middle_step (φ : ℕ → ℤ) (c : ℕ) :
    middle φ (c+1) = middle φ c + increment φ (c/2) := by
  unfold middle
  rw [show (c+1+1)/2 = c/2+1 by omega,total_succ]
  ring

theorem update_step (S : Statistic) (k : ℕ) (φ : ℕ → ℤ) :
    update S k 1 φ = 2 * S φ + increment φ k := by
  unfold update increment
  ring

theorem History.remainder (h : History d S) (m : Monotone (increment φ))
    (e : c = d false + d true) :
    best c φ - middle φ c ≤ S φ - paid φ d ∧
    S φ - paid φ d ≤ worst c φ - total φ c := by
  induction h generalizing c with
  | start =>
    subst c
    simp [best,worst,middle,total,paid]
  | @next d S a h ih =>
    let k := d false + d true
    rw [bump_sum] at e
    have := ih (c := k) rfl
    have lo : middle φ k ≤ paid φ d := total_min m _ _
    have hi : paid φ d ≤ total φ k := total_max m _ _
    change c = k+1 at e
    rw [e,best,worst,paid_next,middle_step,total_succ,update_step,update_step,update_step]
    omega

theorem History.bounds (h : History d S) (m : Monotone (increment φ))
    (e : c = d false + d true) : best c φ ≤ S φ ∧ S φ ≤ worst c φ := by
  have r := h.remainder m e
  have lo : middle φ c ≤ paid φ d := by rw [e]; exact total_min m _ _
  have hi : paid φ d ≤ total φ c := by rw [e]; exact total_max m _ _
  omega

theorem Full.bounds (h : D.Full) (t : Formula D) (n : D.n = D.c + 1)
    (m : Monotone (increment φ)) :
    best D.c φ ≤ D.score φ ∧ D.score φ ≤ worst D.c φ := by
  obtain ⟨_,_,e,k⟩ := h.history t n
  exact k.bounds m e.symm

def Realizes (c : ℕ) (S : Statistic) :=
  ∃ D, Formula D ∧ D.c = c ∧ D.n = c+1 ∧ D.count univ = 2^c+1 ∧ D.score = S

theorem History.realizes (h : History d S) (e : d false + d true = c) : Realizes c S := by
  obtain ⟨D,t,n,k,g,u⟩ := h.realize
  rw [e] at k
  rw [← k]
  exact ⟨D,t,rfl,n,(full_iff t).mpr g.full,u⟩

theorem realizes_iff : Realizes c S ↔ ∃ d, History d S ∧ d false + d true = c := by
  constructor
  · rintro ⟨D,t,rfl,n,f,rfl⟩
    obtain ⟨d,_,e,h⟩ := ((full_iff t).mp f).history t n
    exact ⟨d,h,e⟩
  rintro ⟨_,k,e⟩
  exact k.realizes e

theorem best_realized (c : ℕ) : Realizes c (best c) :=
  (best_history c).realizes (by simp [balanced,raw]; omega)

theorem worst_realized (c : ℕ) : Realizes c (worst c) := (worst_history c).realizes rfl

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
