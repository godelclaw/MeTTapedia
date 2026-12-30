import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeGain

/-!
# The maximum charged load and its integer optimizer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}


theorem left_of_peak (h : m ≤ n) (hn : n ≤ pivot t D) :
    gain t D m ≤ gain t D n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (ih (Nat.le_of_succ_le hn)).trans (gain_left hn)

theorem right_of_peak (h : n ≤ m) (hn : pivot t D ≤ n) :
    gain t D m ≤ gain t D n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (gain_right (hn.trans hm)).trans ih

theorem gain_le (t D m : ℕ) : gain t D m ≤ peak t D := by
  rcases le_total m (pivot t D) with h|h
  · exact left_of_peak h le_rfl
  exact right_of_peak h le_rfl

theorem double_le_pivot (hd : 2*t+1 ≤ D) : 2*t ≤ pivot t D := by
  rw [pivot_iff]
  nlinarith

theorem peak_one (D : ℕ) : peak 1 D = D^2/4 := by
  rw [peak,gain,Nat.choose_one_right,pivot,one_mul]
  have hh : (D+1)/(1+1) + D/2 = D := by omega
  rw [show D-(D+1)/(1+1) = D/2 by omega]
  rcases Nat.even_or_odd D with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show (D+1)/(1+1)=k by omega,show D/2=k by omega,hk,
      show (k+k)^2 = k*k*4 by ring,Nat.mul_div_cancel _ (by decide : 0 < 4)]
  rw [show (D+1)/(1+1)=k+1 by omega,show D/2=k by omega,hk,
    show (2*k+1)^2 = (k+1)*k*4+1 by ring]
  omega

theorem Pairs.peak (h : Pairs L P Q) (load : J → ℕ)
    (ht : ∀ u ∈ L, (P u).card = t)
    (hd : ∀ u ∈ L, t + (Q u).card + load u ≤ D) :
    ∑ u ∈ L, load u ≤ PersistentProbe.peak t D := by
  apply h.capacity
  intro u hu
  rw [ht u hu]
  exact (Nat.mul_le_mul_left _ (show load u ≤ D - (t + (Q u).card) by
    have := hd u hu
    omega)).trans (gain_le t D (t + (Q u).card))

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
