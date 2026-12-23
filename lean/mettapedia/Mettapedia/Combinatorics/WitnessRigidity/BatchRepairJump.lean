import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairGap

/-!
# Exponential edit cost of crossing the cut
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem next (n : ℕ) (x y : Clock) :
    distance₁ (n+1) x y = distance₁ n x y + (y (n+1)-x (n+1)).natAbs := by
  rw [distance₁,Fin.sum_univ_castSucc]
  rfl

theorem jump (hr : 0 < r) (hx : lower r x) (hy : ¬ lower r y)
    (hu : bill (2*r+d) x ≤ r) (hv : bill (2*r+d) y ≤ r) :
    2^(d+1) ≤ distance₁ (2*r+d) x y := by
  induction d with
  | zero => exact split hr hx hy hu hv
  | succ d ih =>
    have hh := spread hx hy hu hv
    rw [← Nat.add_assoc] at hu hv hh ⊢
    have hl := ih ((initial_bill _ (Nat.le_succ _)).trans hu)
      ((initial_bill _ (Nat.le_succ _)).trans hv)
    have ht : (2:ℤ)^(d+1) ≤ y (2*r+d+1)-x (2*r+d+1) := by omega
    have he : (2:ℕ)^(d+1) ≤ (y (2*r+d+1)-x (2*r+d+1)).natAbs := by
      exact_mod_cast ht.trans Int.le_natAbs
    rw [next,pow_succ _ (d+1)]
    omega

theorem passage {h : ℕ} (p : ℕ → Clock) (hr : 0 < r)
    (hs : p 0 (2*r) = 0) (he : (2:ℤ)^(2*r) ≤ p h (2*r))
    (ha : ∀ i ≤ h, bill (2*r+d) (p i) ≤ r) :
    ∃ i < h, 2^(d+1) ≤ distance₁ (2*r+d) (p i) (p (i+1)) := by
  by_contra! hh
  have hc (i) (hi : i ≤ h) : lower r (p i) := by
    induction i with
    | zero => exact hs.trans_le (target_bound _).1
    | succ i ih =>
      by_contra hy
      exact (hh i hi).not_ge (jump hr (ih (by omega)) hy (ha _ (by omega)) (ha _ hi))
  exact ((target_bound _).2.trans_le he).not_ge (hc h le_rfl)

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
