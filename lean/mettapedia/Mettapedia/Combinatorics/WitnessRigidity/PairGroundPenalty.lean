import Mettapedia.Combinatorics.WitnessRigidity.PairGroundLoss

/-!
# Two integer bounds on deficient rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def rate (t : ℕ) := (stops t + 1)^(t+1) * norm t

def charge (t : ℕ) := rate t * (2*(t+1))

theorem order_peak (hd : 4*(t+1) ≤ D) :
    1 ≤ (rate t:ℝ) * (oneOrder (t+1) (stops t*D) * peak t D) := by
  have he : ((stops t+1)*D)^(t+1) ≤ rate t * peak t D := by
    rw [mul_pow,rate,mul_assoc]
    exact Nat.mul_le_mul_left _ (peak_lower hd)
  have hl := order_lo (show t+1+stops t*D ≤ (stops t+1)*D by rw [add_mul]; omega)
  apply hl.trans
  rw [mul_comm (oneOrder ..) _,← mul_assoc (rate t:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (order_pos _ _).le

theorem Rows.misses_le (h : Rows G C t D) (hd : 4*(t+1) ≤ D) :
    misses G C ≤ charge t * loss G C t D := by
  have hh : (misses G C:ℝ) ≤ (rate t:ℝ) * (2 * ((t+1:ℕ):ℝ) * loss G C t D) := by
    have hu := mul_le_mul_of_nonneg_left (order_peak hd) (Nat.cast_nonneg (α := ℝ) (misses G C))
    rw [mul_one,mul_left_comm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (misses_price h) (Nat.cast_nonneg _))
  rw [charge,mul_assoc]
  exact_mod_cast hh

theorem Rows.penalty (h : Rows G C t D) (hs : H ⊆ G) (hp : ∀ A ∈ H,
    (t+(C A).card).choose t * (paid t D (C A) + n) ≤ peak t D) :
    H.card * n ≤ loss G C t D := by
  let p := fun A => if A ∈ H then n else 0
  have hl := h.capacity (N := peak t D) (fun A => paid t D (C A) + p A) (by
    intro A ha
    rw [id,h.size _ ha]
    by_cases hh : A ∈ H
    · simpa only [p,ite_eq_left hh] using hp _ hh
    simp only [p,ite_eq_right hh,add_zero]
    exact gain_le t D (t+(C A).card))
  have he : ∑ A ∈ G, p A = H.card*n := by
    rw [← sum_subset hs (fun _ _ hn => by simp [p,hn]),
      sum_congr rfl (fun A ha => show p A = n by simp [p,ha])]
    simp
  rw [sum_add_distrib,he] at hl
  change total G C t D + H.card*n ≤ _ at hl
  unfold loss
  omega

theorem tiny_cost (ht : 1 ≤ t) (hd : 4*(t+1) ≤ D) (hm : 2*norm t*m ≤ D) :
    m.choose t * (D-m+D) ≤ peak t D := by
  have hpos := norm_pos t
  have hm' : m ≤ D := (Nat.le_mul_of_pos_left m (by positivity : 0 < 2*norm t)).trans hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  have hw : m^(1+s) ≤ m*D^s := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm' s)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ norm (1+s) * ((m*D^s)*(2*D)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans hw) (by omega))
    _ = (2*norm (1+s)*m) * D^s * D := by ring
    _ ≤ D * D^s * D := by gcongr
    _ = D^(1+s+1) := by rw [pow_succ,pow_add,pow_one]
    _ ≤ _ := peak_lower hd

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
