import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandDeferred

/-!
# From an integer band threshold to a linear charge per column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}


def rent (b u : ℕ) (x : ℝ) := (fee x*b^2 + 20*b + 1)*u

theorem Window.deferred (h : Window V G d (b^2)) (hv : Recognizes V u)
    (hb : 2 ≤ b) (hu : b ≤ u) (hh : ∀ i ∈ G, 4*((b*b^2)^2)^2 ≤ (column V i).card)
    (hx : 0 ≤ x) :
    Deferred V G u ((1+x+4/b)*G.card+rent b u x) := by
  obtain ⟨R,hr,A,ha,n,hn,_,he,hc⟩ := h.spend hv hb hu hh
  have hp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have he' : (b:ℝ)*R.card ≤ 2*(G.card:ℝ) :=
    by exact_mod_cast he.trans (Nat.mul_le_mul_left 2 hn)
  have hl : 2*(R.card:ℝ) ≤ 4/(b:ℝ)*G.card := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith
  have hc' : (A.card:ℝ)*u+n ≤ G.card+((price b u n:ℝ)+20*b)*u :=
    by exact_mod_cast hc
  have hg := fee_price hx (by omega : 0 < b) (by omega : 0 < u) n
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hx
  refine ⟨R,hr,A,ha,?_⟩
  unfold rent
  linarith

def charge (V : Finset (Finset I)) (d b : ℕ) (ρ : ℝ) (i : I) :=
  1+ρ*excess V d i + 4/b

theorem priced_window {j : ℕ} (h : Window V G (d+j*b^2) (b^2)) (hv : Recognizes V u)
    (hb : 2 ≤ b) (hu : b ≤ u) (hh : 4*((b*b^2)^2)^2 ≤ d) (hp : 0 ≤ ρ) :
    Deferred V G u ((∑ i ∈ G, charge V d b ρ i)+rent b u (ρ*b^2*j)) := by
  apply (h.deferred hv hb hu (fun i hi => by have := h.lower i hi; omega)
    (show 0 ≤ ρ*b^2*j by positivity)).mono
  apply add_le_add_left
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have he : j*b^2 ≤ excess V d i := by
    have := h.lower i hi
    unfold excess
    omega
  have he' : (b:ℝ)^2*j ≤ excess V d i := by rw [mul_comm]; exact_mod_cast he
  unfold charge
  linarith [mul_le_mul_of_nonneg_left he' hp]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
