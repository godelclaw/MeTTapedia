import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankPhysical

/-!
# An explicit exchange rate between probes and assignment length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

def dimension (m h : ℕ) := 9 + 2*m + 8*h

theorem cells (G : I → I → Prop) (m h : ℕ) :
    Fintype.card (Cell G m h) = (arcs G).card + width m * slots m h := by
  simp only [Cell,Arc,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]

theorem fit (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (hv : Fintype.card I ≤ 2*2^m) (h : ℕ) :
    Fintype.card (Names G m h) ≤ 2^dimension m h := by
  rw [Fintype.card_option,cells]
  have hw := Nat.mul_le_mul_right (slots m h) (width_le m)
  have he : 32*2^m * slots m h = 2^8 * 2^(2*m+8*h) := by
    unfold slots
    rw [pow_add,mul_comm 2 m,pow_mul,pow_mul]
    ring
  have hh : 2^m ≤ (2:ℕ)^(2*m+8*h) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [he] at hw
  change _ ≤ (2:ℕ)^(9+2*m+8*h)
  rw [add_assoc 9,pow_add]
  have := Nat.two_pow_pos m
  omega

theorem encode (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (hv : Fintype.card I ≤ 2*2^m) (h : ℕ) :
    Nonempty (Names G m h ↪ Bits (Fin (dimension m h))) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using fit ha hv h

theorem rates {v j : ℕ} (hj : 0 < j) (hv : 2^m ≤ v) :
    2*m ≤ (2*j)*(m/j+1) ∧ width m * m ≤ 32*v ∧
      j*dimension m (m/j+1) ≤ 17*j + (2*j+8)*m := by
  have hh := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self (m/j))
  have hk := Nat.div_mul_le_self m j
  unfold dimension
  exact ⟨by nlinarith only [hh],(width_cost m).trans (Nat.mul_le_mul_left _ hv),
    by nlinarith only [hk]⟩

theorem logs {v : ℕ} (hv : 2^14 ≤ v) :
    14 ≤ Nat.log 2 v ∧ 2^Nat.log 2 v ≤ v ∧ v ≤ 2*2^Nat.log 2 v := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
  refine ⟨?_,Nat.pow_log_le_self _ (by omega),?_⟩
  · by_contra! h
    exact ht.not_ge ((Nat.pow_le_pow_right (by decide) h).trans hv)
  · rw [pow_succ,mul_comm] at ht
    exact ht.le

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
