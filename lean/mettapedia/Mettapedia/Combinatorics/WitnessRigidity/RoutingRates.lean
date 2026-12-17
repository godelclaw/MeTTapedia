import Mettapedia.Combinatorics.WitnessRigidity.RoutingSparse

/-!
# Adjustable witness rates for sparse masks

Take a positive request size n and an integer q with 18q ≤ 2^a.
Use 2qn groups, 2n slots, a+2 choices and groups of q(a+2) bits.
The witness length is 2/q of the input length. Only the ratio and
the sparsity fraction depend on q and a.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Routing
open Lift

abbrev Groups (q n : ℕ) := Fin (2*q*n)
abbrev Slots (n : ℕ) := Fin (2*n)
abbrev Fields (a q : ℕ) := Fin (q*(a+2))
abbrev Choices (a : ℕ) := Fin (a+2)
abbrev Sites (a q n : ℕ) := Groups q n × Fields a q
abbrev Witness (a q n : ℕ) := Aux (Groups q n) (Fields a q) (Choices a) (Slots n)

theorem sizes (a q n : ℕ) :
    Fintype.card (Sites a q n) = 2*(a+2)*q^2*n ∧
    Fintype.card (Witness a q n) = 4*(a+2)*q*n := by
  simp [Sites,Witness,Groups,Slots,Fields,Choices,Aux,Fintype.card_prod]
  constructor <;> ring

theorem tables {q a n : ℕ} (hq : 0 < q) (hn : 0 < n) (fit : 18*q ≤ 2^a) :
    ∃ f : Groups q n → Choices a → Slots n, Routes f n := by
  apply existence (a := a) <;> simp only [Groups,Slots,Choices,Fintype.card_fin]
  · nlinarith
  · omega
  · omega
  calc
    _ = (18*q) * ((2*n)^2 * n^a) := by ring
    _ ≤ 2^a * ((2*n)^2 * n^a) := Nat.mul_le_mul_right _ fit
    _ = _ := by rw [pow_add,mul_pow 2 n a]; ring

theorem sparse_rates {q a n : ℕ} (hq : 4 ≤ q) (hn : 0 < n) (fit : 18*q ≤ 2^a) :
    ∃ f : Groups q n → Choices a → Slots n, Routes f n ∧
      Sparse (system (B := Fields a q) f) n ∧ ¬ Exact (system (B := Fields a q) f) := by
  obtain ⟨f,r⟩ := tables (by omega : 0 < q) hn fit
  have : Nonempty (Sites a q n) := Fintype.card_pos_iff.mp
    (by rw [(sizes ..).1]; positivity)
  have half : 2 * Fintype.card (Witness a q n) ≤ Fintype.card (Sites a q n) := by
    rw [(sizes ..).1,(sizes ..).2]
    calc
      _ = 4 * (2*(a+2)*q*n) := by ring
      _ ≤ q * (2*(a+2)*q*n) := Nat.mul_le_mul_right _ hq
      _ = _ := by ring
  exact ⟨f,r,r.system_sparse hn,(cannot_cover r hn half).1⟩

end Mettapedia.Combinatorics.WitnessRigidity.Routing
