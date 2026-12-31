import MettapediaFourColor.LocalPortDecagonBalance
import MettapediaFourColor.LocalPortDecagonCheck

/-!
# Reading the pointwise price inequality

Consecutive sites must differ in at least one of the two
binary coordinates. The three splits read the two coordinates
and their sum respectively.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem bit_change {x : ℕ} (h : x < 512) (i : Fin 10) :
    (change x).testBit i.val = true ↔ read x i ≠ read x (i+1) := by
  have last : x.testBit 9 = false := Nat.testBit_lt_two_pow h
  have bx : ∀ a b, (a ^^ b) = true ↔ binary b ≠ binary a := by decide +kernel
  rw [change, Nat.testBit_xor, Nat.testBit_shiftLeft, bx]
  fin_cases i <;> simp [read, last, show binary false = 0 by rfl]

theorem word_mask {x y : ℕ} (hx : x < 512) (hy : y < 512)
    (ok : RimWord.Proper (word x y)) : change x ||| change y = 1023 := by
  have top {u : ℕ} (hu : u < 512) : change u < 2 ^ 10 := by
    apply Nat.xor_lt_two_pow
    · omega
    · rw [Nat.shiftLeft_eq]
      omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show 1023 = 2 ^ 10 - 1 by rfl,Nat.testBit_two_pow_sub_one]
  by_cases small : i < 10
  · let j : Fin 10 := ⟨i,small⟩
    rw [decide_eq_true small, Bool.or_eq_true]
    by_cases same : read x j = read x (j+1)
    · exact .inr ((bit_change hy j).mpr fun e => ok j (Prod.ext same e))
    · exact .inl ((bit_change hx j).mpr same)
  · have h : 2^10 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((top hx).trans_le h), Nat.testBit_lt_two_pow ((top hy).trans_le h),
      decide_eq_false small]
    rfl

theorem quote_sum (d : Bool) {x y : ℕ} (hx : x < 512) (hy : y < 512) :
    (∑ a ∈ splits, quotePrice d a (word x y)) =
      fee d y x + fee d x y + fee d (x ^^^ y) x :=
  Schedule.quote_sum row d hx hy

theorem bounded (d : Bool) (w : Rim) (zero : w 0 = 0) (ok : RimWord.Proper w) :
    (∑ a ∈ splits, quotePrice d a w) ≤ income d w := by
  let x := pack fun i => (w i).1
  let y := pack fun i => (w i).2
  have hx : x < 512 := pack_lt _
  have hy : y < 512 := pack_lt _
  have eq : word x y = w := by
    have a : read x = fun i => (w i).1 := read_pack (by simp [zero])
    have b : read y = fun i => (w i).2 := read_pack (by simp [zero])
    funext i
    exact Prod.ext (congrFun a i) (congrFun b i)
  rw [← eq] at ok ⊢
  rw [quote_sum d hx hy]
  have yes := List.all_eq_true.mp (columnsOK hx) y (List.mem_range.mpr hy)
  rw [balance, ite_eq_left (beq_iff_eq.mpr (word_mask hx hy ok))] at yes
  have pair := Bool.and_eq_true_iff.mp yes
  cases d
  · exact of_decide_eq_true pair.1
  · exact of_decide_eq_true pair.2

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
