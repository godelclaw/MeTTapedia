import MettapediaFourColor.LocalPortPriceBalance

/-!
# Reading the pointwise price inequality

Consecutive sites must differ in at least one of the two
binary coordinates. The three splits read the two coordinates
and their sum respectively.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem bit_change {x : ℕ} (h : x < 256) (i : Fin 9) :
    (change x).testBit i.val = true ↔ read x i ≠ read x (i+1) := by
  have last : x.testBit 8 = false := Nat.testBit_lt_two_pow h
  have bx : ∀ a b, (a ^^ b) = true ↔ binary b ≠ binary a := by decide +kernel
  rw [change, Nat.testBit_xor, Nat.testBit_shiftLeft, bx]
  fin_cases i <;> simp [read, last, show binary false = 0 by rfl]

theorem word_mask {x y : ℕ} (hx : x < 256) (hy : y < 256)
    (ok : RimWord.Proper (word x y)) : change x ||| change y = 511 := by
  have top {u : ℕ} (hu : u < 256) : change u < 2 ^ 9 := by
    apply Nat.xor_lt_two_pow
    · omega
    · rw [Nat.shiftLeft_eq]
      omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show 511 = 2 ^ 9 - 1 by rfl,Nat.testBit_two_pow_sub_one]
  by_cases small : i < 9
  · let j : Fin 9 := ⟨i,small⟩
    rw [decide_eq_true small, Bool.or_eq_true]
    by_cases same : read x j = read x (j+1)
    · exact .inr ((bit_change hy j).mpr fun e => ok j (Prod.ext same e))
    · exact .inl ((bit_change hx j).mpr same)
  · have h : 2^9 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((top hx).trans_le h), Nat.testBit_lt_two_pow ((top hy).trans_le h),
      decide_eq_false small]
    rfl

theorem quote_sum {x y : ℕ} (hx : x < 256) (hy : y < 256) :
    (∑ a ∈ splits, quotePrice a (word x y)) =
      fee y x + fee x y + fee (x ^^^ y) x := by
  have sp : splits = {((1,0) : Ink), (0,1), (1,1)} := by decide +kernel
  have p : bit (1,0) ∘ word x y = read y := by
    exact funext fun _ => (show ∀ u v, bit (1,0) (u,v) = v by decide +kernel) _ _
  have q : bit (0,1) ∘ word x y = read x := by
    exact funext fun _ => (show ∀ u v, bit (0,1) (u,v) = u by decide +kernel) _ _
  have r : bit (1,1) ∘ word x y = read (x ^^^ y) := by
    rw [xor_read]
    exact funext fun _ => (show ∀ u v, bit (1,1) (u,v) = u + v by decide +kernel) _ _
  have t : track (1,0) ∘ word x y = read x := rfl
  have u : track (0,1) ∘ word x y = read y := rfl
  have v : track (1,1) ∘ word x y = read x := rfl
  rw [sp, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton]
  simp only [quotePrice,p,q,r,t,u,v,pack_read hx,pack_read hy,pack_read (xor_lt hx hy), add_assoc]

theorem bounded (w : Rim) (zero : w 0 = 0) (ok : RimWord.Proper w) :
    (∑ a ∈ splits, quotePrice a w) ≤ income w := by
  let x := pack fun i => (w i).1
  let y := pack fun i => (w i).2
  have hx : x < 256 := pack_lt _
  have hy : y < 256 := pack_lt _
  have eq : word x y = w := by
    have a : read x = fun i => (w i).1 := read_pack (by simp [zero])
    have b : read y = fun i => (w i).2 := read_pack (by simp [zero])
    funext i
    exact Prod.ext (congrFun a i) (congrFun b i)
  rw [← eq] at ok ⊢
  rw [quote_sum hx hy]
  have yes := List.all_eq_true.mp (columnsOK hx) y (List.mem_range.mpr hy)
  rw [balance, ite_eq_left (beq_iff_eq.mpr (word_mask hx hy ok))] at yes
  exact of_decide_eq_true yes

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
