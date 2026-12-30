import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveCells

/-!
# A linear number of parity checks and exponentially many labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section


variable {I A B : Type} [Fintype I] [AddCancelCommMonoid B] {G : I → I → Prop}
variable {side : I → Bool} {v : A → I → B} {a : A → B} {l h q b : ℕ}
variable {Q : A → Type} {P : ∀ j, Machine I (Q j)}

variable {D n m : ℕ}

def divisor (D : ℕ) := 128*D*D

theorem toll (hd : 0 < D) (hn : 4*D ≤ Fintype.card I)
    (hh : h*divisor D ≤ Fintype.card I) :
    2^h * (RereadGap.ball I h).card < 2^(Fintype.card I / D) := by
  let m := Fintype.card I / (4*D)
  have he : 4*D*m ≤ Fintype.card I := Nat.mul_div_le _ _
  have hm : 0 < m := Nat.div_pos hn (by omega)
  have hn' : Fintype.card I ≤ 2*(4*D)*m := by
    have ht := Nat.mod_add_div (Fintype.card I) (4*D)
    have ht' := Nat.mod_lt (Fintype.card I) (by omega : 0 < 4*D)
    have hu := Nat.le_mul_of_pos_right (4*D) hm
    change Fintype.card I % (4*D) + 4*D*m = _ at ht
    rw [mul_assoc]
    omega
  have hh' : 8*(4*D)*h ≤ m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*D)).mpr
    convert hh using 1
    unfold divisor
    ring
  have hu : (RereadGap.ball I (2*h)).card ≤ 2^(2*m) := by
    exact_mod_cast RereadGap.volume (by omega : 0 < 4*D) hn' hh'
  have hv : RereadGap.ball I h ⊆ RereadGap.ball I (2*h) :=
    fun _ hj => RereadGap.mem_ball.mpr ((RereadGap.mem_ball.mp hj).trans (by omega))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^h) ((card_le_card hv).trans hu))
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have h₁ : h ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*(4*D))).trans hh'
  have h₂ : 4*m ≤ Fintype.card I / D := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rwa [mul_right_comm]
  omega

theorem square (hl : 4 ≤ l) : l*l ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ]
    nlinarith

theorem pay (hd : 0 < D) (hn : (12*D)*D ≤ n) : 6*(n+1) ≤ 2^(n/D) := by
  have hl := (Nat.le_div_iff_mul_le hd).mpr hn
  have ht := Nat.mod_add_div n D
  have hm := Nat.mod_lt n hd
  refine le_trans ?_ (square (show 4 ≤ n/D by omega))
  nlinarith [Nat.mul_le_mul_left (n/D) hl, Nat.mul_le_mul_left D (show 1 ≤ n/D by omega)]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
