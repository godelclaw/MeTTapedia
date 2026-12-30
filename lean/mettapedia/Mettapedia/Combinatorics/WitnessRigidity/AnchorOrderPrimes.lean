import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderMarked

/-!
# Elementary prime counts for the finite correction construction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

theorem enough (hn : 0 < n) (hm : n ≤ 2^m) : n ≤ m+1 + m*n.primeCounting := by
  have hh : Nat.lcmUpto n ≤ (2^m)^n.primeCounting := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    refine le_trans (prod_le_prod' (s := n.primesLE) (fun p _ =>
      (Nat.pow_log_le_self p hn.ne').trans hm)) ?_
    rw [prod_const,Nat.primesLE_card_eq_primeCounting]
  have hs : n+1 ≤ 2^(m+1) := by
    rw [pow_succ]
    omega
  have hu := (Chebyshev.two_pow_le_mul_lcmUpto n).trans (Nat.mul_le_mul hs hh)
  rw [← pow_mul,← pow_add] at hu
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hu

theorem dyadic (hm : 8 ≤ m) : 8*(m+1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

theorem many (hk : 128 ≤ k) : 2*k+1 < (k^2).primeCounting := by
  let i := k/8
  have hi : 8 ≤ i := by unfold i; omega
  have he : k ≤ 2^i := le_trans (by unfold i; omega) (dyadic hi)
  have hh : k^2 ≤ 2^(2*i) := by
    rw [mul_comm 2 i,pow_mul]
    exact Nat.pow_le_pow_left he _
  have hn := enough (by positivity) hh
  have hm : 8*i ≤ k := Nat.mul_div_le k 8
  by_contra! h
  nlinarith [Nat.mul_le_mul_right (2*k+1) hm,Nat.mul_le_mul_left i h]

theorem labels (hk : 128 ≤ k) : ∃ P, Labels k P := by
  let S := (k^2).primesLE \ range (k+1)
  have hs : k ≤ S.card := by
    have hh := card_le_card_sdiff_add_card (s := (k^2).primesLE) (t := range (k+1))
    rw [Nat.primesLE_card_eq_primeCounting,card_range] at hh
    have := many hk
    unfold S
    omega
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  let P := fun i : ℕ => if h : i < S.card then e ⟨i,h⟩ else 0
  have he (i : ℕ) (hi : i ∈ Ico 1 k) : P i ∈ S := by
    have hm := (mem_Ico.mp hi).2.trans_le hs
    rw [show P i = e ⟨i,hm⟩ from dite_eq_left hm]
    exact S.orderEmbOfFin_mem rfl _
  refine ⟨P,⟨by omega,?_,?_,?_,?_⟩⟩
  · exact fun i hi => Nat.prime_of_mem_primesLE (mem_sdiff.mp (he i hi)).1
  · intro i hi
    have := (mem_sdiff.mp (he i hi)).2
    simpa [mem_range] using this
  · exact fun i hi => Nat.le_of_mem_primesLE (mem_sdiff.mp (he i hi)).1
  intro i hi j hj hh
  have ha := (mem_Ico.mp hi).2.trans_le hs
  have hb := (mem_Ico.mp hj).2.trans_le hs
  simp only [P,dite_eq_left ha,dite_eq_left hb] at hh
  exact congrArg Fin.val (e.injective hh)

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
