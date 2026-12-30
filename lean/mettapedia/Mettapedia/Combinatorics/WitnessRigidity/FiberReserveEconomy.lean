import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveCount

/-!
# State cost of the compiled cover
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section


variable {I A B : Type} [Fintype I] [AddCancelCommMonoid B] {G : I → I → Prop}
variable {side : I → Bool} {v : A → I → B} {a : A → B} {l h q b : ℕ}
variable {Q : A → Type} {P : ∀ j, Machine I (Q j)}

variable {D n w : ℕ}

theorem bill (hn : 6*(n+1) ≤ 2^l) (hh : 3*h ≤ l) (hq : q ≤ 2^l) (hw : w ≤ 2^h) :
    volume n (q*3^h+1) * w ≤ 2^(3*l+1) := by
  let c := 2^(l+2*h)
  have hc : q*3^h ≤ c := by
    unfold c
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul hq (Nat.pow_le_pow_left (by decide) _)
  have hc' : 1 ≤ c := Nat.one_le_two_pow
  calc
    _ ≤ (6*(n+1)*c) * 2^h := by
      refine Nat.mul_le_mul ?_ hw
      unfold volume
      nlinarith [Nat.mul_le_mul_right (2*n+1) hc,
        Nat.mul_le_mul_right (n+1) hc']
    _ ≤ (2^l*c) * 2^h := by gcongr
    _ ≤ _ := by
      unfold c
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable [Fintype A] [∀ j, Fintype (Q j)]

theorem lower (hd : 0 < D) (hn : (12*D)*D ≤ Fintype.card I)
    (hh : h*divisor D ≤ Fintype.card I)
    (hg : Hard G side (Fintype.card I / D)) (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hc : Covers G (fun j => cell (v j) (a j)) (fun j => Wins (P j)))
    (hp : ∀ j, On (P j) (cell (v j) (a j))) (hf : ∀ j, Family (P j) (v j) (a j) h)
    (hw : ∀ j, Width (cell (v j) (a j)) (2^h)) (hl : Fintype.card A ≤ 2^h) :
    ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j) := by
  have hn' := Nat.le_mul_of_pos_right (12*D) hd
  have ht := (Nat.mul_le_mul_right _ hl).trans_lt (toll hd (by omega) hh)
  obtain ⟨j,hj⟩ := tradeoff hg hs ha hc hp hf hw ht
  refine ⟨j,lt_of_not_ge fun hq => hj.not_ge (bill (pay hd hn) ?_ hq le_rfl)⟩
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [mul_comm 3,mul_assoc]
  exact (Nat.mul_le_mul_left h (show 3*D ≤ divisor D by unfold divisor; nlinarith)).trans hh

omit [Fintype A] [∀ j, Fintype (Q j)] in
theorem small (v : I → B) (a : B) (hb : ∀ S, (forms v S).card ≤ 2^h) :
    Width (cell v a) (2^h) := fun U => (prefix_bound v (· = a) U).trans (hb _)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
