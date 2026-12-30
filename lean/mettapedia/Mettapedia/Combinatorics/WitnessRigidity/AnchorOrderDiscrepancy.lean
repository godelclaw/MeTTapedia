import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFrequency

/-!
# A uniform discrepancy bound for intervals and their divided subintervals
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

namespace Sieve

variable {S : Finset ℕ} {r p A B D W : ℕ}

theorem difference (hp : 0 < p) (A B : ℕ) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    |d*(((B/p:ℕ):ℝ)-((A/p:ℕ):ℝ)) - d*((B:ℝ)-A)/p| ≤ 1 := by
  obtain ⟨hl,hh⟩ := div_error hp A
  obtain ⟨hl',hh'⟩ := div_error hp B
  rw [mul_div_assoc,sub_div,← mul_sub,abs_mul,abs_of_nonneg hd]
  refine (mul_le_mul_of_nonneg_left ?_ hd).trans (show d*1 ≤ 1 by simpa)
  rw [abs_le]
  constructor <;> linarith

theorem discrepancy (hs : Primes S) (hab : A ≤ B) :
    |((kept S A B).card:ℝ) - density S*((B:ℝ)-A)| ≤ error S-1 := by
  induction S using Finset.induction_on generalizing A B with
  | empty =>
    have he : kept ∅ A B = Ioc A B := filter_true_of_mem fun _ _ _ h => (notMem_empty _ h).elim
    simp [he,density,error,Nat.cast_sub hab]
  | @insert p S hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hh : Primes S := fun q hq => hs q (mem_insert_of_mem hq)
    have hl := ih hh hab
    obtain ⟨hd,hu⟩ := bounds hh
    have hg := difference hp.pos A B hd hu
    have hm := ih hh (show A/p ≤ B/p from Nat.div_le_div_right hab)
    have he : ((kept (insert p S) A B).card:ℝ) + (kept S (A/p) (B/p)).card =
        (kept S A B).card := by exact_mod_cast count A B hh hp hn
    have hw : density (insert p S) = (1-1/(p:ℝ))*density S := prod_insert hn
    have hv : error (insert p S) = error S*2 := by rw [error,error,card_insert_of_notMem hn,pow_succ]
    rw [hw,hv,abs_le]
    rw [abs_le] at hg hm hl
    simp only [div_eq_mul_inv] at hg ⊢
    constructor <;> linarith

theorem divided_bound (hs : Primes S) (hab : A ≤ B) (hp : p.Prime) (hn : p ∉ S) :
    ((divs (kept S A B) p).card:ℝ) ≤ density S*((B:ℝ)-A)/p + error S := by
  rw [divided A B hs hp hn]
  have hm := discrepancy hs (show A/p ≤ B/p from Nat.div_le_div_right hab)
  have he := difference hp.pos A B (bounds hs).1 (bounds hs).2
  linarith [(abs_le.mp hm).2,(abs_le.mp he).2]

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
