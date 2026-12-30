import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDecay

/-!
# Counting forbidden columns of a short interval by individual primes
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

theorem column_bound (hy : Y ≤ B) (hp : p.Prime) :
    ((divs (Ioc (B-Y) B) p).card:ℝ) ≤ Y/(p:ℝ)+1 := by
  have he : kept ∅ (B-Y) B = Ioc (B-Y) B :=
    filter_true_of_mem fun _ _ _ h => (notMem_empty _ h).elim
  have hd := divided_bound (S := ∅) (fun _ h => (notMem_empty _ h).elim)
    (Nat.sub_le B Y) hp (notMem_empty _)
  rw [he,Nat.cast_sub hy] at hd
  simpa [density,error] using hd

theorem short (hy : Y ≤ B) (hp : p.Prime) (hl : p ≤ Y) :
    ((divs (Ioc (B-Y) B) p).card:ℝ) ≤ 2*Y/(p:ℝ) := by
  have hn : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hh : (1:ℝ) ≤ Y/(p:ℝ) := (one_le_div hn).mpr (by exact_mod_cast hl)
  exact (column_bound hy hp).trans (by rw [mul_div_assoc]; linarith)

theorem sparse (hy : Y ≤ B) (hp : p.Prime) (hl : Y < p) :
    (divs (Ioc (B-Y) B) p).card ≤ 1 := by
  have hn : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hh : (Y:ℝ)/p < 1 := (div_lt_one hn).mpr (by exact_mod_cast hl)
  have he : ((divs (Ioc (B-Y) B) p).card:ℝ) < 2 := by linarith [column_bound hy hp]
  have : (divs (Ioc (B-Y) B) p).card < 2 := by exact_mod_cast he
  omega

theorem middle (ha : W ≤ A) (hb : Y ≤ B) (hr : 0 < r) (hy : Y ≤ 2^m) :
    (∑ p ∈ (Ioc r Y).filter Nat.Prime,
      ((divs (kept r.primesLE (A-W) A) p).card:ℝ) * (divs (Ioc (B-Y) B) p).card) ≤
      density r.primesLE * W * (2*Y) * (1/(r:ℝ)) + error r.primesLE * (2*Y) * (m+1) := by
  let S := (Ioc r Y).filter Nat.Prime
  let d := density r.primesLE
  let E := error r.primesLE
  have hd : 0 ≤ d := (bounds (primes _)).1
  have he : 0 ≤ E := by unfold E error; positivity
  obtain ⟨hl,hu⟩ := medium_tail hr hy (filter_subset Nat.Prime (Ioc r Y))
  calc
    _ ≤ ∑ p ∈ S, (d*W*(2*Y)*(1/(p:ℝ)^2) + E*(2*Y)*(1/(p:ℝ))) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_Ioc.mp hi
      have hn : p ∉ Nat.primesLE r := fun he => hi.not_ge (Nat.le_of_mem_primesLE he)
      have hh := divided_bound (primes _) (Nat.sub_le A W) hp hn
      rw [Nat.cast_sub ha,sub_sub_cancel] at hh
      refine (mul_le_mul hh (short hb hp hj) (by positivity)
        (by change 0 ≤ d*W/(p:ℝ)+E; positivity)).trans_eq ?_
      change (d*W/(p:ℝ)+E)*(2*Y/(p:ℝ)) = _
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_le_mul_of_nonneg_left hu (by positivity))

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
