import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderColumns

/-!
# A uniform count of large prime exclusions at each row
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

theorem factors (hn : 0 < n) (hb : n ≤ 2^D) : n.primeFactors.card ≤ D := by
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ _i ∈ n.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ i ∈ n.primeFactors, i := prod_le_prod' fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := hb

def excluded (B Y i : ℕ) :=
  (i.primeFactors.filter (Y < ·)).biUnion fun p => divs (Ioc (B-Y) B) p

theorem excluded_le (hy : Y ≤ B) (hn : 0 < n) (hb : n ≤ 2^D) : (excluded B Y n).card ≤ D := by
  unfold excluded
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g := fun _ => 1) ?_).trans ?_
  · intro p hp
    obtain ⟨hl,hu⟩ := mem_filter.mp hp
    exact sparse hy (Nat.prime_of_mem_primeFactors hl) hu
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
    (card_filter_le _ (Y < ·)).trans (factors hn hb)

def block (s : Finset ℕ) (B Y : ℕ) :=
  s.biUnion fun i => ({i} : Finset ℕ) ×ˢ excluded B Y i

theorem block_le (ha : A ≤ 2^D) (hy : Y ≤ B) (hs : S ⊆ Ioc (A-W) A) :
    (block S B Y).card ≤ S.card*D := by
  unfold block
  refine card_biUnion_le.trans ?_
  rw [← Nat.cast_id S.card,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [card_product,card_singleton,one_mul]
  have hl := mem_Ioc.mp (hs hi)
  exact excluded_le hy (Nat.zero_lt_of_lt hl.1) (hl.2.trans ha)

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
