import Mettapedia.Combinatorics.WitnessRigidity.ParityZero
import Mettapedia.Combinatorics.WitnessRigidity.ParitySeed

/-!
# Concentration with a quantitative cost for column dependencies

A step that pairs two outcomes uses one dimension at price one
half. Every other dimension has the smaller price given by Fourier
decay. The latter dimensions suffice as a seed for all the column
implications, regardless of the order of the two kinds of steps.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V B J : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J] {a : B → J → V}
  {t : ℕ}

noncomputable def factor (t : ℕ) := 2 * decayRate t

theorem factor_pos (t) : 0 < factor t := mul_pos (by norm_num) (decay_pos t)

theorem factor_lt (ht : 10 ≤ t) : factor t < 1 := by
  have le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 0.867) (by norm_num) ht
  unfold factor decayRate
  linarith

theorem reduction (many : t+2 ≤ Fintype.card J) (ht : 0 < t) (i : J)
    (gen : Submodule.span F (Set.range fun b => a b i) = ⊤)
    (pos : 0 < finrank F V) (z : V) :
    ∃ (U : Submodule F V) (c : ℕ), 0 < finrank F U ∧
      (𝔼 x, hit (randomSum a x = z)) ≤ ((1/2 : ℝ)^finrank F U * factor t ^ c) *
        (𝔼 x, hit (U.mkQ (randomSum a x) = U.mkQ z)) ∧
      ∀ D, Generates (fun b j => U.mkQ (a b j)) i D →
        ∃ T, Generates a i T ∧ finrank F T ≤ finrank F D + c := by
  by_cases nz : ∀ b, a b i ≠ 0 → ∀ j, a b j ≠ 0
  · obtain ⟨U,hu,best⟩ := select pos (score_bound many i gen nz)
    refine ⟨U,finrank F U,hu,?_,fun D h => ⟨_,h.pull,pull_rank U D⟩⟩
    rw [← mul_pow,factor,show (1/2:ℝ)*(2*decayRate t) = decayRate t by ring]
    exact reshift_bound a U ht best z
  push Not at nz
  obtain ⟨b,h,j,zero⟩ := nz
  refine ⟨Submodule.span F {a b i},0,by rw [finrank_span_singleton h]; decide,?_,?_⟩
  · simpa only [pow_zero,mul_one] using zero_bound h zero z
  intro D good
  refine good.lift fun W closed => Submodule.span_le.mpr ?_
  rintro _ (rfl : _ = _)
  exact closed b j (by rintro rfl; contradiction) (by rw [zero]; exact W.zero_mem)

theorem with_seed (many : t+2 ≤ Fintype.card J) (ht : 10 ≤ t) (i : J)
    (gen : Submodule.span F (Set.range fun b => a b i) = ⊤) (z : V) :
    ∃ D, Generates a i D ∧
      (𝔼 x, hit (randomSum a x = z)) ≤ (1/2 : ℝ)^finrank F V * factor t ^ finrank F D := by
  induction n : finrank F V using Nat.strong_induction_on generalizing V with
  | h r ih =>
    by_cases zero : r = 0
    · refine ⟨⊤,fun W le _ => eq_top_iff.mpr le,?_⟩
      rw [finrank_top,n,zero,pow_zero,pow_zero,mul_one]
      exact expect_le univ_nonempty fun x _ => by unfold hit; split <;> norm_num
    obtain ⟨U,c,pos,le,lift⟩ := reduction many (by omega) i gen (by omega) z
    have eq := U.finrank_quotient_add_finrank
    let d b j := U.mkQ (a b j)
    have all : Submodule.span F (Set.range fun b => d b i) = ⊤ := by
      change Submodule.span F (Set.range (U.mkQ ∘ fun b => a b i)) = ⊤
      rw [Set.range_comp,← Submodule.map_span,gen,Submodule.map_mkQ_eq_top,sup_top_eq]
    have lt : finrank F (V ⧸ U) < r := by omega
    obtain ⟨D,good,prob⟩ := ih _ lt all (U.mkQ z) rfl
    obtain ⟨T,ok,dim⟩ := lift D good
    have proj (x : B → Masks J) : U.mkQ (randomSum a x) = randomSum d x := by
      simp only [randomSum,map_sum,map_smul,d]
    simp_rw [proj] at le
    have p := factor_pos t
    refine ⟨T,ok,(le.trans (mul_le_mul_of_nonneg_left prob (by positivity))).trans ?_⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one p.le (factor_lt ht).le dim) (by positivity : 0 ≤ (1/2 : ℝ)^r))
    rw [show r = finrank F U + finrank F (V ⧸ U) by omega,pow_add,pow_add]
    ring

theorem concentration (many : t+2 ≤ Fintype.card J) (ht : 10 ≤ t) (i : J)
    (gen : Submodule.span F (Set.range fun b => a b i) = ⊤)
    {k : ℕ} (hard : ∀ D, Generates a i D → k ≤ finrank F D) (z : V) :
    (𝔼 x, hit (randomSum a x = z)) ≤ (1/2 : ℝ)^finrank F V * factor t ^ k := by
  obtain ⟨D,g,le⟩ := with_seed many ht i gen z
  exact le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (factor_pos t).le (factor_lt ht).le (hard D g)) (by positivity))

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
