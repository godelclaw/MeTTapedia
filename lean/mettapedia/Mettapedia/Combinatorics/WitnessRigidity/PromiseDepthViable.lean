import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthRandom
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthTail
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthExtensions

/-!
# Large live columns are necessary for depth-three promise majority
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

variable {B : K → Finset W} {k : K} {A H : ℝ}

/-- A top conjunction of DNFs sharing an arbitrary pool of signed terms. -/
def accepts (T : W → Pins I) (B : K → Finset W) (x : Bits I) :=
  ∀ k, DNF T (B k) x

def misses (x : Bits I) := (univ.filter fun i => x i = false).card

/-- Absolute budgets in ones on the low side and zeros on the high side. -/
structure Gap (T : W → Pins I) (B : K → Finset W) (A H : ℝ) : Prop where
  low : ∀ x, (weight x : ℝ) ≤ A → ¬ accepts T B x
  high : ∀ x, (misses x : ℝ) ≤ H → accepts T B x

omit [DecidableEq I] in
theorem misses_upper (s : Pins I) : misses (upper s) = zeros s := by
  simp [misses,zeros,level,upper_zero]

theorem few_fail (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : Gap T B A H)
    (hh : (zeros s : ℝ) + d + l ≤ H) (hv : ¬viable T B w l s k) :
    fail p T (B k) s ≤ (1-p^w)^d := by
  by_cases hn : ∃ x, Fits s x ∧ ¬ DNF T (B k) x
  · have hl := le_of_not_gt fun h => hv ⟨hn,h⟩
    refine tail hp hp' hl ?_
    intro q _ hq
    apply hg.high (upper q) _ k
    rw [misses_upper]
    exact le_trans (by exact_mod_cast hq.le : (zeros q : ℝ) ≤ (zeros s : ℝ)+d+l) hh
  apply mean_le (sample_law hp hp' _)
  intro x hx
  have he : DNF T (B k) x := Classical.byContradiction fun h => hn ⟨x,sample_fits hx,h⟩
  rw [hit_false (not_not.mpr he)]
  exact pow_nonneg (decays hp hp' w).1 _

variable [Fintype K]

theorem Gap.mean_low (hg : Gap T B A H) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Pins I) (ha : A ≤ Fintype.card I) :
    A ≤ (ones s : ℝ) + holes s*p + Fintype.card I * ∑ k, fail p T (B k) s := by
  let f (x : Bits I) := (weight x : ℝ) +
    Fintype.card I * ∑ k, hit (¬ DNF T (B k) x)
  have he (x : Bits I) : A ≤ f x := by
    have hu : 0 ≤ ∑ k, hit (¬DNF T (B k) x) := sum_nonneg fun _ _ => hit_nonneg _
    by_cases hw : (weight x : ℝ) ≤ A
    · have h := hg.low x hw
      unfold accepts at h
      push Not at h
      obtain ⟨k,hk⟩ := h
      have hh := single_le_sum (f := fun k => hit (¬DNF T (B k) x))
        (fun _ _ => hit_nonneg _) (mem_univ k)
      rw [hit_true hk] at hh
      exact ha.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hh).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    exact (le_of_not_ge hw).trans (le_add_of_nonneg_right (by positivity))
  have hl := mean_support (f := fun _ => A) (g := f) (sample_law hp hp' s) (fun x _ => he x)
  rw [mean_const (sample_law hp hp' s)] at hl
  unfold f at hl
  rwa [mean_add,expected_weight hp hp',mean_smul,mean_sum] at hl

theorem Gap.exists_viable (hg : Gap T B A H) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : A ≤ Fintype.card I) (hh : (zeros s : ℝ)+d+l ≤ H)
    (hl : (ones s : ℝ) + holes s*p +
      Fintype.card I * ((Fintype.card K : ℝ)*(1-p^w)^d) < A) :
    ∃ k, viable T B w l s k := by
  by_contra! h
  have hi := sum_le_sum (s := univ) (fun k _ => few_fail hp hp' hg hh (h k))
  rw [sum_const,card_univ,nsmul_eq_mul] at hi
  exact hl.not_ge ((hg.mean_low hp hp' s ha).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)) _))

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
