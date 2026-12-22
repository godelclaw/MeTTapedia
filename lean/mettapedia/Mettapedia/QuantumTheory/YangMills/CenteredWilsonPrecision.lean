import Mettapedia.QuantumTheory.YangMills.CenteredWilsonVariation
import Mettapedia.QuantumTheory.YangMills.CenteredTileMoments

/-!
# An all-depth upper bound on the precision of the generated Wilson law

The coefficient is determined before the periods and the fields.
The additive correction is uniform in the number of integrations if
the downward changes in concentration are bounded. Upward changes
are unrestricted.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall

open CenteredConnectors
open CenteredTileBound.Exchange (schedule)

def rate (p : ℝ) : ℕ → ℝ
  | 0 => 3/2
  | j+1 => rate p j / (rate p j + p^2)

def error (p C : ℝ) := p^2 * (6*C + 2*p) / (1-p^2)

variable {p C : ℝ}

theorem rate_pos (p : ℝ) (j : ℕ) : 0 < rate p j := by
  induction j with
  | zero => norm_num [rate]
  | succ j ih =>
    rw [rate]
    positivity

theorem rate_upper {p : ℝ} (hp : 0 < p) (j : ℕ) : rate p (j+1) < 1 := by
  have ha := rate_pos p j
  rw [rate,div_lt_iff₀ (by positivity)]
  nlinarith

theorem rate_lower (hp : 0 < p) (j : ℕ) : 1-p^2 < rate p j := by
  induction j with
  | zero => rw [rate]; nlinarith
  | succ j ih =>
    have ha := rate_pos p j
    rw [rate,lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos (sq_pos_of_ne_zero hp.ne') (sub_pos.mpr ih)]

theorem rate_reciprocal (p : ℝ) (j : ℕ) :
    (rate p j)⁻¹ = ∑ i ∈ range j, (p^2)^i + 2/3*(p^2)^j := by
  induction j with
  | zero => norm_num [rate]
  | succ j ih =>
    have ht := rate_pos p j
    rw [rate,inv_div,show (rate p j+p^2)/rate p j = 1+p^2*(rate p j)⁻¹ by field_simp]
    rw [ih,sum_range_succ',pow_succ]
    simp only [pow_zero,pow_succ',←mul_sum]
    ring

theorem error_nonneg (hp : 0 < p) (hu : p < 1) (hc : 0 ≤ C) :
    0 ≤ error p C :=
  div_nonneg (by positivity) (by nlinarith)

private theorem update (hp : 0 < p) (hu : p < 1) (hc : 0 ≤ C)
    (s : ℝ) (j : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ p ∧
      s*(1-p*a)^2 + (s*rate p j + 6*C + error p C + 2*p)*a^2 ≤
        s*rate p (j+1) + error p C := by
  have ht := rate_pos p j
  have hd : 1 < rate p j + p^2 := by linarith [rate_lower hp j]
  let a := p/(rate p j + p^2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hl : a ≤ p := div_le_self hp.le hd.le
  refine ⟨a,ha,hl,?_⟩
  have h1 : (1-p*a)^2 + rate p j*a^2 = rate p (j+1) := by
    rw [rate]
    dsimp only [a]
    field_simp
    ring
  have h2 : (6*C+error p C+2*p)*p^2 = error p C := by
    have := show 0 < 1-p^2 by nlinarith
    unfold error
    field_simp
    ring
  have hx := error_nonneg hp hu hc
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hl 2)
    (show 0 ≤ 6*C+error p C+2*p by positivity)
  linarith only [h2,h3,congrArg (s*·) h1]


/-- The concentrations are chronological. The actual schedule stores
the most recent kernel first. -/
def layers (k : ℕ) (s : ℕ → ℝ) (j : ℕ) : Schedule :=
  schedule k ((List.range j).reverse.map s)

theorem layers_succ (k : ℕ) (s : ℕ → ℝ) (j : ℕ) :
    layers k s (j+1) = (k,s j)::layers k s j := by
  simp [layers,schedule,List.range_succ]

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ} {β : ℝ} {s : ℕ → ℝ}

/-- The bound on the generated log density holds for every pair of
opposite simultaneous rotations in the entire field space. Neither
the result nor its induction hypothesis imposes a volume bound. -/
theorem generated (hk : 1 ≤ k) (hc : 0 ≤ C) (h0 : s 0 = 4*β)
    (j : ℕ) (hs : ∀ i ≤ j, 0 ≤ s i) (hd : ∀ i < j, s i ≤ s (i+1) + 4*C) :
    Variation univ (evolve β n (layers k s (j+1)))
      (s j * rate (fraction k) (j+1) + error (fraction k) C) := by
  have hp := fraction_pos k
  have hu : fraction k < 1 := by linarith [fraction_le hk]
  have he := error_nonneg hp hu hc
  induction j generalizing n with
  | zero =>
    have hb : 0 ≤ β := by linarith [hs 0 le_rfl]
    obtain ⟨a,ha,hh,ht⟩ := update hp hu hc (s 0) 0
    rw [layers_succ]
    have hK : 6*β ≤ s 0*rate (fraction k) 0 + 6*C + error (fraction k) C := by
      rw [h0,rate]
      linarith
    exact (((entry (n := n) hk hb).weaken hK).step
      (fun U => Real.exp_pos _) (by linarith) hk (hs 0 le_rfl) ha hh).weaken ht
  | succ j ih =>
    obtain ⟨a,ha,hh,ht⟩ := update hp hu hc (s (j+1)) (j+1)
    have hK : s j*rate (fraction k) (j+1) + error (fraction k) C ≤
        s (j+1)*rate (fraction k) (j+1) + 6*C + error (fraction k) C := by
      have ha' := rate_pos (fraction k) (j+1)
      linarith only [mul_le_mul_of_nonneg_right (hd j (by omega)) ha'.le,
        mul_le_mul_of_nonneg_left (rate_upper hp j).le hc,hc]
    have hv := ih (n := dilate k n) (fun i hi => hs i (by omega)) (fun i hi => hd i (by omega))
    have ht' := (hv.restrict (subset_univ (links k n))).weaken hK
    rw [layers_succ k s (j+1)]
    have hsj := hs (j+1) le_rfl
    have hr := rate_pos (fraction k) (j+1)
    exact (ht'.step (evolve_pos β (dilate k n) (layers k s (j+1))) (by positivity) hk hsj ha hh).weaken ht

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall
