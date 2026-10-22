import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Finite differences with uniform derivative bounds

The order-k forward difference with mesh `h` has norm at most
`abs(h)^k*M` if the order-k real derivative is uniformly bounded by `M`.
No number of samples or interval length enters the constant. Derivatives
commute with the difference and periodicity is retained.

A second elementary estimate sums all factorial bounds: if
`a*r^k<=B*k!` for every natural k, then `a*exp(r/2)<=2*B`.
This permits an exponential Fourier estimate without optimizing an integer
order or replacing a finite grid by an infinite-volume limit.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset Filter
open scoped Topology ContDiff
namespace Mettapedia.Analysis.FiniteDifferenceBounds
def difference (h : ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0=>f
  | k+1=>fun x=>difference h f k (x+h)-difference h f k x

lemma contDiff_difference (h : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (difference h f k) := by
  induction k with
  | zero=>exact hf
  | succ k ih=>
    exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

lemma deriv_difference (h : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    deriv (difference h f k)=difference h (deriv f) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    funext x
    have hg : Differentiable ℝ (difference h f k):=(contDiff_difference h f hf k).differentiable (by simp)
    have hgshift : DifferentiableAt ℝ (fun y=>difference h f k (y+h)) x:=by fun_prop
    rw [difference,deriv_fun_sub hgshift (hg x),deriv_comp_add_const,ih]
    rfl

theorem difference_norm_le (h : ℝ) (k : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (M : ℝ) (hb : ∀x,‖iteratedDeriv k f x‖≤M) (x : ℝ) :
    ‖difference h f k x‖≤|h|^k*M := by
  induction k generalizing f x with
  | zero=>simpa only [difference,pow_zero,one_mul,iteratedDeriv_zero] using hb x
  | succ k ih=>
    have hdf : ContDiff ℝ ∞ (deriv f):=(contDiff_infty_iff_deriv.mp hf).2
    have hdb (y : ℝ) : ‖iteratedDeriv k (deriv f) y‖≤M:=by simpa only [iteratedDeriv_succ'] using hb y
    have hder (y : ℝ) : ‖deriv (difference h f k) y‖≤|h|^k*M := by
      rw [deriv_difference h f hf]
      exact ih (deriv f) hdf hdb y
    have hmean:=Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y (_ : y∈(Set.univ : Set ℝ))=>(contDiff_difference h f hf k).differentiable (by simp) y)
      (fun y _=>hder y) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ x) (Set.mem_univ (x+h))
    rw [add_sub_cancel_left,Real.norm_eq_abs] at hmean
    change ‖difference h f k (x+h)-difference h f k x‖≤_
    calc
      _≤(|h|^k*M)*|h|:=hmean
      _=|h|^(k+1)*M:=by ring

lemma difference_periodic {T : ℝ} {f : ℝ → ℂ} (hf : Function.Periodic f T) (h : ℝ) (k : ℕ) :
    Function.Periodic (difference h f k) T := by
  induction k with
  | zero=>exact hf
  | succ k ih=>
    intro x
    change difference h f k (x+T+h)-difference h f k (x+T)=_
    rw [show x+T+h=(x+h)+T by ring,ih,ih]
    rfl

theorem factorial_bounds_exp_weight (a B r : ℝ)
    (hb : ∀k : ℕ,a*r^k≤B*(k.factorial:ℝ)) :
    a*Real.exp (r/2)≤2*B := by
  have hs : HasSum (fun k : ℕ=>(r/2)^k/(k.factorial:ℝ)) (Real.exp (r/2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (r/2)
  have hg : HasSum (fun k : ℕ=>(1/2:ℝ)^k) 2 := by
    have h:=hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)
    norm_num only [show (1-(1/2:ℝ))⁻¹=2 by norm_num] at h
    exact h
  have ha:=hs.mul_left a
  have hB:=hg.mul_left B
  have hle:=ha.summable.tsum_le_tsum (fun k=>show a*((r/2)^k/(k.factorial:ℝ))≤B*(1/2:ℝ)^k from by
    have hk : (0:ℝ)<k.factorial:=by exact_mod_cast Nat.factorial_pos k
    calc
      _=(a*r^k/(k.factorial:ℝ))*(1/2:ℝ)^k:=by simp only [div_eq_mul_inv,one_mul];ring
      _≤B*(1/2:ℝ)^k:=mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mpr (hb k)) (by positivity)) hB.summable
  rw [ha.tsum_eq,hB.tsum_eq] at hle
  linarith

theorem factorial_bounds_exp_decay (a B r : ℝ)
    (hb : ∀k : ℕ,a*r^k≤B*(k.factorial:ℝ)) :
    a≤2*B*Real.exp (-r/2) := by
  have hh:=factorial_bounds_exp_weight a B r hb
  calc
    a=(a*Real.exp (r/2))*Real.exp (-r/2):=by rw [mul_assoc,←Real.exp_add];ring_nf;simp
    _≤2*B*Real.exp (-r/2):=mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)

#print axioms difference_norm_le
#print axioms factorial_bounds_exp_decay

end Mettapedia.Analysis.FiniteDifferenceBounds
