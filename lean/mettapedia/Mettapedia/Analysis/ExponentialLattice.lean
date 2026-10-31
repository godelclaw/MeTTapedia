import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exponential envelopes on integer lattices

Coordinate decay implies decay in the sum of the absolute coordinates.
The resulting lattice kernels have an explicit product formula. Weighted
absolute sums and tails are controlled by constants fixed before the
coefficient family. The tail estimate keeps a separate exponential margin.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter
open scoped Topology
namespace Mettapedia.Analysis.ExponentialLattice

def length {d : ℕ} (k : Fin d → ℤ) : ℕ :=∑i,(k i).natAbs

theorem coordinate_decay_to_length {d : ℕ} (hd : 0<d) (c : (Fin d → ℤ) → ℂ)
    {M η : ℝ} (hM : 0≤M) (hη : 0≤η)
    (h : ∀k i,‖c k‖≤M*Real.exp (-η*(k i).natAbs)) (k : Fin d → ℤ) :
    ‖c k‖≤M*Real.exp (-(η/d)*(length k:ℝ)) := by
  obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_sup (univ : Finset (Fin d))
    (by exact ⟨⟨0,hd⟩,mem_univ _⟩) (fun i=>(k i).natAbs)
  have hs : length k≤d*(k i).natAbs := by
    calc
      _≤∑j : Fin d,(k i).natAbs :=sum_le_sum (fun j hj=>by
        rw [←he];exact le_sup (f:=fun i=>(k i).natAbs) hj)
      _=_:=by simp
  have hd' : (0:ℝ)<d :=by exact_mod_cast hd
  have hs' : (length k:ℝ)≤(d:ℝ)*(k i).natAbs :=by exact_mod_cast hs
  apply (h k i).trans
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.exp_le_exp.mpr
  have hh : (length k:ℝ)/(d:ℝ)≤(k i).natAbs :=(div_le_iff₀ hd').mpr (by nlinarith)
  have hh':=mul_le_mul_of_nonneg_left hh hη
  calc
    -η*(k i).natAbs≤ -(η*((length k:ℝ)/d)) :=by simpa only [neg_mul] using neg_le_neg hh'
    _= -(η/d)*(length k:ℝ) :=by ring

def kernel (η : ℝ) (z : ℤ) : ℝ:=Real.exp (-η*(z.natAbs:ℝ))

theorem kernel_eq_pow (η : ℝ) (z : ℤ) : kernel η z=Real.exp (-η)^z.natAbs := by
  rw [kernel,←Real.exp_nat_mul]
  congr 1;ring

theorem hasSum_kernel {η : ℝ} (hη : 0<η) :
    HasSum (kernel η) ((1+Real.exp (-η))/(1-Real.exp (-η))) := by
  have hr0 : 0≤Real.exp (-η):=(Real.exp_pos _).le
  have hr : Real.exp (-η)<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have hh:=hasSum_geometric_of_lt_one hr0 hr
  have hn : HasSum (fun n : ℕ=>kernel η n) (1-Real.exp (-η))⁻¹ := by
    simpa only [kernel_eq_pow,Int.natAbs_natCast] using hh
  have hm : HasSum (fun n : ℕ=>kernel η (-(n+1:ℤ)))
      (Real.exp (-η)*(1-Real.exp (-η))⁻¹) := by
    have he : (fun n : ℕ=>kernel η (-(n+1:ℤ)))=(fun n : ℕ=>Real.exp (-η)*Real.exp (-η)^n) := by
      funext n
      simp only [kernel_eq_pow,Int.natAbs_neg,show (n:ℤ)+1=((n+1:ℕ):ℤ) by omega,Int.natAbs_natCast]
      rw [pow_succ];ring
    rw [he]
    exact hh.mul_left _
  have he : (1+Real.exp (-η))/(1-Real.exp (-η))=(1-Real.exp (-η))⁻¹+Real.exp (-η)*(1-Real.exp (-η))⁻¹ :=by ring
  rw [he]
  exact hn.of_nat_of_neg_add_one hm

theorem summable_kernel {η : ℝ} (hη : 0<η) : Summable (kernel η):=
  (hasSum_kernel hη).summable

theorem tsum_kernel {η : ℝ} (hη : 0<η) :
    ∑'z,kernel η z=(1+Real.exp (-η))/(1-Real.exp (-η)) :=(hasSum_kernel hη).tsum_eq

lemma summable_product {a : ℤ → ℝ} (h0 : ∀z,0≤a z) (ha : Summable a) :
    ∀d : ℕ,Summable (fun k : Fin d → ℤ=>∏i,a (k i))
  | 0=>Summable.of_finite
  | d+1=>by
    have hh:=Summable.mul_of_nonneg ha (summable_product h0 ha d) h0
      (fun k=>Finset.prod_nonneg (fun i _=>h0 (k i)))
    rw [←(Fin.consEquiv fun _ : Fin (d+1)=>ℤ).summable_iff]
    refine hh.congr (fun p=>?_)
    simp [Fin.consEquiv,Fin.prod_univ_succ]

lemma tsum_product {a : ℤ → ℝ} (h0 : ∀z,0≤a z) (ha : Summable a) :
    ∀d : ℕ,(∑'k : Fin d → ℤ,∏i,a (k i))=(∑'z,a z)^d
  | 0=>by simp
  | d+1=>by
    have hh:=Summable.mul_of_nonneg ha (summable_product h0 ha d) h0
      (fun k=>Finset.prod_nonneg (fun i _=>h0 (k i)))
    rw [←(Fin.consEquiv fun _ : Fin (d+1)=>ℤ).tsum_eq]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [←ha.tsum_mul_tsum (summable_product h0 ha d) hh,tsum_product h0 ha d,pow_succ]
    ring

theorem summable_length_kernel {η : ℝ} (hη : 0<η) (d : ℕ) :
    Summable (fun k : Fin d → ℤ=>Real.exp (-η*(length k:ℝ))) := by
  convert summable_product (a:=kernel η) (fun z=>(Real.exp_pos _).le) (summable_kernel hη) d using 1
  funext k
  simp only [length,Nat.cast_sum,kernel,Finset.mul_sum,Real.exp_sum]

theorem tsum_length_kernel {η : ℝ} (hη : 0<η) (d : ℕ) :
    (∑'k : Fin d → ℤ,Real.exp (-η*(length k:ℝ)))=
      ((1+Real.exp (-η))/(1-Real.exp (-η)))^d := by
  rw [←tsum_kernel hη,←tsum_product (a:=kernel η) (fun z=>(Real.exp_pos _).le) (summable_kernel hη) d]
  congr 1
  funext k
  simp only [length,Nat.cast_sum,kernel,Finset.mul_sum,Real.exp_sum]


def budget (d : ℕ) (η : ℝ) : ℝ:=((1+Real.exp (-η))/(1-Real.exp (-η)))^d

theorem weighted_majorant {d : ℕ} (c : (Fin d → ℤ) → ℂ) {M η ζ : ℝ}
    (_hM : 0≤M) (h : ∀k,‖c k‖≤M*Real.exp (-(η+ζ)*(length k:ℝ))) (k : Fin d → ℤ) :
    Real.exp (ζ*(length k:ℝ))*‖c k‖≤M*Real.exp (-η*(length k:ℝ)) := by
  calc
    _≤Real.exp (ζ*(length k:ℝ))*(M*Real.exp (-(η+ζ)*(length k:ℝ))) :=
      mul_le_mul_of_nonneg_left (h k) (Real.exp_pos _).le
    _=M*Real.exp (-η*(length k:ℝ)) :=by rw [←mul_assoc,mul_comm _ M,mul_assoc,←Real.exp_add];congr 2;ring

theorem summable_weighted {d : ℕ} (c : (Fin d → ℤ) → ℂ) {M η ζ : ℝ}
    (hM : 0≤M) (hη : 0<η) (h : ∀k,‖c k‖≤M*Real.exp (-(η+ζ)*(length k:ℝ))) :
    Summable (fun k=>Real.exp (ζ*(length k:ℝ))*‖c k‖) :=
  Summable.of_nonneg_of_le (fun k=>by positivity) (weighted_majorant c hM h)
    ((summable_length_kernel hη d).mul_left M)

theorem tsum_weighted_le {d : ℕ} (c : (Fin d → ℤ) → ℂ) {M η ζ : ℝ}
    (hM : 0≤M) (hη : 0<η) (h : ∀k,‖c k‖≤M*Real.exp (-(η+ζ)*(length k:ℝ))) :
    (∑'k,Real.exp (ζ*(length k:ℝ))*‖c k‖)≤M*budget d η := by
  calc
    _≤∑'k,M*Real.exp (-η*(length k:ℝ)) :=Summable.tsum_le_tsum (weighted_majorant c hM h)
      (summable_weighted c hM hη h) ((summable_length_kernel hη d).mul_left M)
    _=M*budget d η :=by rw [tsum_mul_left,tsum_length_kernel hη];rfl

def tail {d : ℕ} (c : (Fin d → ℤ) → ℂ) (ζ : ℝ) (N : ℕ) (k : Fin d → ℤ) : ℝ:=
  if N≤length k then Real.exp (ζ*(length k:ℝ))*‖c k‖ else 0

theorem tail_majorant {d : ℕ} (c : (Fin d → ℤ) → ℂ) {M η ζ r : ℝ}
    (hM : 0≤M) (hr : 0≤r) (h : ∀k,‖c k‖≤M*Real.exp (-(η+ζ+r)*(length k:ℝ)))
    (N : ℕ) (k : Fin d → ℤ) :
    tail c ζ N k≤(M*Real.exp (-r*(N:ℝ)))*Real.exp (-η*(length k:ℝ)) := by
  unfold tail
  split_ifs with hk
  · have h' (v : Fin d → ℤ) : ‖c v‖≤M*Real.exp (-((η+r)+ζ)*(length v:ℝ)) :=by
      rw [show (η+r)+ζ=η+ζ+r by ring]
      exact h v
    have hm:=weighted_majorant c hM (η:=η+r) (ζ:=ζ) h' k
    apply hm.trans
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    have hk' : (N:ℝ)≤(length k:ℝ) :=by exact_mod_cast hk
    nlinarith
  · positivity

theorem summable_tail {d : ℕ} (c : (Fin d → ℤ) → ℂ) {M η ζ r : ℝ}
    (hM : 0≤M) (hη : 0<η) (hr : 0≤r)
    (h : ∀k,‖c k‖≤M*Real.exp (-(η+ζ+r)*(length k:ℝ))) (N : ℕ) :
    Summable (tail c ζ N) :=
  Summable.of_nonneg_of_le (fun k=>by unfold tail;split_ifs <;> positivity)
    (tail_majorant c hM hr h N)
    ((summable_length_kernel hη d).mul_left (M*Real.exp (-r*(N:ℝ))))

theorem tsum_tail_le {d : ℕ} (c : (Fin d → ℤ) → ℂ) {M η ζ r : ℝ}
    (hM : 0≤M) (hη : 0<η) (hr : 0≤r)
    (h : ∀k,‖c k‖≤M*Real.exp (-(η+ζ+r)*(length k:ℝ))) (N : ℕ) :
    (∑'k,tail c ζ N k)≤(M*budget d η)*Real.exp (-r*(N:ℝ)) := by
  calc
    _≤∑'k,(M*Real.exp (-r*(N:ℝ)))*Real.exp (-η*(length k:ℝ)) :=
      Summable.tsum_le_tsum (tail_majorant c hM hr h N) (summable_tail c hM hη hr h N)
        ((summable_length_kernel hη d).mul_left (M*Real.exp (-r*(N:ℝ))))
    _=(M*budget d η)*Real.exp (-r*(N:ℝ)) :=by rw [tsum_mul_left,tsum_length_kernel hη];unfold budget;ring

end Mettapedia.Analysis.ExponentialLattice
