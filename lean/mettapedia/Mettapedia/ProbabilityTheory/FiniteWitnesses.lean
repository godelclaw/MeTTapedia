import Mettapedia.ProbabilityTheory.ConditionalMoments
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mettapedia.Combinatorics.PolymerGas.ConnectedCount

/-!
# Exponential tails through finite local witnesses

Joint tail bounds propagate through a finite witness relation with explicit
losses for witness choices and overlap. Connected-set counting then gives a
geometric series. None of these estimates requires independent events.
-/

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Finset
open scoped Classical BigOperators
namespace Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- Summing local nonnegative sources costs their maximal incidence. -/
lemma sum_neighborhoods_le_incidence {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (N : V → Finset W) (f : W → ℝ) (hf : ∀w,0≤f w) {D : ℕ}
    (hD : ∀w,Fintype.card {v : V // w∈N v}≤D) (S : Finset V) :
    (∑v∈S,∑w∈N v,f w)≤(D:ℝ)*(∑w∈S.biUnion N,f w) := by
  let T := S.biUnion N
  have he (v : V) (hv : v∈S) :
      (∑w∈N v,f w)=∑w∈T,if w∈N v then f w else 0 := by
    calc
      _ =∑w∈N v,if w∈N v then f w else 0 := by
        apply Finset.sum_congr rfl
        intro w hw
        simp only [ite_eq_left hw]
      _ = _ := Finset.sum_subset (fun w hw => Finset.mem_biUnion.mpr ⟨v,hv,hw⟩)
        (fun w _ hw => by simp only [ite_eq_right hw])
  calc
    _ =∑v∈S,∑w∈T,if w∈N v then f w else 0 := Finset.sum_congr rfl he
    _ ≤∑v : V,∑w∈T,if w∈N v then f w else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro v _ _
      apply Finset.sum_nonneg
      intro w hw
      split_ifs
      · exact hf w
      · exact le_rfl
    _ =∑w∈T,∑v : V,if w∈N v then f w else 0 := Finset.sum_comm
    _ ≤∑w∈T,(D:ℝ)*f w := by
      apply Finset.sum_le_sum
      intro w hw
      simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hf w)
      exact_mod_cast (show (Finset.univ.filter (fun v => w∈N v)).card≤D by
        simpa only [Fintype.card_subtype] using hD w)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A nonnegative coupling matrix is controlled by its row and column masses. -/
lemma sum_bilinear_le_row_col {I J : Type*} (A : Finset I) (B : Finset J)
    (a : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) {c : ℝ}
    (ha : ∀i∈A,∀j∈B,0≤a i j)
    (hr : ∀i∈A,∑j∈B,a i j≤c) (hc : ∀j∈B,∑i∈A,a i j≤c) :
    (∑i∈A,∑j∈B,a i j*x i*y j)≤(c/2)*((∑i∈A,(x i)^2)+(∑j∈B,(y j)^2)) := by
  have h (i : I) (hi : i∈A) (j : J) (hj : j∈B) :
      a i j*x i*y j≤(a i j*(x i)^2+a i j*(y j)^2)/2 := by
    have hsq : 2*x i*y j≤(x i)^2+(y j)^2 := by nlinarith [sq_nonneg (x i-y j)]
    have hm := mul_le_mul_of_nonneg_left hsq (ha i hi j hj)
    nlinarith
  calc
    _ ≤∑i∈A,∑j∈B,(a i j*(x i)^2+a i j*(y j)^2)/2 :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => h i hi j hj))
    _ = ((∑i∈A,(∑j∈B,a i j)*(x i)^2)+(∑j∈B,(∑i∈A,a i j)*(y j)^2))/2 := by
      have hs : (∑i∈A,∑j∈B,a i j*(y j)^2)=(∑j∈B,∑i∈A,a i j*(y j)^2) := Finset.sum_comm
      simpa only [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_mul] using
        congrArg (fun z => ((∑i∈A,∑j∈B,a i j*(x i)^2)+z)/2) hs
    _ ≤((∑i∈A,c*(x i)^2)+(∑j∈B,c*(y j)^2))/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      · exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _))
      · exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _))
    _ =_ := by rw [←Finset.mul_sum,←Finset.mul_sum];ring



lemma abs_exp_sub_one_le_exp_abs_sub_one (z : ℝ) :
    |Real.exp z-1|≤Real.exp |z|-1 := by
  by_cases hz : 0≤z
  · rw [abs_of_nonneg hz,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz))]
  · have hz' : z≤0 := le_of_not_ge hz
    rw [abs_of_nonpos hz',abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hz'))]
    linarith [Real.add_one_le_exp z,Real.add_one_le_exp (-z)]

lemma abs_exp_mul_sub_one_le_exp_abs_sub_one {σ : ℝ} (hσ : |σ|≤1) (z : ℝ) :
    |Real.exp (σ*z)-1|≤Real.exp |z|-1 := by
  apply (abs_exp_sub_one_le_exp_abs_sub_one _).trans
  apply sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ (abs_nonneg z)


lemma abs_exp_sub_one_le_abs_mul_exp_abs (z : ℝ) : |Real.exp z-1|≤|z| *Real.exp |z| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 1
  norm_num only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one] at h
  exact_mod_cast h

/-- A small source pays the full nonlinear exponential remainder. -/
lemma abs_exp_sub_one_le_source {z a t x : ℝ} (ha : 0≤a) (ht : 0<t)
    (hat : a≤t/2) (hx : 0≤x) (hz : |z|≤a*x) :
    |Real.exp z-1|≤(2*a/t)*Real.exp (t*x) := by
  have hbase := abs_exp_sub_one_le_abs_mul_exp_abs z
  have hax : a*x≤(t/2)*x := mul_le_mul_of_nonneg_right hat hx
  have hlin : (t/2)*x≤Real.exp ((t/2)*x) := (Real.add_one_le_exp _).trans' (by linarith)
  have hxexp : x≤(2/t)*Real.exp ((t/2)*x) := by
    apply (mul_le_mul_of_nonneg_left hlin (show 0≤2/t by positivity)).trans_eq' ?_
    field_simp
  apply hbase.trans
  calc
    _ ≤(a*x)*Real.exp ((t/2)*x) :=
      mul_le_mul hz (Real.exp_le_exp.mpr (hz.trans hax)) (Real.exp_nonneg _) (mul_nonneg ha hx)
    _ ≤(a*((2/t)*Real.exp ((t/2)*x)))*Real.exp ((t/2)*x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxexp ha) (Real.exp_nonneg _)
    _ = (2*a/t)*(Real.exp ((t/2)*x)*Real.exp ((t/2)*x)) := by ring
    _ = _ := by rw [←Real.exp_add];congr 2;ring

/-- A finite product of nonlinear remainders uses one shared source budget.
Only the incidence count is used; the factors need not be independent. -/
lemma prod_exp_sub_one_le_source {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    (N : I → Finset W) (a z : I → ℝ) (x : W → ℝ) (hx : ∀w,0≤x w)
    {D : ℕ} (hD : 0<D) (hinc : ∀w,Fintype.card {i : I // w∈N i}≤D)
    {t : ℝ} (ht : 0<t) (ha : ∀i,0≤a i) (hat : ∀i,a i≤t/(2*D))
    (hz : ∀i,|z i|≤a i*(∑w∈N i,x w)) :
    (∏i : I,|Real.exp (z i)-1|)≤
      (∏i : I,(2*D*a i/t))*Real.exp (t*(∑w∈Finset.univ.biUnion N,x w)) := by
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hi (i : I) : |Real.exp (z i)-1|≤
      (2*D*a i/t)*Real.exp ((t/D)*(∑w∈N i,x w)) := by
    have h := abs_exp_sub_one_le_source (ha i) (div_pos ht hDr)
      (show a i≤(t/D)/2 by convert hat i using 1;ring)
      (Finset.sum_nonneg (fun w _ => hx w)) (hz i)
    convert h using 1;field_simp
  have hp : 0≤∏i : I,(2*D*a i/t) :=
    Finset.prod_nonneg (fun i _ => div_nonneg (mul_nonneg (by positivity) (ha i)) ht.le)
  apply (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hi i)).trans
  rw [Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left
    (sum_neighborhoods_le_incidence N x hx hinc Finset.univ) (div_pos ht hDr).le).trans_eq
  field_simp

/-! ## Weighted incidence budgets -/

lemma prod_sum_le_incidence_factorials {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    (N : I → Finset W) (hN : ∀i,(N i).Nonempty) {M : ℕ} (hcard : ∀i,(N i).card≤M)
    (x : W → ℝ) (hx : ∀w,0≤x w) {t : ℝ} (ht : 0<t) :
    (∏i : I,∑w∈N i,x w)≤
      ((M:ℝ)/t)^(Fintype.card I)*
        (∏w∈Finset.univ.biUnion N,((Fintype.card {i : I // w∈N i}).factorial:ℝ))*
        Real.exp (t*(∑w∈Finset.univ.biUnion N,x w)) := by
  choose f hfin hfmax using fun i => Finset.exists_max_image (N i) x (hN i)
  let U := Finset.univ.biUnion N
  have hfU (i : I) : f i∈U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hfin i⟩
  have hi (i : I) : (∑w∈N i,x w)≤((M:ℝ)/t)*(t*x (f i)) := by
    calc
      _ ≤∑_w∈N i,x (f i) := Finset.sum_le_sum (fun w hw => hfmax i w hw)
      _ =((N i).card:ℝ)*x (f i) := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤(M:ℝ)*x (f i) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (hx _)
      _ =_ := by field_simp
  have hprod : (∏i : I,t*x (f i))=
      ∏w∈U,(t*x w)^((Finset.univ.filter (fun i : I => f i=w)).card) := by
    have h := Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := U) (g := f)
      (fun i _ => hfU i) (fun w => t*x w)
    simpa only [Finset.prod_const] using h.symm
  have hpow (w : W) : (t*x w)^((Finset.univ.filter (fun i : I => f i=w)).card)≤
      ((Fintype.card {i : I // w∈N i}).factorial:ℝ)*Real.exp (t*x w) := by
    let m := (Finset.univ.filter (fun i : I => f i=w)).card
    have hm : m≤Fintype.card {i : I // w∈N i} := by
      rw [Fintype.card_subtype]
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [←(Finset.mem_filter.mp hi).2]
      exact hfin i
    have h := (div_le_iff₀ (by positivity : (0:ℝ)<m.factorial)).mp
      (Real.pow_div_factorial_le_exp (t*x w) (mul_nonneg ht.le (hx w)) m)
    apply h.trans
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact_mod_cast Nat.factorial_le hm
  have hp : (∏i : I,t*x (f i))≤
      (∏w∈U,((Fintype.card {i : I // w∈N i}).factorial:ℝ))*Real.exp (t*(∑w∈U,x w)) := by
    rw [hprod]
    apply (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (mul_nonneg ht.le (hx w)) _) (fun w _ => hpow w)).trans_eq
    rw [Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum]
  apply (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun w _ => hx w)) (fun i _ => hi i)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  apply (mul_le_mul_of_nonneg_left hp (pow_nonneg (by positivity) _)).trans_eq
  ring

lemma sum_weighted_neighborhoods_le {I W : Type*} [Fintype I] [DecidableEq W]
    (N : I → Finset W) (a : I → ℝ) (x : W → ℝ) (hx : ∀w,0≤x w)
    {c : ℝ} (hcharge : ∀w∈Finset.univ.biUnion N,(∑i : I,if w∈N i then a i else 0)≤c) :
    (∑i : I,a i*(∑w∈N i,x w))≤c*(∑w∈Finset.univ.biUnion N,x w) := by
  let U := Finset.univ.biUnion N
  have he (i : I) : (∑w∈N i,x w)=∑w∈U,if w∈N i then x w else 0 := by
    calc
      _ =∑w∈N i,if w∈N i then x w else 0 :=
        Finset.sum_congr rfl (fun w hw => by rw [ite_eq_left hw])
      _ =_ := Finset.sum_subset (fun w hw => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hw⟩)
        (fun w _ hw => by rw [ite_eq_right hw])
  conv_lhs => simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ =∑w∈U,(∑i : I,if w∈N i then a i else 0)*x w := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
    _ ≤∑w∈U,c*x w := Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_right (hcharge w hw) (hx w))
    _ =_ := (Finset.mul_sum _ _ _).symm

lemma prod_exp_sub_one_le_weighted_source {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    (N : I → Finset W) (hN : ∀i,(N i).Nonempty) {M : ℕ} (hcard : ∀i,(N i).card≤M)
    (a z : I → ℝ) (ha : ∀i,0≤a i) (x : W → ℝ) (hx : ∀w,0≤x w) {t : ℝ} (ht : 0<t)
    (hz : ∀i,|z i|≤a i*(∑w∈N i,x w))
    (hcharge : ∀w∈Finset.univ.biUnion N,(∑i : I,if w∈N i then a i else 0)≤t/2) :
    (∏i : I,|Real.exp (z i)-1|)≤
      (∏i : I,a i)*((2*M:ℝ)/t)^(Fintype.card I)*
        (∏w∈Finset.univ.biUnion N,((Fintype.card {i : I // w∈N i}).factorial:ℝ))*
        Real.exp (t*(∑w∈Finset.univ.biUnion N,x w)) := by
  let U := Finset.univ.biUnion N
  have hzsum : (∑i : I,|z i|)≤(t/2)*(∑w∈U,x w) :=
    (Finset.sum_le_sum (fun i _ => hz i)).trans (sum_weighted_neighborhoods_le N a x hx hcharge)
  have hi (i : I) : |Real.exp (z i)-1|≤(a i*(∑w∈N i,x w))*Real.exp |z i| :=
    (abs_exp_sub_one_le_abs_mul_exp_abs (z i)).trans
      (mul_le_mul_of_nonneg_right (hz i) (Real.exp_nonneg _))
  have hp := prod_sum_le_incidence_factorials N hN hcard x hx (show 0<t/2 by positivity)
  have hnn : 0≤(∏i : I,a i) := Finset.prod_nonneg (fun i _ => ha i)
  apply (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hi i)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,←Real.exp_sum]
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left hp hnn)
    (Real.exp_le_exp.mpr hzsum) (Real.exp_nonneg _) (by positivity)).trans_eq
  dsimp only [U]
  rw [show (M:ℝ)/(t/2)=2*M/t by ring]
  simp only [mul_assoc,←Real.exp_add]
  rw [show t/2*(∑w∈Finset.univ.biUnion N,x w)+t/2*(∑w∈Finset.univ.biUnion N,x w)=
    t*(∑w∈Finset.univ.biUnion N,x w) by ring]

lemma abs_log_le_twice_sub_one {x : ℝ} (hx : 0<x) (h : |x-1|≤1/2) :
    |Real.log x|≤2*|x-1| := by
  have hx2 : 1/2≤x := by linarith [(abs_le.mp h).1]
  have hu := Real.log_le_sub_one_of_pos hx
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hl
  apply abs_le.mpr
  constructor
  · have hi : x⁻¹-1≤2*|x-1| := by
      apply (mul_le_mul_iff_left₀ hx).mp
      have hxx : (x⁻¹-1)*x=1-x := by field_simp
      rw [hxx]
      have htwo : |x-1|≤(2*|x-1|)*x := by nlinarith [abs_nonneg (x-1)]
      nlinarith [neg_le_abs (x-1)]
    linarith
  · linarith [le_abs_self (x-1),abs_nonneg (x-1)]

/-- A mixed finite change is the sum of singleton mixed changes over the
second patch. The base set may already contain other integrated variables. -/
lemma abs_singleton_set_difference_le_sum {ι : Type*} [DecidableEq ι]
    (F : Finset ι → ℝ) (c : ι → ℝ) (H B : Finset ι) (a : ι)
    (hHB : Disjoint H B) (haH : a∉H) (haB : a∉B)
    (hstep : ∀K : Finset ι,∀b∈B,a∉K → b∉K →
      |F (insert b (insert a K))-F (insert a K)-F (insert b K)+F K|≤c b) :
    |F (insert a (H∪B))-F (insert a H)-F (H∪B)+F H|≤∑b∈B,c b := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
    have hHB' : Disjoint H B := hHB.mono_right (Finset.subset_insert _ _)
    have haB' : a∉B := fun h => haB (Finset.mem_insert_of_mem h)
    have hi := ih hHB' haB' (fun K k hk => hstep K k (Finset.mem_insert_of_mem hk))
    have haK : a∉H∪B := by simpa only [Finset.mem_union,not_or] using And.intro haH haB'
    have hbH : b∉H := fun h => Finset.disjoint_left.mp hHB h (Finset.mem_insert_self _ _)
    have hbK : b∉H∪B := by simpa only [Finset.mem_union,not_or] using And.intro hbH hb
    have hs := hstep (H∪B) b (Finset.mem_insert_self _ _) haK hbK
    have he : F (insert a (H∪insert b B))-F (insert a H)-F (H∪insert b B)+F H=
        (F (insert b (insert a (H∪B)))-F (insert a (H∪B))-F (insert b (H∪B))+F (H∪B))+
        (F (insert a (H∪B))-F (insert a H)-F (H∪B)+F H) := by
      simp only [Finset.union_insert,Finset.insert_comm]
      ring
    rw [he,Finset.sum_insert hb]
    exact (abs_add_le _ _).trans (add_le_add hs hi)

/-- Uniform singleton mixed differences control two arbitrary disjoint
patches by an additive pair kernel, with no exponential patch-size loss. -/
lemma abs_set_mixed_difference_le_sum {ι : Type*} [DecidableEq ι]
    (F : Finset ι → ℝ) (c : ι → ι → ℝ) (H A B : Finset ι)
    (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (hstep : ∀K : Finset ι,∀a∈A,∀b∈B,a∉K → b∉K →
      |F (insert b (insert a K))-F (insert a K)-F (insert b K)+F K|≤c a b) :
    |F (H∪A∪B)-F (H∪A)-F (H∪B)+F H|≤∑a∈A,∑b∈B,c a b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hHA' : Disjoint H A := hHA.mono_right (Finset.subset_insert _ _)
    have hAB' : Disjoint A B := hAB.mono_left (Finset.subset_insert _ _)
    have hi := ih hHA' hAB' (fun K a ha => hstep K a (Finset.mem_insert_of_mem ha))
    have haH : a∉H := fun h => Finset.disjoint_left.mp hHA h (Finset.mem_insert_self _ _)
    have haB : a∉B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self _ _)
    have haK : a∉H∪A := by simpa only [Finset.mem_union,not_or] using And.intro haH ha
    have hKB : Disjoint (H∪A) B := Finset.disjoint_union_left.mpr ⟨hHB,hAB'⟩
    have hs := abs_singleton_set_difference_le_sum F (c a) (H∪A) B a hKB haK haB
      (fun K b hb => hstep K a (Finset.mem_insert_self _ _) b hb)
    have he : F (H∪insert a A∪B)-F (H∪insert a A)-F (H∪B)+F H=
        (F (insert a ((H∪A)∪B))-F (insert a (H∪A))-F ((H∪A)∪B)+F (H∪A))+
        (F (H∪A∪B)-F (H∪A)-F (H∪B)+F H) := by
      simp only [Finset.union_insert,Finset.insert_union]
      ring
    rw [he,Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add hs hi)


/-- Mixed differences only require estimates on subsets of the prescribed
admissible domain. -/
lemma abs_set_mixed_difference_le_sum_on {ι : Type*} [DecidableEq ι]
    (F : Finset ι → ℝ) (c : ι → ι → ℝ) (U H A B : Finset ι)
    (hH : H⊆U) (hA : A⊆U) (hB : B⊆U)
    (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (hstep : ∀K : Finset ι,K⊆U → ∀a∈A,∀b∈B,a∉K → b∉K →
      |F (insert b (insert a K))-F (insert a K)-F (insert b K)+F K|≤c a b) :
    |F (H∪A∪B)-F (H∪A)-F (H∪B)+F H|≤∑a∈A,∑b∈B,c a b := by
  have h := abs_set_mixed_difference_le_sum (fun K => F (K∩U)) c H A B hHA hHB hAB (by
    intro K a ha b hb haK hbK
    have haU := hA ha
    have hbU := hB hb
    have hs := hstep (K∩U) Finset.inter_subset_right a ha b hb
      (fun h => haK (Finset.mem_inter.mp h).1) (fun h => hbK (Finset.mem_inter.mp h).1)
    simpa only [Finset.insert_inter_of_mem haU,Finset.insert_inter_of_mem hbU] using hs)
  simpa only [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hH,
    Finset.inter_eq_left.mpr hA,Finset.inter_eq_left.mpr hB] using h


lemma sum_geometric_shift_le {q : ℝ} (hq0 : 0≤q) (hq : q<1) (N : ℕ) :
    (∑k∈Finset.range N,q^(k+1))≤q/(1-q) := by
  simp only [pow_succ,←Finset.sum_mul]
  have hs : (∑k∈Finset.range N,q^k)≤1/(1-q) := by
    have hsum := geom_sum_mul q N
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    nlinarith [pow_nonneg hq0 N]
  exact (mul_le_mul_of_nonneg_right hs hq0).trans_eq (by ring)

variable {Ω V W : Type*} [MeasurableSpace Ω] [Fintype V]
  [DecidableEq V] [DecidableEq W] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A joint exponential tail survives finite local witnesses. The loss
records both the choices per site and the number of sites per witness. -/
theorem measure_all_exists_le (N : V → Finset W) (E : W → Set Ω)
    {M D : ℕ} (hN : ∀v,(N v).card≤M)
    (hD : ∀w,Fintype.card {v : V // w∈N v}≤D) (hDpos : 0<D)
    {c : ℝ} (hc : 0≤c)
    (htail : ∀T : Finset W,μ.real {ω | ∀w∈T,ω∈E w}≤Real.exp (-c*T.card))
    (S : Finset V) :
    μ.real {ω | ∀v∈S,∃w∈N v,ω∈E w}≤
      ((M : ℝ)*Real.exp (-c/D))^S.card := by
  let Assign := (v : S) → ↥(N v.val)
  let selected (f : Assign) : Finset W := Finset.univ.image (fun v : S => (f v).val)
  have hcard (f : Assign) : (S.card : ℝ)/(D : ℝ)≤(selected f).card := by
    have hfiber (w : W) : (Finset.univ.filter (fun v : S => (f v).val=w)).card≤D := by
      let j : {v : S // (f v).val=w} → {v : V // w∈N v} :=
        fun v => ⟨v.val.val,(congrArg (fun x : W => x∈N v.val.val) v.property).mp (f v.val).property⟩
      have hj : Function.Injective j := by
        intro a b h
        exact Subtype.ext (Subtype.ext (congrArg (fun v => v.val) h))
      have h := (Fintype.card_le_of_injective j hj).trans (hD w)
      simpa only [Fintype.card_subtype] using h
    have h := Finset.card_le_mul_card_image (f := fun v : S => (f v).val)
      Finset.univ D (fun w _ => hfiber w)
    have h' : S.card≤D*(selected f).card := by simpa only [Finset.card_univ,Fintype.card_coe] using h
    apply (div_le_iff₀ (by exact_mod_cast hDpos : (0 : ℝ)<D)).mpr
    have h'' : (S.card : ℝ)≤(D : ℝ)*(selected f).card := by exact_mod_cast h'
    simpa only [mul_comm] using h''
  have hnum : Fintype.card Assign≤M^S.card := by
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏_ : S,M := by
        apply Finset.prod_le_prod'
        intro v _
        simpa using hN v.val
      _ = _ := by simp
  have hevent : {ω | ∀v∈S,∃w∈N v,ω∈E w}⊆
      ⋃ f : Assign,{ω | ∀w∈selected f,ω∈E w} := by
    intro ω hω
    have hw (v : S) : ∃w∈N v.val,ω∈E w := hω v.val v.property
    let f : Assign := fun v => ⟨Classical.choose (hw v),(Classical.choose_spec (hw v)).1⟩
    apply Set.mem_iUnion.mpr
    refine ⟨f,?_⟩
    intro w hw'
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw'
    exact (Classical.choose_spec (hw v)).2
  apply (measureReal_mono (μ := μ) hevent).trans
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑_ : Assign,Real.exp (-c*((S.card : ℝ)/D)) := by
      apply Finset.sum_le_sum
      intro f _
      apply (htail (selected f)).trans
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (hcard f) (neg_nonpos.mpr hc)
    _ = (Fintype.card Assign : ℝ)*Real.exp (-c*((S.card : ℝ)/D)) := by simp
    _ ≤ (M : ℝ)^S.card*Real.exp (-c*((S.card : ℝ)/D)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast hnum
    _ = _ := by
      rw [mul_pow,←Real.exp_nat_mul]
      congr 2
      ring

/-- The connected-set entropy costs at most the square of the degree plus
one for each selected vertex. The probability estimate need not come from
independent bad events. -/
theorem connected_layer_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : ∀v,G.degree v≤Δ) (B : V → Set Ω)
    {ρ : ℝ} (hρ : 0≤ρ)
    (hbad : ∀S : Finset V,μ.real {ω | ∀v∈S,ω∈B v}≤ρ^S.card)
    (root : V) (k : ℕ) :
    (∑S∈Mettapedia.Combinatorics.PolymerGas.rootedConnectedSets G root k,
      μ.real {ω | ∀v∈S,ω∈B v})≤(((Δ : ℝ)+1)^2*ρ)^k := by
  simpa only [one_mul] using
    Mettapedia.Combinatorics.PolymerGas.sum_rootedConnectedSets_le G hdeg root k
      (fun S => μ.real {ω | ∀v∈S,ω∈B v}) (K := 1) (by norm_num) hρ
      (fun S => by simpa only [one_mul] using hbad S)

/-- Summation over all nonempty connected sizes is controlled uniformly in
any finite size cutoff once suppression beats connected-set counting. -/
theorem connected_layers_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : ∀v,G.degree v≤Δ) (B : V → Set Ω)
    {ρ : ℝ} (hρ : 0≤ρ)
    (hbad : ∀S : Finset V,μ.real {ω | ∀v∈S,ω∈B v}≤ρ^S.card)
    (hq : (((Δ : ℝ)+1)^2*ρ)<1) (root : V) (N : ℕ) :
    (∑k∈Finset.range N,∑S∈Mettapedia.Combinatorics.PolymerGas.rootedConnectedSets G root (k+1),
      μ.real {ω | ∀v∈S,ω∈B v})≤
        (((Δ : ℝ)+1)^2*ρ)/(1-(((Δ : ℝ)+1)^2*ρ)) := by
  let q := ((Δ : ℝ)+1)^2*ρ
  have hq0 : 0≤q := mul_nonneg (sq_nonneg _) hρ
  apply (Finset.sum_le_sum (fun k _ => connected_layer_le μ G hdeg B hρ hbad root (k+1))).trans
  change (∑k∈Finset.range N,q^(k+1))≤q/(1-q)
  exact sum_geometric_shift_le hq0 hq N


section FiniteActivation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
/-- Complementing the integration set preserves a mixed finite difference. -/
theorem abs_compl_set_mixed_difference_le_on {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset X → ℝ) (H A B : Finset X) (hHA : Disjoint H A) (hHB : Disjoint H B)
    (hAB : Disjoint A B) {C : ℝ}
    (hbound : ∀K,K⊆Hᶜ → Disjoint K A → Disjoint K B → |F (K∪A∪B)-F (K∪A)-F (K∪B)+F K|≤C) :
    |F (H∪A∪B)ᶜ-F (H∪A)ᶜ-F (H∪B)ᶜ+F Hᶜ|≤C := by
  let K := (H∪A∪B)ᶜ
  have hKA : Disjoint K A := by
    apply Finset.disjoint_left.mpr
    intro x hx ha
    exact (Finset.mem_compl.mp hx) (Finset.mem_union_left B (Finset.mem_union_right H ha))
  have hKB : Disjoint K B := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    exact (Finset.mem_compl.mp hx) (Finset.mem_union_right (H∪A) hb)
  have heA : K∪A=(H∪B)ᶜ := by
    ext x
    have h1 : x∈H → x∉A := fun hx hy => Finset.disjoint_left.mp hHA hx hy
    have h2 : x∈A → x∉B := fun hx hy => Finset.disjoint_left.mp hAB hx hy
    simp only [K,Finset.mem_union,Finset.mem_compl]
    tauto
  have heB : K∪B=(H∪A)ᶜ := by
    ext x
    have h1 : x∈H → x∉B := fun hx hy => Finset.disjoint_left.mp hHB hx hy
    have h2 : x∈A → x∉B := fun hx hy => Finset.disjoint_left.mp hAB hx hy
    simp only [K,Finset.mem_union,Finset.mem_compl]
    tauto
  have heAB : K∪A∪B=Hᶜ := by
    ext x
    have h1 : x∈H → x∉A := fun hx hy => Finset.disjoint_left.mp hHA hx hy
    have h2 : x∈H → x∉B := fun hx hy => Finset.disjoint_left.mp hHB hx hy
    simp only [K,Finset.mem_union,Finset.mem_compl]
    tauto
  have hKH : K⊆Hᶜ := by
    intro x hx
    apply Finset.mem_compl.mpr
    intro hxH
    exact (Finset.mem_compl.mp hx) (Finset.mem_union_left _ (Finset.mem_union_left _ hxH))
  have h := hbound K hKH hKA hKB
  rw [heAB,heA,heB] at h
  have he : F (H∪A∪B)ᶜ-F (H∪A)ᶜ-F (H∪B)ᶜ+F Hᶜ=
      F Hᶜ-F (H∪B)ᶜ-F (H∪A)ᶜ+F K := by dsimp only [K];ring
  rw [he]
  exact h

theorem abs_compl_set_mixed_difference_le {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset X → ℝ) (H A B : Finset X) (hHA : Disjoint H A) (hHB : Disjoint H B)
    (hAB : Disjoint A B) {C : ℝ}
    (hbound : ∀K,Disjoint K A → Disjoint K B → |F (K∪A∪B)-F (K∪A)-F (K∪B)+F K|≤C) :
    |F (H∪A∪B)ᶜ-F (H∪A)ᶜ-F (H∪B)ᶜ+F Hᶜ|≤C := by
  exact abs_compl_set_mixed_difference_le_on F H A B hHA hHB hAB
    (fun K _ hKA hKB => hbound K hKA hKB)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact finite activation weights at specified coordinate probabilities. -/
def activationWeight (p : I → ℝ) (a : I → Bool) : ℝ :=
  ∏i,if a i then p i else 1-p i
lemma activationWeight_nonneg {p : I → ℝ} (hp : ∀i,0≤p i) (hp1 : ∀i,p i≤1) (a : I → Bool) :
    0≤activationWeight p a := by
  apply Finset.prod_nonneg
  intro i hi
  split_ifs
  · exact hp i
  · exact sub_nonneg.mpr (hp1 i)
lemma activationWeight_le_one {p : I → ℝ} (hp : ∀i,0≤p i) (hp1 : ∀i,p i≤1) (a : I → Bool) :
    activationWeight p a≤1 := by
  apply Finset.prod_le_one₀
  · intro i hi
    split_ifs
    · exact hp i
    · exact sub_nonneg.mpr (hp1 i)
  · intro i hi
    split_ifs
    · exact hp1 i
    · linarith [hp i]

theorem sum_activationWeight (p : I → ℝ) : (∑a : I → Bool,activationWeight p a)=1 := by
  have h := (Fintype.prod_sum (fun (i : I) (a : Bool) => if a then p i else 1-p i)).symm
  simpa [activationWeight] using h

/-- The forced-label marginal is exact even when the probabilities are
functions of a physical configuration. -/
theorem sum_forced_activationWeight (p : I → ℝ) (J : Finset I) :
    (∑a : I → Bool,if ∀i∈J,a i=true then activationWeight p a else 0)=∏i∈J,p i := by
  let q : I → Bool → ℝ := fun i a => if a then p i else if i∈J then 0 else 1-p i
  have he (a : I → Bool) :
      (if ∀i∈J,a i=true then activationWeight p a else 0)=∏i,q i (a i) := by
    by_cases ha : ∀i∈J,a i=true
    · rw [ite_eq_left ha]
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hj : i∈J
      · simp [q,ha i hj]
      · simp [q,hj]
    · rw [ite_eq_right ha]
      push Not at ha
      obtain ⟨i,hi,hfalse⟩ := ha
      apply Eq.symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [q,hfalse,hi]
  simp_rw [he]
  rw [←Fintype.prod_sum]
  have hq (i : I) : (∑a : Bool,q i a)=if i∈J then p i else 1 := by
    by_cases hi : i∈J <;> simp [q,hi]
  simp_rw [hq]
  simp

lemma sum_forced_activationWeight_le {p b : I → ℝ} (hp : ∀i,0≤p i)
    (hb : ∀i,p i≤b i) (J : Finset I) :
    (∑a : I → Bool,if ∀i∈J,a i=true then activationWeight p a else 0)≤∏i∈J,b i := by
  rw [sum_forced_activationWeight]
  exact Finset.prod_le_prod₀ (fun i _ => hp i) (fun i _ => hb i)

/-- A nonnegative relative factor gives an exact bounded activation probability. -/
def factorActivation (f : ℝ) : ℝ := f/(1+f)
lemma factorActivation_nonneg {f : ℝ} (hf : 0≤f) : 0≤factorActivation f := by
  unfold factorActivation
  positivity
lemma factorActivation_le_one {f : ℝ} (hf : 0≤f) : factorActivation f≤1 := by
  unfold factorActivation
  apply (div_le_iff₀ (by linarith : 0<1+f)).mpr
  linarith
lemma factorActivation_le {f : ℝ} (hf : 0≤f) : factorActivation f≤f := by
  unfold factorActivation
  apply (div_le_iff₀ (by linarith : 0<1+f)).mpr
  nlinarith

/-- Multiplying by the original product exactly cancels every activation
normalizer, leaving only the selected nonnegative factors. -/
theorem activationWeight_mul_product (f : I → ℝ) (hf : ∀i,0≤f i) (a : I → Bool) :
    activationWeight (fun i => factorActivation (f i)) a*(∏i,(1+f i))=
      ∏i,if a i then f i else 1 := by
  unfold activationWeight
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hne : 1+f i≠0 := ne_of_gt (by linarith [hf i])
  by_cases ha : a i=true
  · simp only [ha,ite_true,factorActivation]
    exact div_mul_cancel₀ _ hne
  · simp only [ha,Bool.false_eq_true,ite_false,factorActivation]
    field_simp
    ring

/-- Uniform factor bounds pay an arbitrary physical event under its actual
law. Only the auxiliary labels are summed; no conditional physical tail is used. -/
theorem integral_forced_activation_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : I → Ω → ℝ)
    (hp : ∀i,Measurable (p i)) (hp0 : ∀i x,0≤p i x) (hp1 : ∀i x,p i x≤1)
    (b : I → ℝ) (hb : ∀i x,p i x≤b i) (J : Finset I) (E : Set Ω) :
    (∫x in E,∑a : I → Bool,if ∀i∈J,a i=true then activationWeight (fun i => p i x) a else 0 ∂μ)≤
      (∏i∈J,b i)*μ.real E := by
  simp_rw [sum_forced_activationWeight]
  have hm : Measurable (fun x => ∏i∈J,p i x) := by fun_prop
  have hpn (x : Ω) : 0≤∏i∈J,p i x := Finset.prod_nonneg (fun i _ => hp0 i x)
  have hpbound (x : Ω) : (∏i∈J,p i x)≤1 :=
    Finset.prod_le_one₀ (fun i _ => hp0 i x) (fun i _ => hp1 i x)
  have hi : Integrable (fun x => ∏i∈J,p i x) μ := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hpn x)] using hpbound x
  calc
    _ ≤ ∫_x in E,∏i∈J,b i ∂μ := integral_mono_ae (μ := μ.restrict E) hi.integrableOn
      (integrable_const _) (ae_of_all _ (fun x => Finset.prod_le_prod₀ (fun i _ => hp0 i x) (fun i _ => hb i x)))
    _ = _ := by rw [setIntegral_const,smul_eq_mul];ring

end FiniteActivation


section ReplicaActivation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000
variable {Ω I : Type*}
/-- A bounded real interaction gives a nonnegative two-replica remainder after
a known vacuum shift. -/
def pairRemainder (φ : I → Ω → ℝ) (c : I → ℝ) (i : I) (p : Ω×Ω) : ℝ :=
  Real.exp (φ i p.1+φ i p.2+2*c i)-1
lemma pairRemainder_nonneg (φ : I → Ω → ℝ) (c : I → ℝ)
    (hc : ∀i x,|φ i x|≤c i) (i : I) (p : Ω×Ω) : 0≤pairRemainder φ c i p := by
  apply sub_nonneg.mpr
  apply Real.one_le_exp
  have h1 := (abs_le.mp (hc i p.1)).1
  have h2 := (abs_le.mp (hc i p.2)).1
  linarith
lemma pairRemainder_le (φ : I → Ω → ℝ) (c : I → ℝ)
    (hc : ∀i x,|φ i x|≤c i) (i : I) (p : Ω×Ω) : pairRemainder φ c i p≤Real.exp (4*c i)-1 := by
  apply sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
  have h1 := (abs_le.mp (hc i p.1)).2
  have h2 := (abs_le.mp (hc i p.2)).2
  linarith

/-- The label probability pays at most its deterministic remainder budget. -/
lemma pairActivation_le (φ : I → Ω → ℝ) (c : I → ℝ)
    (hc : ∀i x,|φ i x|≤c i) (i : I) (p : Ω×Ω) :
    factorActivation (pairRemainder φ c i p)≤Real.exp (4*c i)-1 :=
  (factorActivation_le (pairRemainder_nonneg φ c hc i p)).trans (pairRemainder_le φ c hc i p)

variable [Fintype I] [DecidableEq I]

/-- Exact positive resummation against the physical density: unselected
interactions cancel their activation denominators, with the vacuum shift kept. -/
theorem density_pair_activation_at (W H : Ω → ℝ) (hW : ∀x,0<W x)
    (φ : I → Ω → ℝ) (c : I → ℝ) (hc : ∀i x,|φ i x|≤c i)
    (a : I → Bool) (p : Ω×Ω)
    (hlog₁ : Real.log (W p.1)=H p.1+∑i,φ i p.1)
    (hlog₂ : Real.log (W p.2)=H p.2+∑i,φ i p.2) :
    W p.1*W p.2*activationWeight (fun i => factorActivation (pairRemainder φ c i p)) a=
      Real.exp (H p.1+H p.2-2*(∑i,c i))*(∏i,if a i then pairRemainder φ c i p else 1) := by
  have hprod : (∏i,(1+pairRemainder φ c i p))=Real.exp (∑i,(φ i p.1+φ i p.2+2*c i)) := by
    simp only [pairRemainder,show ∀x : ℝ,1+(x-1)=x by intro x;ring]
    exact (Real.exp_sum _ _).symm
  have hd : W p.1*W p.2=Real.exp (H p.1+H p.2-2*(∑i,c i))*(∏i,(1+pairRemainder φ c i p)) := by
    rw [hprod,←Real.exp_add,←Real.exp_log (hW p.1),←Real.exp_log (hW p.2),←Real.exp_add]
    congr 1
    rw [hlog₁,hlog₂]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  rw [hd]
  rw [mul_assoc,mul_comm (∏i,(1+pairRemainder φ c i p))]
  rw [activationWeight_mul_product _ (fun i => pairRemainder_nonneg φ c hc i p) a]

/-- The pointwise activation formula for a globally represented density. -/
theorem density_pair_activation (W H : Ω → ℝ) (hW : ∀x,0<W x)
    (φ : I → Ω → ℝ) (c : I → ℝ) (hc : ∀i x,|φ i x|≤c i)
    (hlog : ∀x,Real.log (W x)=H x+∑i,φ i x) (a : I → Bool) (p : Ω×Ω) :
    W p.1*W p.2*activationWeight (fun i => factorActivation (pairRemainder φ c i p)) a=
      Real.exp (H p.1+H p.2-2*(∑i,c i))*(∏i,if a i then pairRemainder φ c i p else 1) := by
  exact density_pair_activation_at W H hW φ c hc a p (hlog p.1) (hlog p.2)

/-- Cancellation depends only on the reference part and SELECTED supported
interactions. Unselected interactions need not be invariant under the exchange. -/
theorem density_pair_activation_congr_at (W H : Ω → ℝ) (hW : ∀x,0<W x)
    (φ : I → Ω → ℝ) (c : I → ℝ) (hc : ∀i x,|φ i x|≤c i)
    (a : I → Bool) (p q : Ω×Ω)
    (hp₁ : Real.log (W p.1)=H p.1+∑i,φ i p.1)
    (hp₂ : Real.log (W p.2)=H p.2+∑i,φ i p.2)
    (hq₁ : Real.log (W q.1)=H q.1+∑i,φ i q.1)
    (hq₂ : Real.log (W q.2)=H q.2+∑i,φ i q.2)
    (hH : H p.1+H p.2=H q.1+H q.2)
    (hφ : ∀i,a i=true → φ i p.1+φ i p.2=φ i q.1+φ i q.2) :
    W p.1*W p.2*activationWeight (fun i => factorActivation (pairRemainder φ c i p)) a=
      W q.1*W q.2*activationWeight (fun i => factorActivation (pairRemainder φ c i q)) a := by
  rw [density_pair_activation_at W H hW φ c hc a p hp₁ hp₂,density_pair_activation_at W H hW φ c hc a q hq₁ hq₂,hH]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  by_cases ha : a i=true
  · simp only [ha,↓reduceIte,pairRemainder,hφ i ha]
  · simp only [ha,Bool.false_eq_true,↓reduceIte]

/-- Global density compatibility specializes the pointwise exchange identity. -/
theorem density_pair_activation_congr (W H : Ω → ℝ) (hW : ∀x,0<W x)
    (φ : I → Ω → ℝ) (c : I → ℝ) (hc : ∀i x,|φ i x|≤c i)
    (hlog : ∀x,Real.log (W x)=H x+∑i,φ i x) (a : I → Bool) (p q : Ω×Ω)
    (hH : H p.1+H p.2=H q.1+H q.2)
    (hφ : ∀i,a i=true → φ i p.1+φ i p.2=φ i q.1+φ i q.2) :
    W p.1*W p.2*activationWeight (fun i => factorActivation (pairRemainder φ c i p)) a=
      W q.1*W q.2*activationWeight (fun i => factorActivation (pairRemainder φ c i q)) a := by
  exact density_pair_activation_congr_at W H hW φ c hc a p q
    (hlog p.1) (hlog p.2) (hlog q.1) (hlog q.2) hH hφ

/-- The union of two independent replicas has an explicit joint-tail cost.
No independence is asserted between bad sites within either replica. -/
theorem replica_union_tail_le {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → Finset X) {ρ : ℝ} (hρ : 0≤ρ)
    (htail : ∀S : Finset X,μ.real {v | S⊆B v}≤ρ^S.card) (S : Finset X) :
    (μ.prod μ).real {p : Ω×Ω | S⊆B p.1∪B p.2}≤(2*ρ)^S.card := by
  let A := ↥S.powerset
  let E : A → Set (Ω×Ω) := fun U => {v | U.val⊆B v}×ˢ{v | S\U.val⊆B v}
  have hcover : {p : Ω×Ω | S⊆B p.1∪B p.2}⊆⋃U : A,E U := by
    intro p hp
    let U : A := ⟨S∩B p.1,Finset.mem_powerset.mpr Finset.inter_subset_left⟩
    refine Set.mem_iUnion.mpr ⟨U,?_,?_⟩
    · exact Finset.inter_subset_right
    · intro x hx
      have hxS := (Finset.mem_sdiff.mp hx).1
      rcases Finset.mem_union.mp (hp hxS) with hb|hb
      · exact False.elim ((Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hxS,hb⟩))
      · exact hb
  have hE (U : A) : (μ.prod μ).real (E U)≤ρ^S.card := by
    change (μ.prod μ).real ({v | U.val⊆B v}×ˢ{v | S\U.val⊆B v})≤_
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    change μ.real {v | U.val⊆B v}*μ.real {v | S\U.val⊆B v}≤_
    apply (mul_le_mul (htail U.val) (htail (S\U.val)) (measureReal_nonneg) (pow_nonneg hρ _)).trans_eq
    rw [←pow_add]
    congr 1
    have hsub := Finset.mem_powerset.mp U.property
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    omega
  calc
    _ ≤ (μ.prod μ).real (⋃U : A,E U) := measureReal_mono hcover
    _ ≤ ∑U : A,(μ.prod μ).real (E U) := measureReal_iUnion_fintype_le E
    _ ≤ ∑_U : A,ρ^S.card := Finset.sum_le_sum (fun U _ => hE U)
    _ = _ := by simp only [A,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
        Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
/-- A joint-tail estimate for the union of two coupled bad masks. Squared
marginal activities pay the possible dependence between the two masks. -/
theorem coupled_union_tail_le {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B C : Ω → Finset X) {ρ : ℝ} (hρ : 0≤ρ)
    (hB : ∀S : Finset X,μ.real {v | S⊆B v}≤ρ^(2*S.card))
    (hC : ∀S : Finset X,μ.real {v | S⊆C v}≤ρ^(2*S.card)) (S : Finset X) :
    μ.real {v | S⊆B v∪C v}≤(2*ρ)^S.card := by
  let A := ↥S.powerset
  let E : A → Set Ω := fun U => {v | U.val⊆B v ∧ S\U.val⊆C v}
  have hcover : {v | S⊆B v∪C v}⊆⋃U : A,E U := by
    intro v hv
    let U : A := ⟨S∩B v,Finset.mem_powerset.mpr Finset.inter_subset_left⟩
    refine Set.mem_iUnion.mpr ⟨U,?_,?_⟩
    · exact Finset.inter_subset_right
    · intro x hx
      have hxS := (Finset.mem_sdiff.mp hx).1
      rcases Finset.mem_union.mp (hv hxS) with hb|hc
      · exact False.elim ((Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hxS,hb⟩))
      · exact hc
  have hE (U : A) : μ.real (E U)≤ρ^S.card := by
    have h1 : μ.real (E U)≤ρ^(2*U.val.card) :=
      (measureReal_mono (fun x (h : x ∈ E U) => h.1)).trans (hB U.val)
    have h2 : μ.real (E U)≤ρ^(2*(S\U.val).card) :=
      (measureReal_mono (fun x (h : x ∈ E U) => h.2)).trans (hC (S\U.val))
    have hp := mul_le_mul h1 h2 (measureReal_nonneg) (pow_nonneg hρ _)
    have he : ρ^(2*U.val.card)*ρ^(2*(S\U.val).card)=(ρ^S.card)^2 := by
      rw [←pow_add,←pow_mul]
      congr 1
      have hsub := Finset.mem_powerset.mp U.property
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rw [he] at hp
    have hn := pow_nonneg hρ S.card
    nlinarith [sq_nonneg (μ.real (E U)-ρ^S.card)]
  calc
    _ ≤ μ.real (⋃U : A,E U) := measureReal_mono hcover
    _ ≤ ∑U : A,μ.real (E U) := measureReal_iUnion_fintype_le E
    _ ≤ ∑_U : A,ρ^S.card := Finset.sum_le_sum (fun U _ => hE U)
    _ = _ := by simp only [A,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
        Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]

variable {X I : Type*} [Fintype X] [DecidableEq X]
/-- Each selected supported interaction joins all sites of its complete support. -/
def selectedSupportGraph (K : I → Finset X) (active : I → Prop) : SimpleGraph X where
  Adj x y := x≠y ∧ ∃i,active i ∧ x∈K i ∧ y∈K i
  symm := ⟨by
    intro x y h
    obtain ⟨hne,i,hi,hx,hy⟩ := h
    exact ⟨hne.symm,i,hi,hy,hx⟩⟩
  loopless := ⟨by intro x h;exact h.1 rfl⟩

/-- The full union of selected components touching the first observable. -/
def selectedSupportCut (K : I → Finset X) (active : I → Prop) (P : Finset X) : Finset X :=
  Finset.univ.filter (fun x => ∃p∈P,(selectedSupportGraph K active).Reachable p x)

lemma subset_selectedSupportCut (K : I → Finset X) (active : I → Prop) (P : Finset X) :
    P⊆selectedSupportCut K active P := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,SimpleGraph.Reachable.refl _⟩

lemma selectedSupportCut_whole (K : I → Finset X) (active : I → Prop) (P : Finset X)
    (i : I) (hi : active i) : K i⊆selectedSupportCut K active P ∨ Disjoint (K i) (selectedSupportCut K active P) := by
  by_cases h : ∃x∈K i,x∈selectedSupportCut K active P
  · obtain ⟨x,hxi,hxc⟩ := h
    obtain ⟨p,hp,hpx⟩ := (Finset.mem_filter.mp hxc).2
    left
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,?_⟩
    apply hpx.trans
    by_cases hxy : x=y
    · subst y;exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hxy,i,hi,hxi,hy⟩
  · right
    exact Finset.disjoint_left.mpr (fun x hx hc => h ⟨x,hx,hc⟩)

lemma selectedSupportCut_separates (K : I → Finset X) (active : I → Prop) (P Q : Finset X)
    (hno : ¬∃p∈P,∃q∈Q,(selectedSupportGraph K active).Reachable p q) :
    Disjoint Q (selectedSupportCut K active P) := by
  apply Finset.disjoint_left.mpr
  intro q hq hc
  obtain ⟨p,hp,hpq⟩ := (Finset.mem_filter.mp hc).2
  exact hno ⟨p,hp,q,hq,hpq⟩

end ReplicaActivation


section WeightedSupportPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical ENNReal BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma sum_biUnion_le_of_nonneg {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (T : A → Finset B) (f : B → ℝ) (hf : ∀b,0≤f b) :
    (∑b∈s.biUnion T,f b)≤∑a∈s,∑b∈T a,f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have h : (∑b∈(T a)∪s.biUnion T,f b)+(∑b∈(T a)∩s.biUnion T,f b)=
      (∑b∈T a,f b)+(∑b∈s.biUnion T,f b) := Finset.sum_union_inter
    have h0 : 0≤∑b∈(T a)∩(s.biUnion T),f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

/-- A walk pays every visited vertex, including its starting vertex. -/
def walkVertexWeight (G : SimpleGraph I) (w : I → ℝ) {i j : I} (p : G.Walk i j) : ℝ :=
  (p.support.map w).prod
lemma walkVertexWeight_nonneg (G : SimpleGraph I) (w : I → ℝ) (hw : ∀i,0≤w i)
    {i j : I} (p : G.Walk i j) : 0≤walkVertexWeight G w p := by
  unfold walkVertexWeight
  exact List.prod_nonneg (fun a ha => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha;exact hw i)
@[simp] lemma walkVertexWeight_nil (G : SimpleGraph I) (w : I → ℝ) (i : I) :
    walkVertexWeight G w (.nil : G.Walk i i)=w i := by simp [walkVertexWeight]
@[simp] lemma walkVertexWeight_cons (G : SimpleGraph I) (w : I → ℝ) {i j k : I}
    (h : G.Adj i j) (p : G.Walk j k) : walkVertexWeight G w (.cons h p)=w i*walkVertexWeight G w p := by
  simp [walkVertexWeight]

/-- Weighted walk summation only needs a positive mass supersolution for the
one-step kernel. It does not require any degree bound. -/
theorem weighted_walk_row_le (G : SimpleGraph I) [DecidableRel G.Adj]
    (w h : I → ℝ) (hw : ∀i,0≤w i) (hh : ∀i,0≤h i) {q : ℝ} (hq : 0≤q)
    (hrow : ∀i,∑j : G.neighborSet i,w j*h j≤q*h i) (m : ℕ) (i : I) :
    (∑j : I,∑p∈G.finsetWalkLength m i j,walkVertexWeight G w p*h j)≤w i*h i*q^m := by
  induction m generalizing i with
  | zero =>
    have he (j : I) : (∑p∈G.finsetWalkLength 0 i j,walkVertexWeight G w p*h j)=
        if i=j then w i*h i else 0 := by
      by_cases hij : i=j
      · subst j;simp [SimpleGraph.finsetWalkLength]
      · simp [SimpleGraph.finsetWalkLength,hij]
    simp only [he,pow_zero,mul_one]
    simp
  | succ m ih =>
    have hstep (j : I) :
        (∑p∈G.finsetWalkLength (m+1) i j,walkVertexWeight G w p*h j)≤
          ∑k : G.neighborSet i,w i*(∑p∈G.finsetWalkLength m k j,walkVertexWeight G w p*h j) := by
      rw [SimpleGraph.finsetWalkLength]
      apply (sum_biUnion_le_of_nonneg _ _ _ (fun p => mul_nonneg (walkVertexWeight_nonneg G w hw p) (hh j))).trans_eq
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_map,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Function.Embedding.coeFn_mk,walkVertexWeight_cons]
      ring
    apply (Finset.sum_le_sum (fun j _ => hstep j)).trans
    rw [Finset.sum_comm]
    calc
      _ =∑k : G.neighborSet i,w i*(∑j : I,∑p∈G.finsetWalkLength m k j,walkVertexWeight G w p*h j) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (Finset.mul_sum _ _ _).symm
      _ ≤∑k : G.neighborSet i,w i*(w k*h k*q^m) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih k) (hw i))
      _ =w i*(∑k : G.neighborSet i,w k*h k)*q^m := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤w i*(q*h i)*q^m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hrow i) (hw i)) (pow_nonneg hq m)
      _ =_ := by rw [pow_succ];ring

variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Two distinct supported interactions are adjacent when their supports meet. -/
def supportIntersectionGraph (K : I → Finset X) : SimpleGraph I where
  Adj i j := i≠j ∧ ¬Disjoint (K i) (K j)
  symm := ⟨by intro i j h;exact ⟨h.1.symm,fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨by intro i h;exact h.1 rfl⟩

/-- Full support incidence controls the weighted overlap graph, even for
arbitrarily large finite supports. -/
lemma support_overlap_row_le (K : I → Finset X) (w : I → ℝ) (hw : ∀i,0≤w i)
    {q : ℝ} (hrow : ∀x,(∑i : I,if x∈K i then w i*((K i).card:ℝ) else 0)≤q) (i : I) :
    (∑j : (supportIntersectionGraph K).neighborSet i,w j*((K j).card:ℝ))≤q*((K i).card:ℝ) := by
  have hj (j : (supportIntersectionGraph K).neighborSet i) :
      w j*((K j).card:ℝ)≤∑x∈K i,if x∈K j then w j*((K j).card:ℝ) else 0 := by
    obtain ⟨x,hxi,hxj⟩ := Finset.not_disjoint_iff.mp j.property.2
    exact (Finset.single_le_sum (fun y hy => by split_ifs;exact mul_nonneg (hw _) (Nat.cast_nonneg _);exact le_rfl) hxi).trans_eq'
      (by rw [ite_eq_left hxj])
  apply (Finset.sum_le_sum (fun j _ => hj j)).trans
  rw [Finset.sum_comm]
  calc
    _ ≤∑x∈K i,∑j : I,if x∈K j then w j*((K j).card:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum_of_injOn
        (s := (Finset.univ : Finset ((supportIntersectionGraph K).neighborSet i)))
        (t := Finset.univ) (g := fun j : I => if x∈K j then w j*((K j).card:ℝ) else 0) Subtype.val
        (fun a _ b _ hab => Subtype.ext hab) (Finset.subset_univ _) (fun _ _ => le_rfl)
      intro j hj hnot
      split_ifs
      · exact mul_nonneg (hw j) (Nat.cast_nonneg _)
      · exact le_rfl
    _ ≤∑_x∈K i,q := Finset.sum_le_sum (fun x _ => hrow x)
    _ =_ := by simp [mul_comm]


/-- Every nontrivial selected site connection has a path through distinct
supported interactions. Repeated witnesses are removed before costs are paid. -/
lemma exists_selected_support_walk (K : I → Finset X) (active : I → Prop)
    {x y : X} (p : (selectedSupportGraph K active).Walk x y) :
    x=y ∨ ∃i j,x∈K i ∧ y∈K j ∧ ∃q : (supportIntersectionGraph K).Walk i j,
      ∀k∈q.support,active k := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons x y z h p ih =>
    obtain ⟨hne,k,hk,hxk,hyk⟩ := h
    right
    rcases ih with hyz|⟨i,j,hyi,hzj,q,hq⟩
    · subst z
      exact ⟨k,k,hxk,hyk,.nil,by simpa using hk⟩
    · by_cases hki : k=i
      · subst i
        exact ⟨k,j,hxk,hzj,q,hq⟩
      · have hki' : (supportIntersectionGraph K).Adj k i :=
          ⟨hki,Finset.not_disjoint_iff.mpr ⟨y,hyk,hyi⟩⟩
        refine ⟨k,j,hxk,hzj,.cons hki' q,?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · exact hk
        · exact hq l hl

lemma exists_selected_support_path (K : I → Finset X) (active : I → Prop)
    {x y : X} (hxy : x≠y) (hconn : (selectedSupportGraph K active).Reachable x y) :
    ∃i j,x∈K i ∧ y∈K j ∧ ∃p : (supportIntersectionGraph K).Path i j,
      ∀k∈p.val.support,active k := by
  obtain ⟨q⟩ := hconn
  obtain he|⟨i,j,hxi,hyj,p,hp⟩ := exists_selected_support_walk K active q
  · exact False.elim (hxy he)
  · exact ⟨i,j,hxi,hyj,p.toPath,fun k hk => hp k (p.support_toPath_subset_support hk)⟩


lemma sum_paths_le_sum_walk_lengths (G : SimpleGraph I) [DecidableRel G.Adj]
    (w : I → ℝ) (hw : ∀i,0≤w i) (i j : I) :
    (∑p : G.Path i j,walkVertexWeight G w p.val)≤
      ∑m∈Finset.range (Fintype.card I),∑p∈G.finsetWalkLength m i j,walkVertexWeight G w p := by
  have h : (∑p : G.Path i j,walkVertexWeight G w p.val)≤
      ∑p∈G.finsetWalkLengthLT (Fintype.card I) i j,walkVertexWeight G w p := by
    apply Finset.sum_le_sum_of_injOn (s := (Finset.univ : Finset (G.Path i j)))
      (t := G.finsetWalkLengthLT (Fintype.card I) i j) (g := walkVertexWeight G w) Subtype.val
      (fun a _ b _ hab => Subtype.ext hab)
    · intro p hp
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hp
      exact SimpleGraph.mem_finsetWalkLengthLT_iff.mpr p.property.length_lt
    · intro p hp;exact le_rfl
    · intro p hp hn;exact walkVertexWeight_nonneg G w hw p
  simpa only [SimpleGraph.finsetWalkLengthLT,Finset.sum_disjiUnion] using h

/-- Every simple path is dominated by the convergent weighted-walk series.
A repeated label is only introduced in this deterministic overcount. -/
theorem weighted_path_row_le (G : SimpleGraph I) [DecidableRel G.Adj]
    (w h : I → ℝ) (hw : ∀i,0≤w i) (hh : ∀i,1≤h i) {q : ℝ} (hq : 0≤q) (hq1 : q<1)
    (hrow : ∀i,∑j : G.neighborSet i,w j*h j≤q*h i) (i : I) :
    (∑j : I,∑p : G.Path i j,walkVertexWeight G w p.val)≤w i*h i/(1-q) := by
  apply (Finset.sum_le_sum (fun j _ => sum_paths_le_sum_walk_lengths G w hw i j)).trans
  rw [Finset.sum_comm]
  have hm (m : ℕ) : (∑j : I,∑p∈G.finsetWalkLength m i j,walkVertexWeight G w p)≤w i*h i*q^m := by
    apply (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun p _ => ?_))).trans
      (weighted_walk_row_le G w h hw (fun i => (by norm_num : (0:ℝ)≤1).trans (hh i)) hq hrow m i)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hh j) (walkVertexWeight_nonneg G w hw p)
  apply (Finset.sum_le_sum (fun m _ => hm m)).trans
  rw [←Finset.mul_sum]
  have hg : (∑m∈Finset.range (Fintype.card I),q^m)≤1/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    have hh := geom_sum_mul q (Fintype.card I)
    nlinarith [pow_nonneg hq (Fintype.card I)]
  exact (mul_le_mul_of_nonneg_left hg (mul_nonneg (hw i) ((by norm_num : (0:ℝ)≤1).trans (hh i)))).trans_eq (by ring)

/-- Paths starting at any support containing x have a volume-independent
summation bound under the complete support-incidence norm. -/
theorem support_path_sum_le (K : I → Finset X) (hK : ∀i,(K i).Nonempty)
    (w : I → ℝ) (hw : ∀i,0≤w i) {q : ℝ} (hq : 0≤q) (hq1 : q<1)
    (hrow : ∀x,(∑i : I,if x∈K i then w i*((K i).card:ℝ) else 0)≤q) (x : X) :
    (∑i : I,if x∈K i then ∑j : I,∑p : (supportIntersectionGraph K).Path i j,
      walkVertexWeight (supportIntersectionGraph K) w p.val else 0)≤q/(1-q) := by
  have hc (i : I) : (1:ℝ)≤(K i).card := by exact_mod_cast (hK i).card_pos
  calc
    _ ≤∑i : I,if x∈K i then w i*((K i).card:ℝ)/(1-q) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs
      · exact weighted_path_row_le _ w (fun j => ((K j).card:ℝ)) hw hc hq hq1
          (support_overlap_row_le K w hw hrow) i
      · exact le_rfl
    _ =(∑i : I,if x∈K i then w i*((K i).card:ℝ) else 0)/(1-q) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
    _ ≤_ := div_le_div_of_nonneg_right (hrow x) (sub_nonneg.mpr hq1.le)

variable {Y : Type*} [PseudoMetricSpace Y]
/-- A chain of overlapping supports pays the physical distance between its
endpoints by the sum of its support diameters. -/
lemma dist_le_support_walk (K : I → Finset X) (pos : X → Y) (D : I → ℝ)
    (hD : ∀i,∀x∈K i,∀y∈K i,dist (pos x) (pos y)≤D i)
    {i j : I} (p : (supportIntersectionGraph K).Walk i j) {x y : X}
    (hx : x∈K i) (hy : y∈K j) :
    dist (pos x) (pos y)≤(p.support.map D).sum := by
  induction p generalizing x with
  | nil => simpa using hD _ x hx y hy
  | @cons i k j h p ih =>
    obtain ⟨z,hzi,hzk⟩ := Finset.not_disjoint_iff.mp h.2
    simpa using (dist_triangle (pos x) (pos z) (pos y)).trans (add_le_add (hD i x hx z hzi) (ih hzk hy))


lemma walkVertexWeight_exp (G : SimpleGraph I) (w D : I → ℝ) (δ : ℝ)
    {i j : I} (p : G.Walk i j) :
    walkVertexWeight G (fun k => Real.exp (δ*D k)*w k) p=
      Real.exp (δ*(p.support.map D).sum)*walkVertexWeight G w p := by
  induction p with
  | nil => simp
  | @cons i k j h p ih =>
    simp only [walkVertexWeight_cons,SimpleGraph.Walk.support_cons,List.map_cons,List.sum_cons,ih]
    rw [mul_add,Real.exp_add]
    ring

lemma path_prod_le_exp_weight (K : I → Finset X) (pos : X → Y) (D w : I → ℝ)
    (hD : ∀i,∀x∈K i,∀y∈K i,dist (pos x) (pos y)≤D i) (hw : ∀i,0≤w i)
    {δ s : ℝ} (hδ : 0≤δ) {i j : I} (p : (supportIntersectionGraph K).Path i j)
    {x y : X} (hx : x∈K i) (hy : y∈K j) (hsep : s≤dist (pos x) (pos y)) :
    (∏k∈p.val.support.toFinset,w k)≤Real.exp (-δ*s)*
      walkVertexWeight (supportIntersectionGraph K) (fun k => Real.exp (δ*D k)*w k) p.val := by
  rw [List.prod_toFinset _ p.property.support_nodup]
  change walkVertexWeight _ w p.val≤_
  rw [walkVertexWeight_exp]
  have hd := hsep.trans (dist_le_support_walk K pos D hD p.val hx hy)
  have he : 1≤Real.exp (-δ*s)*Real.exp (δ*(p.val.support.map D).sum) := by
    rw [←Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  have h := mul_le_mul_of_nonneg_right he (walkVertexWeight_nonneg _ w hw p.val)
  simpa only [one_mul,mul_assoc] using h

/-- A joint marked-tail bound and a support-incidence norm give exponential
connection decay. The active interactions may be arbitrarily dependent. -/
theorem support_connection_from_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : I → Finset X) (hK : ∀i,(K i).Nonempty)
    (active : Ω → I → Prop) (pos : X → Y) (D w : I → ℝ)
    (hD : ∀i,∀x∈K i,∀y∈K i,dist (pos x) (pos y)≤D i) (hw : ∀i,0≤w i)
    {δ M q s : ℝ} (hδ : 0≤δ) (hM : 0≤M) (hq : 0≤q) (hq1 : q<1)
    (hrow : ∀x,(∑i : I,if x∈K i then
      (Real.exp (δ*D i)*w i)*((K i).card:ℝ) else 0)≤q)
    (htail : ∀S : Finset I,μ.real {ω | ∀i∈S,active ω i}≤M*(∏i∈S,w i))
    (x : X) (Q : Finset X) (hxQ : x∉Q)
    (hsep : ∀y∈Q,s≤dist (pos x) (pos y)) :
    μ.real {ω | ∃y∈Q,(selectedSupportGraph K (active ω)).Reachable x y}≤
      M*Real.exp (-δ*s)*(q/(1-q)) := by
  let G := supportIntersectionGraph K
  let A := Σi : I,Σj : I,G.Path i j
  let E : A → Set Ω := fun a => if x∈K a.1 ∧ ((K a.2.1)∩Q).Nonempty then
    {ω | ∀i∈a.2.2.val.support.toFinset,active ω i} else ∅
  have hcover : {ω | ∃y∈Q,(selectedSupportGraph K (active ω)).Reachable x y}⊆⋃a : A,E a := by
    rintro ω ⟨y,hy,hxy⟩
    have hne : x≠y := by intro he;subst y;exact hxQ hy
    obtain ⟨i,j,hxi,hyj,p,hp⟩ := exists_selected_support_path K (active ω) hne hxy
    apply Set.mem_iUnion.mpr
    refine ⟨⟨i,j,p⟩,?_⟩
    have hv : x∈K i ∧ ((K j)∩Q).Nonempty := ⟨hxi,y,Finset.mem_inter.mpr ⟨hyj,hy⟩⟩
    simp only [E,hv,↓reduceIte,Set.mem_ofPred_eq]
    intro k hk
    exact hp k (List.mem_toFinset.mp hk)
  let w' := fun i => Real.exp (δ*D i)*w i
  have hw' (i : I) : 0≤w' i := mul_nonneg (Real.exp_nonneg _) (hw i)
  have hE (a : A) : μ.real (E a)≤ if x∈K a.1 then
      M*Real.exp (-δ*s)*walkVertexWeight G w' a.2.2.val else 0 := by
    by_cases hv : x∈K a.1 ∧ ((K a.2.1)∩Q).Nonempty
    · rw [if_pos hv.1]
      dsimp only [E]
      rw [ite_eq_left hv]
      obtain ⟨y,hy⟩ := hv.2
      have hp := path_prod_le_exp_weight K pos D w hD hw hδ a.2.2 hv.1
        (Finset.mem_inter.mp hy).1 (hsep y (Finset.mem_inter.mp hy).2)
      exact (htail _).trans ((mul_le_mul_of_nonneg_left hp hM).trans_eq (by ring))
    · simp only [E,hv,↓reduceIte,measureReal_empty]
      split_ifs
      · exact mul_nonneg (mul_nonneg hM (Real.exp_nonneg _)) (walkVertexWeight_nonneg G w' hw' _)
      · exact le_rfl
  calc
    _ ≤μ.real (⋃a : A,E a) := measureReal_mono hcover
    _ ≤∑a : A,μ.real (E a) := measureReal_iUnion_fintype_le E
    _ ≤∑a : A,if x∈K a.1 then M*Real.exp (-δ*s)*walkVertexWeight G w' a.2.2.val else 0 :=
      Finset.sum_le_sum (fun a _ => hE a)
    _ = M*Real.exp (-δ*s)*(∑i : I,if x∈K i then ∑j : I,∑p : G.Path i j,walkVertexWeight G w' p.val else 0) := by
      simp only [A,Fintype.sum_sigma]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hx : x∈K i
      · simp only [hx,↓reduceIte,Finset.mul_sum]
      · simp only [hx,↓reduceIte,Finset.sum_const_zero,mul_zero]
    _ ≤_ := mul_le_mul_of_nonneg_left (support_path_sum_le K hK w' hw' hq hq1 hrow x)
      (mul_nonneg hM (Real.exp_nonneg _))

end WeightedSupportPaths


section ActivationLaws
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical ENNReal BigOperators
open Mettapedia.ProbabilityTheory.ConditionalMoments
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

/-- Conditional independent labels, attached to the unchanged physical law.
No independence of physical events is introduced. -/
def activationLaw (μ : Measure Ω) (p : I → Ω → ℝ) : Measure (Ω×(I → Bool)) :=
  finiteWeightedExtension μ (fun x a => activationWeight (fun i => p i x) a)

lemma measurable_activationWeight (p : I → Ω → ℝ) (hp : ∀i,Measurable (p i)) (a : I → Bool) :
    Measurable (fun x => activationWeight (fun i => p i x) a) := by
  unfold activationWeight
  apply Finset.measurable_prod
  intro i hi
  by_cases ha : a i=true
  · simpa only [ha,↓reduceIte] using hp i
  · simp only [ha,Bool.false_eq_true,↓reduceIte]
    exact measurable_const.sub (hp i)

lemma activationLaw_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : I → Ω → ℝ) (hp : ∀i,Measurable (p i)) (hp0 : ∀i x,0≤p i x) (hp1 : ∀i x,p i x≤1) :
    IsProbabilityMeasure (activationLaw μ p) :=
  finiteWeightedExtension_probability μ _ (measurable_activationWeight p hp)
    (fun x a => activationWeight_nonneg (fun i => hp0 i x) (fun i => hp1 i x) a)
    (fun x => sum_activationWeight _)

/-- A selected label collection pays its deterministic factors while the
physical event retains exactly its original unconditional probability. -/
theorem activationLaw_joint_event_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : I → Ω → ℝ) (hp : ∀i,Measurable (p i)) (hp0 : ∀i x,0≤p i x) (hp1 : ∀i x,p i x≤1)
    (b : I → ℝ) (hb : ∀i x,p i x≤b i) (S : Finset I) (E : Set Ω) (hE : MeasurableSet E) :
    (activationLaw μ p).real {z | z.1∈E ∧ ∀i∈S,z.2 i=true}≤(∏i∈S,b i)*μ.real E := by
  let A := Finset.univ.filter (fun a : I → Bool => ∀i∈S,a i=true)
  have he : {z : Ω×(I → Bool) | z.1∈E ∧ ∀i∈S,z.2 i=true}=E×ˢ(A : Set (I → Bool)) := by
    ext z;simp only [Set.mem_ofPred_eq,Set.mem_prod,Finset.mem_coe,A,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he]
  unfold activationLaw
  rw [measureReal_finiteWeightedExtension_prod μ _ (measurable_activationWeight p hp)
    (fun x a => activationWeight_nonneg (fun i => hp0 i x) (fun i => hp1 i x) a)
    (fun x => sum_activationWeight _) E hE A]
  have h := integral_forced_activation_le μ p hp hp0 hp1 b hb S E
  simpa only [A,Finset.sum_filter] using h

end ActivationLaws



section MarkedActivationConnections
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical Topology ENNReal BigOperators

section
open Mettapedia.ProbabilityTheory.ConditionalMoments
variable {Ω X I : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

/-- A deterministic physical bad mask and conditional shell labels are one
finite witness family; the physical events need not be independent. -/
def combinedActivation (B : Ω → Finset X) (z : Ω×(I → Bool)) : X⊕I → Prop
  | .inl x => x∈B z.1
  | .inr i => z.2 i=true

omit [MeasurableSpace Ω] [Fintype X] [Fintype I] in
lemma combinedActivation_event (B : Ω → Finset X) (S : Finset (X⊕I)) :
    {z : Ω×(I → Bool) | ∀i∈S,combinedActivation B z i}=
      {z | S.toLeft⊆B z.1 ∧ ∀i∈S.toRight,z.2 i=true} := by
  ext z
  constructor
  · intro h
    exact ⟨fun x hx => h (.inl x) (Finset.mem_toLeft.mp hx),
      fun i hi => h (.inr i) (Finset.mem_toRight.mp hi)⟩
  · rintro ⟨hB,ha⟩ i hi
    cases i with
    | inl x => exact hB (Finset.mem_toLeft.mpr hi)
    | inr i => exact ha i (Finset.mem_toRight.mpr hi)

lemma measurableSet_combinedActivation_event (B : Ω → Finset X) (hB : Measurable B)
    (S : Finset (X⊕I)) : MeasurableSet {z : Ω×(I → Bool) | ∀i∈S,combinedActivation B z i} := by
  rw [combinedActivation_event]
  have hm : MeasurableSet {x : Ω | S.toLeft⊆B x} :=
    hB (Set.toFinite {T : Finset X | S.toLeft⊆T}).measurableSet
  have ha : MeasurableSet {a : I → Bool | ∀i∈S.toRight,a i=true} := (Set.toFinite _).measurableSet
  exact (hm.preimage measurable_fst).inter (ha.preimage measurable_snd)

/-- Original physical joint tails and pointwise shell activation bounds
combine multiplicatively under the exact finite label extension. -/
theorem combinedActivation_tail_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → Finset X) (hB : Measurable B) {ρ : ℝ} (_hρ : 0≤ρ)
    (hbad : ∀S : Finset X,μ.real {x | S⊆B x}≤ρ^S.card)
    (p : I → Ω → ℝ) (hp : ∀i,Measurable (p i)) (hp0 : ∀i x,0≤p i x) (hp1 : ∀i x,p i x≤1)
    (b : I → ℝ) (hb0 : ∀i,0≤b i) (hb : ∀i x,p i x≤b i) (S : Finset (X⊕I)) :
    (activationLaw μ p).real {z | ∀i∈S,combinedActivation B z i}≤
      ∏i∈S,Sum.elim (fun _ => ρ) b i := by
  rw [combinedActivation_event]
  have hm : MeasurableSet {x : Ω | S.toLeft⊆B x} :=
    hB (Set.toFinite {T : Finset X | S.toLeft⊆T}).measurableSet
  have h := activationLaw_joint_event_le μ p hp hp0 hp1 b hb S.toRight _ hm
  apply h.trans
  have h' := mul_le_mul_of_nonneg_left (hbad S.toLeft) (Finset.prod_nonneg (s := S.toRight) (fun i _ => hb0 i))
  apply h'.trans_eq
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.prod_const]
  ring

/-- Square-root witness costs give the marked joint tail from one physical
second-moment bound, without changing or conditioning the original law. -/
theorem combinedActivation_marked_tail_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → Finset X) (hB : Measurable B) {ρ : ℝ} (hρ : 0≤ρ)
    (hbad : ∀S : Finset X,μ.real {x | S⊆B x}≤ρ^S.card)
    (p : I → Ω → ℝ) (hp : ∀i,Measurable (p i)) (hp0 : ∀i x,0≤p i x) (hp1 : ∀i x,p i x≤1)
    (b : I → ℝ) (hb0 : ∀i,0≤b i) (hb : ∀i x,p i x≤b i)
    {F : Ω×(I → Bool) → ℝ} (hF : MemLp F 2 (activationLaw μ p)) {M : ℝ} (hM : 0≤M)
    (hsecond : (∫z,(F z)^2 ∂activationLaw μ p)≤M^2) (S : Finset (X⊕I)) :
    ((activationLaw μ p).withDensity (fun z => ENNReal.ofReal |F z|)).real
      {z | ∀i∈S,combinedActivation B z i}≤M*(∏i∈S,Real.sqrt (Sum.elim (fun _ => ρ) b i)) := by
  have := activationLaw_probability μ p hp hp0 hp1
  apply abs_marked_measure_tail_le _ hF hM (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)) hsecond
    _ (measurableSet_combinedActivation_event B hB S)
  have ht := combinedActivation_tail_le μ B hB hρ hbad p hp hp0 hp1 b hb0 hb S
  apply ht.trans_eq
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  symm
  apply Real.sq_sqrt
  cases i with
  | inl x => exact hρ
  | inr i => exact hb0 i


end

section
variable {I X Y Ω : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [PseudoMetricSpace Y] [MeasurableSpace Ω]

/-- A finite source patch costs only its cardinality; the target patch is
already absorbed by the endpoint sum in the support-path estimate. -/
theorem support_patch_connection_le
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : I → Finset X) (hK : ∀i,(K i).Nonempty)
    (active : Ω → I → Prop) (pos : X → Y) (D w : I → ℝ)
    (hD : ∀i,∀x∈K i,∀y∈K i,dist (pos x) (pos y)≤D i) (hw : ∀i,0≤w i)
    {δ M q s : ℝ} (hδ : 0≤δ) (hM : 0≤M) (hq : 0≤q) (hq1 : q<1)
    (hrow : ∀x,(∑i : I,if x∈K i then
      (Real.exp (δ*D i)*w i)*((K i).card:ℝ) else 0)≤q)
    (htail : ∀S : Finset I,μ.real {ω | ∀i∈S,active ω i}≤M*(∏i∈S,w i))
    (P Q : Finset X) (hPQ : Disjoint P Q)
    (hsep : ∀x∈P,∀y∈Q,s≤dist (pos x) (pos y)) :
    μ.real {ω | ∃x∈P,∃y∈Q,(selectedSupportGraph K (active ω)).Reachable x y}≤
      (P.card:ℝ)*M*Real.exp (-δ*s)*(q/(1-q)) := by
  let E := fun x : P => {ω | ∃y∈Q,(selectedSupportGraph K (active ω)).Reachable x.val y}
  have he : {ω | ∃x∈P,∃y∈Q,(selectedSupportGraph K (active ω)).Reachable x y}=⋃x : P,E x := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,E]
    constructor
    · rintro ⟨x,hx,y,hy,hxy⟩
      exact ⟨⟨x,hx⟩,y,hy,hxy⟩
    · rintro ⟨x,y,hy,hxy⟩
      exact ⟨x.val,x.property,y,hy,hxy⟩
  rw [he]
  apply (measureReal_iUnion_fintype_le E).trans
  have h (x : P) : μ.real (E x)≤M*Real.exp (-δ*s)*(q/(1-q)) :=
    support_connection_from_le μ K hK active pos D w hD hw hδ hM hq hq1 hrow htail x.val Q
      (fun hxQ => (Finset.disjoint_left.mp hPQ) x.property hxQ) (hsep x.val x.property)
  apply (Finset.sum_le_sum (fun x _ => h x)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  ring

end

end MarkedActivationConnections


lemma sqrt_exp_shell_envelope {a A K R : ℝ} (ha : 0≤a) (hA : 0≤A) (hK : 0≤K)
    (hsmall : 32*A*K*Real.exp (-a*R)≤1) (m : ℕ) :
    Real.sqrt (Real.exp (32*A*K*Real.exp (-a*(R+(m:ℝ))))-1)≤
      Real.sqrt (96*A*K)*Real.exp (-(a/2)*(R+(m:ℝ))) := by
  let u := 32*A*K*Real.exp (-a*(R+(m:ℝ)))
  have hu : 0≤u := by dsimp [u];positivity
  have hu1 : u≤1 := by
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (mul_nonneg (by norm_num) hA) hK)).trans hsmall
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have he:=abs_exp_sub_one_le_abs_mul_exp_abs u
  rw [abs_of_nonneg hu,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu))] at he
  have he3 : Real.exp u-1≤3*u := by
    apply he.trans
    have h:=mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hu1).trans Real.exp_one_lt_three.le) hu
    simpa only [mul_comm] using h
  apply (Real.sqrt_le_sqrt he3).trans_eq
  have heq : 3*u=(96*A*K)*Real.exp (-a*(R+(m:ℝ))) := by dsimp [u];ring
  rw [heq,Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hA) hK),←Real.exp_half]
  congr 2
  ring

/-- An explicit choice pays any fixed linear prefactor against the common
exponential decay. The prefactor and exponential cost are controlled simultaneously. -/
lemma linear_exp_budget {D ρ : ℝ} (hD : 0≤D) (hρ : 1≤ρ) (hsize : 4194304*D≤ρ) :
    D*(1+ρ)*Real.exp (-ρ/128)≤1/64 := by
  have hp : 0<ρ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hρ
  have he := Real.pow_div_factorial_le_exp (ρ/128) (by positivity) 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
  have hnum : D*(1+ρ)≤ρ^2/2097152 := by
    have h1:=mul_le_mul_of_nonneg_left (show 1+ρ≤2*ρ by linarith) hD
    have h2:=mul_le_mul_of_nonneg_right hsize (show 0≤ρ by positivity)
    nlinarith
  rw [show -ρ/128=-(ρ/128) by ring,Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  nlinarith

end Mettapedia.ProbabilityTheory.FiniteWitnesses
