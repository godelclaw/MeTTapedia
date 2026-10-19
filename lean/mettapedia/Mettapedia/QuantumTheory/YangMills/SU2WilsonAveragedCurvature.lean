import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizer
import Mettapedia.QuantumTheory.YangMills.WilsonBianchi

/-!
# Finite-field curvature estimates for averaged SU(2) paths

Local fine-plaquette bounds keep the actual quaternion path means away
from zero, independently of volume. The resulting normalizer estimate
uses local admissibility rather than a small total action.

The four-factor averaging identity retains all six centered pair terms.
Each coherent translated loop is tiled by four actual transported fine
plaquettes in an explicit noncommutative order. No link logarithm,
commuting-field replacement or change to the normalized kernel is used.

`action_comparison` bounds the square root of the actual coarse Wilson
energy by `(1 + 65536 * sqrt epsilon)` times the fine value, plus eight
square roots of the actual soft penalty. Its constants precede volume and
fields. The associated polar block has zero soft penalty. Repeated use
requires a summable sequence of local curvature radii; this estimate alone
is neither a depth-uniform history barrier nor a bound after Haar integration.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonBlockIntegration

lemma relativeLink_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε) (hU : ∀p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (l : Link 4 (doubleIndex n)) : relativeLink U l≤512*ε := by
  have h := gaugeFix_relative_local_le length length_conjugate U l
  simp_rw [length_sq_potential] at h
  have hs : (∑p∈linkNeighborhood l,potential (holonomy (fun i => U (linkAt p i))))≤8*ε := by
    calc
      _ ≤ ∑_p∈linkNeighborhood l,ε := sum_le_sum (fun p _ => hU p)
      _ = ((linkNeighborhood l).card:ℝ)*ε := by simp
      _ ≤ 8*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast card_linkNeighborhood_le l) hε
  rw [←mul_sum] at h
  change 4*relativeLink U l≤_ at h
  linarith

lemma path_potential_bound {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε) (hU : ∀p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (l : Link 4 n) (b : MaxwellAveragedBlock.Cell 4) :
    potential (path U l b*(blockField U l)⁻¹)≤2048*ε := by
  have h := path_potential_le U l b
  have h0 := relativeLink_le U hε hU (MaxwellAveragedBlock.cellPoint l.1 b,l.2)
  have h1 := relativeLink_le U hε hU (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)
  linarith

theorem meanDefect_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε) (hU : ∀p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i => U (linkAt p i)))≤ε) (l : Link 4 n) :
    meanDefect U l≤2048*ε := by
  rw [meanDefect_eq]
  calc
    _ ≤ (1/16:ℝ)*∑_b : MaxwellAveragedBlock.Cell 4,2048*ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun b _ => path_potential_bound U hε hU l b)) (by norm_num)
    _ = _ := by norm_num [MaxwellAveragedBlock.Cell];ring

theorem norm_mean_lower {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε) (hU : ∀p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i => U (linkAt p i)))≤ε) (l : Link 4 n) :
    1-2048*ε≤‖mean U l‖ := by
  have hd := meanDefect_le U hε hU l
  have hn := SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l
  linarith

theorem norm_mean_ge_half {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/4096) (hU : ∀p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i => U (linkAt p i)))≤ε) (l : Link 4 n) :
    (1/2:ℝ)≤‖mean U l‖ := by
  have h := norm_mean_lower U hε hU l
  linarith

theorem jointCost_error_of_plaquette_le {n : ℕ} {α β ε : ℝ} (hs : 0≤α*β)
    (hε : 0≤ε) (hε1 : ε≤1/4096)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n))
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε) :
    0≤jointCost β α V U-β*classicalAction α V U ∧
      jointCost β α V U-β*classicalAction α V U≤16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U :=
  SU2WilsonAveragedNormalizer.jointCost_error hs V U (norm_mean_ge_half U hε hε1 hU)

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical
abbrev PathIndex := MaxwellAveragedBlock.Cell 4

def average (P : PathIndex → ℍ) : ℍ := (1/16:ℝ) • ∑ b,P b

lemma sum_eq_smul_average (P : PathIndex → ℍ) : (∑b,P b)=(16:ℝ) • average P := by
  simp [average,smul_smul]

lemma average_const (q : ℍ) : average (fun _ => q)=q := by
  simp only [average,sum_const,card_univ]
  norm_num only [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

lemma average_add (P Q : PathIndex → ℍ) :
    average (fun b => P b+Q b)=average P+average Q := by
  simp [average,sum_add_distrib,smul_add]

lemma average_sub (P Q : PathIndex → ℍ) :
    average (fun b => P b-Q b)=average P-average Q := by
  simp [average,sum_sub_distrib,smul_sub]

lemma average_mul_const (P : PathIndex → ℍ) (q : ℍ) :
    average (fun b => P b*q)=average P*q := by
  simp [average,sum_mul]

lemma average_const_mul (q : ℍ) (P : PathIndex → ℍ) :
    average (fun b => q*P b)=q*average P := by
  simp [average,mul_sum]

lemma average_centered (P : PathIndex → ℍ) : average (fun b => P b-average P)=0 := by
  rw [average_sub,average_const,sub_self]

lemma average_norm_le (P : PathIndex → ℍ) :
    ‖average P‖≤(1/16:ℝ)*∑b,‖P b‖ := by
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)

lemma norm_average_le_one (P : PathIndex → ℍ) (hP : ∀b,‖P b‖≤1) :
    ‖average P‖≤1 := by
  calc
    _ ≤ (1/16:ℝ)*∑b,‖P b‖ := average_norm_le P
    _ ≤ (1/16:ℝ)*∑_b : PathIndex,(1:ℝ) := by gcongr with b;exact hP b
    _ = 1 := by norm_num [PathIndex,MaxwellAveragedBlock.Cell]

lemma average_centered_norm_sq (P : PathIndex → ℍ) (hP : ∀b,‖P b‖=1) :
    (1/16:ℝ)*∑b,‖P b-average P‖^2=1-‖average P‖^2 := by
  have hi : ∑b,⟪P b,average P⟫_ℝ=(16:ℝ)*‖average P‖^2 := by
    rw [←sum_inner,sum_eq_smul_average,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real,hP,one_pow]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,hi]
  norm_num [PathIndex,MaxwellAveragedBlock.Cell]
  ring

def product4 (q : Fin 4 → ℍ) : ℍ := q 0*q 1*q 2*q 3

def centeredRemainder (q m : Fin 4 → ℍ) : ℍ :=
  (q 0-m 0)*(q 1-m 1)*q 2*q 3+
  (q 0-m 0)*m 1*(q 2-m 2)*q 3+
  (q 0-m 0)*m 1*m 2*(q 3-m 3)+
  m 0*(q 1-m 1)*(q 2-m 2)*q 3+
  m 0*(q 1-m 1)*m 2*(q 3-m 3)+
  m 0*m 1*(q 2-m 2)*(q 3-m 3)

lemma ordered_centered_expansion (q m : Fin 4 → ℍ) :
    product4 q-product4 m=centeredRemainder q m+
      ((q 0-m 0)*m 1*m 2*m 3+m 0*(q 1-m 1)*m 2*m 3+
        m 0*m 1*(q 2-m 2)*m 3+m 0*m 1*m 2*(q 3-m 3)) := by
  unfold product4 centeredRemainder
  noncomm_ring

lemma norm_centeredRemainder_le (q m : Fin 4 → ℍ)
    (hq : ∀i,‖q i‖≤1) (hm : ∀i,‖m i‖≤1) :
    ‖centeredRemainder q m‖≤(3/2:ℝ)*∑i,‖q i-m i‖^2 := by
  have hs : ∀a b : ℍ,‖a‖*‖b‖≤(‖a‖^2+‖b‖^2)/2 := by
    intro a b
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  have hp (a b c d : ℍ) (hc : ‖c‖≤1) (hd : ‖d‖≤1) :
      ‖a‖*‖b‖*‖c‖*‖d‖≤(‖a‖^2+‖b‖^2)/2 := by
    calc
      _ ≤ ‖a‖*‖b‖*1*1 := by gcongr
      _ ≤ _ := by simpa using hs a b
  have h1 := hp (q 0-m 0) (q 1-m 1) (q 2) (q 3) (hq 2) (hq 3)
  have h2 := hp (q 0-m 0) (q 2-m 2) (m 1) (q 3) (hm 1) (hq 3)
  have h3 := hp (q 0-m 0) (q 3-m 3) (m 1) (m 2) (hm 1) (hm 2)
  have h4 := hp (q 1-m 1) (q 2-m 2) (m 0) (q 3) (hm 0) (hq 3)
  have h5 := hp (q 1-m 1) (q 3-m 3) (m 0) (m 2) (hm 0) (hm 2)
  have h6 := hp (q 2-m 2) (q 3-m 3) (m 0) (m 1) (hm 0) (hm 1)
  unfold centeredRemainder
  calc
    _ ≤ ‖(q 0-m 0)*(q 1-m 1)*q 2*q 3‖+
      ‖(q 0-m 0)*m 1*(q 2-m 2)*q 3‖+
      ‖(q 0-m 0)*m 1*m 2*(q 3-m 3)‖+
      ‖m 0*(q 1-m 1)*(q 2-m 2)*q 3‖+
      ‖m 0*(q 1-m 1)*m 2*(q 3-m 3)‖+
      ‖m 0*m 1*(q 2-m 2)*(q 3-m 3)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul,Fin.sum_univ_four]
      simp only [mul_comm,mul_left_comm,mul_assoc] at h1 h2 h3 h4 h5 h6 ⊢
      linarith

lemma average_product4_remainder (P : Fin 4 → PathIndex → ℍ) :
    average (fun b => product4 (fun i => P i b))-product4 (fun i => average (P i))=
      average (fun b => centeredRemainder (fun i => P i b) (fun i => average (P i))) := by
  rw [←average_const (product4 (fun i => average (P i))),←average_sub]
  simp_rw [ordered_centered_expansion,average_add,average_mul_const,average_const_mul,average_centered,
    mul_zero,zero_mul,add_zero]

lemma norm_average_product4_sub_le (P : Fin 4 → PathIndex → ℍ) (hP : ∀i b,‖P i b‖=1) :
    ‖average (fun b => product4 (fun i => P i b))-product4 (fun i => average (P i))‖≤
      (3/2:ℝ)*∑i,(1-‖average (P i)‖^2) := by
  rw [average_product4_remainder]
  calc
    _ ≤ (1/16:ℝ)*∑b,‖centeredRemainder (fun i => P i b) (fun i => average (P i))‖ := average_norm_le _
    _ ≤ (1/16:ℝ)*∑b,(3/2:ℝ)*∑i,‖P i b-average (P i)‖^2 := by
      gcongr with b
      exact norm_centeredRemainder_le _ _ (fun i => le_of_eq (hP i b))
        (fun i => norm_average_le_one (P i) (fun b => le_of_eq (hP i b)))
    _ = (3/2:ℝ)*∑i,(1/16:ℝ)*∑b,‖P i b-average (P i)‖^2 := by
      rw [←mul_sum,sum_comm,←mul_sum]
      ring
    _ = _ := by simp_rw [average_centered_norm_sq _ (hP _)]

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedKernel SU2WilsonBlockIntegration

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

lemma average_star (P : PathIndex → ℍ) : average (fun b => star (P b))=star (average P) := by
  simp only [average,star_smul,star_trivial,star_sum]

def oriented (q : Fin 4 → ℍ) : Fin 4 → ℍ := ![q 0,q 1,star (q 2),star (q 3)]

lemma norm_oriented (q : Fin 4 → ℍ) (i : Fin 4) : ‖oriented q i‖=‖q i‖ := by
  fin_cases i <;> simp [oriented]

lemma norm_oriented_sub (q m : Fin 4 → ℍ) (i : Fin 4) :
    ‖oriented q i-oriented m i‖=‖q i-m i‖ := by
  fin_cases i <;> simp [oriented,←star_sub]

lemma average_oriented (P : Fin 4 → PathIndex → ℍ) (i : Fin 4) :
    average (fun b => oriented (fun j => P j b) i)=oriented (fun j => average (P j)) i := by
  fin_cases i <;> simp [oriented,average_star]

lemma product4_oriented (v : Fin 4 → SU2) :
    product4 (oriented (fun i => quaternion (v i)))=quaternion (holonomy v) := by
  simp only [product4,oriented,holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]

lemma norm_product4_sub_le (q m : Fin 4 → ℍ)
    (hq : ∀i,‖q i‖≤1) (hm : ∀i,‖m i‖≤1) :
    ‖product4 q-product4 m‖≤∑i,‖q i-m i‖ := by
  have hmul (a b c d : ℍ) (hb : ‖b‖≤1) (hc : ‖c‖≤1) :
      ‖a*b-c*d‖≤‖a-c‖+‖b-d‖ := by
    have he : a*b-c*d=(a-c)*b+c*(b-d) := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖(a-c)*b‖+‖c*(b-d)‖ := norm_add_le _ _
      _ ≤ ‖a-c‖*1+1*‖b-d‖ := by simp only [norm_mul];gcongr
      _ = _ := by ring
  have hm01 : ‖m 0*m 1‖≤1 := by
    rw [norm_mul]
    calc
      ‖m 0‖*‖m 1‖ ≤ 1*1 := mul_le_mul (hm 0) (hm 1) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hm012 : ‖m 0*m 1*m 2‖≤1 := by
    rw [norm_mul]
    calc
      ‖m 0*m 1‖*‖m 2‖ ≤ 1*1 := mul_le_mul hm01 (hm 2) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h1 := hmul (q 0) (q 1) (m 0) (m 1) (hq 1) (hm 0)
  have h2 := hmul (q 0*q 1) (q 2) (m 0*m 1) (m 2) (hq 2) hm01
  have h3 := hmul (q 0*q 1*q 2) (q 3) (m 0*m 1*m 2) (m 3) (hq 3) hm012
  unfold product4
  rw [Fin.sum_univ_four]
  linarith

lemma norm_unit_sub_center_le (v : SU2) (q : ℍ) (hq : ‖q‖≤1) :
    ‖quaternion v-q‖≤1-‖q‖+2*Real.sqrt (‖q‖-pairing v q) := by
  have hg : 0≤‖q‖-pairing v q := sub_nonneg.mpr (abs_le.mp (abs_pairing_le v q)).2
  have hs := Real.sq_sqrt hg
  have he : ‖quaternion v-q‖^2=(1-‖q‖)^2+2*(‖q‖-pairing v q) := by
    rw [norm_sub_sq_real,norm_quaternion,pairing]
    ring
  nlinarith [norm_nonneg (quaternion v-q),Real.sqrt_nonneg (‖q‖-pairing v q)]

def meanLoop {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) : ℍ :=
  product4 (oriented (fun i => mean U (linkAt p i)))

lemma norm_coherent_sub_meanLoop_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) :
    ‖average (fun b => quaternion (holonomy (fun i => path U (linkAt p i) b)))-meanLoop U p‖≤
      3*∑i,meanDefect U (linkAt p i) := by
  let P : Fin 4 → PathIndex → ℍ := fun i b => oriented (fun j => quaternion (path U (linkAt p j) b)) i
  have hP : ∀i b,‖P i b‖=1 := by intro i b;change ‖oriented _ i‖=1;rw [norm_oriented];simp
  have hm (i : Fin 4) : average (P i)=oriented (fun j => mean U (linkAt p j)) i :=
    average_oriented _ i
  have hn (i : Fin 4) : ‖average (P i)‖=‖mean U (linkAt p i)‖ := by rw [hm,norm_oriented]
  have he (b : PathIndex) : product4 (fun i => P i b)=quaternion (holonomy (fun i => path U (linkAt p i) b)) :=
    product4_oriented _
  have h := norm_average_product4_sub_le P hP
  simp_rw [he,hm] at h
  simp_rw [norm_oriented] at h
  calc
    _ ≤ (3/2:ℝ)*∑i,(1-‖mean U (linkAt p i)‖^2) := h
    _ ≤ _ := by
      have hh := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 4))) => one_sub_norm_mean_sq_le U (linkAt p i))
      rw [←mul_sum] at hh
      linarith

lemma norm_holonomy_sub_meanLoop_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (V : Link 4 n → SU2) (p : Plaquette 4 n) :
    ‖quaternion (holonomy (fun i => V (linkAt p i)))-meanLoop U p‖≤
      (∑i,meanDefect U (linkAt p i))+2*∑i,Real.sqrt (‖mean U (linkAt p i)‖-pairing (V (linkAt p i)) (mean U (linkAt p i))) := by
  have h := norm_product4_sub_le
    (oriented (fun i => quaternion (V (linkAt p i)))) (oriented (fun i => mean U (linkAt p i)))
    (fun i => by rw [norm_oriented];simp) (fun i => by rw [norm_oriented];exact norm_mean_le U _)
  rw [product4_oriented] at h
  simp_rw [norm_oriented_sub] at h
  calc
    _ ≤ ∑i,‖quaternion (V (linkAt p i))-mean U (linkAt p i)‖ := h
    _ ≤ ∑i,(meanDefect U (linkAt p i)+2*Real.sqrt (‖mean U (linkAt p i)‖-pairing (V (linkAt p i)) (mean U (linkAt p i)))) := by
      apply sum_le_sum
      intro i _
      have h1 := norm_unit_sub_center_le (V (linkAt p i)) (mean U (linkAt p i)) (norm_mean_le U _)
      have h2 := SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U (linkAt p i)
      linarith
    _ = _ := by rw [sum_add_distrib,←mul_sum]

lemma sum_linkAt_total {n : ℕ} (f : Link 4 n → ℝ) :
    (∑p : Plaquette 4 n,∑i : Fin 4,f (linkAt p i))=6*∑l,f l := by
  have ht (μ ν : Fin 4) : (∑x : Site 4 n,f (x+step μ,ν))=∑x,f (x,ν) :=
    Equiv.sum_comp (Equiv.addRight (step μ)) (fun x => f (x,ν))
  rw [Fintype.sum_prod_type,sum_comm]
  have hp (a : Plane 4) : (∑x : Site 4 n,∑i : Fin 4,f (linkAt (x,a) i))=
      2*(∑x : Site 4 n,f (x,a.1.1))+2*(∑x : Site 4 n,f (x,a.1.2)) := by
    simp only [Fin.sum_univ_four]
    change (∑x : Site 4 n,(f (x,a.1.1)+f (x+step a.1.1,a.1.2)+
      f (x+step a.1.2,a.1.1)+f (x,a.1.2)))= _
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,ht,ht]
    ring
  simp_rw [hp]
  rw [PathBlock.sum_plane_four,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four,sum_add_distrib]
  ring

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonBlockIntegration MaxwellAveragedBlock

section OrderedGeometry
variable {E : Type*} [Group E]

def segment {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ : Fin 4) : E :=
  U (x,μ)*U (x+step μ,μ)

def rectangle {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (a : Plane 4) : E :=
  segment U x a.1.1 * segment U (x+step a.1.1+step a.1.1) a.1.2 *
    (segment U (x+step a.1.2+step a.1.2) a.1.1)⁻¹ * (segment U x a.1.2)⁻¹

def rectangleSource {n : ℕ} (x : Site 4 n) (a : Plane 4) : Fin 4 → Plaquette 4 n :=
  ![(x+step a.1.1,a),(x,a),(x+step a.1.1+step a.1.2,a),(x+step a.1.2,a)]

def rectangleTransport {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (a : Plane 4) : Fin 4 → E :=
  ![U (x,a.1.1),1,U (x,a.1.2)*U (x+step a.1.2,a.1.1),U (x,a.1.2)]

def rectangleFace {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (a : Plane 4) (i : Fin 4) : E :=
  rectangleTransport U x a i * holonomy (fun j => U (linkAt (rectangleSource x a i) j)) *
    (rectangleTransport U x a i)⁻¹

lemma rectangle_eq_product {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (a : Plane 4) :
    rectangle U x a=(List.ofFn (rectangleFace U x a)).prod := by
  simp only [rectangle,segment,rectangleFace,rectangleTransport,rectangleSource,
    List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,holonomy,linkAt,mul_one,one_mul,inv_one]
  simp only [add_comm,add_left_comm]
  group

def coherentLoop {n : ℕ} (U : Link 4 (doubleIndex n) → E) (p : Plaquette 4 n) (b : Cell 4) : E :=
  holonomy (fun i => path U (linkAt p i) b)

lemma coherentLoop_eq_rectangle {n : ℕ} (U : Link 4 (doubleIndex n) → E)
    (p : Plaquette 4 n) (b : Cell 4) :
    coherentLoop U p b=connector U p.1 b * rectangle U (cellPoint p.1 b) p.2 * (connector U p.1 b)⁻¹ := by
  simp only [coherentLoop,holonomy,linkAt,path,rectangle,segment,cellPoint_step,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]
  simp only [add_comm,add_left_comm]
  group

def transportedFace {n : ℕ} (U : Link 4 (doubleIndex n) → E)
    (p : Plaquette 4 n) (b : Cell 4) (i : Fin 4) : E :=
  connector U p.1 b * rectangleFace U (cellPoint p.1 b) p.2 i * (connector U p.1 b)⁻¹

lemma coherentLoop_eq_product {n : ℕ} (U : Link 4 (doubleIndex n) → E)
    (p : Plaquette 4 n) (b : Cell 4) :
    coherentLoop U p b=(List.ofFn (transportedFace U p b)).prod := by
  rw [coherentLoop_eq_rectangle,rectangle_eq_product]
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,transportedFace]
  group
end OrderedGeometry

lemma potential_transportedFace {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) (b : Cell 4) (i : Fin 4) :
    potential (transportedFace U p b i)=
      potential (holonomy (fun j => U (linkAt (rectangleSource (cellPoint p.1 b) p.2 i) j))) := by
  simp only [transportedFace,rectangleFace,WilsonBianchi.potential_conjugate]

lemma rectangleSource_sum {n : ℕ} (x : Site 4 n) (a : Plane 4) {M : Type*} [AddCommMonoid M]
    (f : Plaquette 4 n → M) :
    (∑i,f (rectangleSource x a i))=∑i : Fin 4,f (x+patchOffset a.1.1 a.1.2 i,a) := by
  simp only [Fin.sum_univ_four,rectangleSource,patchOffset,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,add_zero]
  ac_rfl

lemma sum_rectangleSources {n : ℕ} (f : Plaquette 4 (doubleIndex n) → ℝ) :
    (∑p : Plaquette 4 n,∑b : Cell 4,∑i : Fin 4,
      f (rectangleSource (cellPoint p.1 b) p.2 i))=4*∑q,f q := by
  simp_rw [rectangleSource_sum]
  rw [Fintype.sum_prod_type]
  change (∑x : Site 4 n,∑a : Plane 4,∑b : Cell 4,∑i : Fin 4,
    f (cellPoint x b+patchOffset a.1.1 a.1.2 i,a))= _
  rw [sum_comm]
  have he (a : Plane 4) :
      (∑x : Site 4 n,∑b : Cell 4,∑i : Fin 4,
        f (cellPoint x b+patchOffset a.1.1 a.1.2 i,a))=4*∑z : Site 4 (doubleIndex n),f (z,a) := by
    calc
      _ = ∑i : Fin 4,∑x : Site 4 n,∑b : Cell 4,
          f (cellPoint x b+patchOffset a.1.1 a.1.2 i,a) := by
        simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
      _ = ∑_i : Fin 4,∑z : Site 4 (doubleIndex n),f (z,a) := by
        apply sum_congr rfl
        intro i _
        exact sum_cells_shift (fun z => f (z,a)) _
      _ = _ := by simp
  simp_rw [he]
  rw [←mul_sum,Fintype.sum_prod_type,sum_comm]

lemma norm_rectangle_error_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) (b : Cell 4) :
    ‖(∑i,(quaternion (transportedFace U p b i)-1))-(quaternion (coherentLoop U p b)-1)‖≤
      4*∑i,potential (holonomy (fun j => U (linkAt (rectangleSource (cellPoint p.1 b) p.2 i) j))) := by
  have h := WilsonBianchi.norm_product_linear_error_le (List.ofFn (transportedFace U p b))
  rw [←coherentLoop_eq_product,List.map_ofFn,List.sum_ofFn,List.map_ofFn,List.sum_ofFn] at h
  simp only [Function.comp_apply] at h
  have hs := sq_sum_le_card_mul_sum_sq (s:=univ)
    (f:=fun i : Fin 4 => ‖quaternion (transportedFace U p b i)-1‖)
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hs
  simp_rw [norm_quaternion_sub_one_sq,potential_transportedFace] at hs
  rw [←mul_sum] at hs
  linarith

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel SU2WilsonBlockIntegration

section FiniteNorm
variable {ι : Type*} [Fintype ι]

/-- Counting L2 norm of a finite real array. -/
def rootSumSq (f : ι → ℝ) : ℝ := Real.sqrt (∑i,(f i)^2)

lemma rootSumSq_nonneg (f : ι → ℝ) : 0≤rootSumSq f := Real.sqrt_nonneg _

lemma rootSumSq_sq (f : ι → ℝ) : (rootSumSq f)^2=∑i,(f i)^2 :=
  Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg (f i)))

lemma rootSumSq_mono {f g : ι → ℝ} (hf : ∀i,0≤f i) (hfg : ∀i,f i≤g i) :
    rootSumSq f≤rootSumSq g := by
  apply Real.sqrt_le_sqrt
  exact sum_le_sum (fun i _ => (sq_le_sq₀ (hf i) ((hf i).trans (hfg i))).mpr (hfg i))

lemma rootSumSq_add_le (f g : ι → ℝ) :
    rootSumSq (fun i => f i+g i)≤rootSumSq f+rootSumSq g := by
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset ι) f g
  have he : (∑i,(f i+g i)^2)=(∑i,(f i)^2)+2*(∑i,f i*g i)+(∑i,(g i)^2) := by
    calc
      _ = ∑i,((f i)^2+2*(f i*g i)+(g i)^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,←mul_sum]
  apply (Real.sqrt_le_left (add_nonneg (rootSumSq_nonneg f) (rootSumSq_nonneg g))).mpr
  rw [he]
  change _ ≤ (rootSumSq f+rootSumSq g)^2
  change (∑i,f i*g i)≤rootSumSq f*rootSumSq g at hc
  nlinarith [rootSumSq_sq f,rootSumSq_sq g]

lemma rootSumSq_const_mul (a : ℝ) (ha : 0≤a) (f : ι → ℝ) :
    rootSumSq (fun i => a*f i)=a*rootSumSq f := by
  unfold rootSumSq
  simp only [mul_pow,←mul_sum]
  rw [Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

lemma rootSumSq_le_of_sq_le (f : ι → ℝ) {a : ℝ} (ha : 0≤a)
    (h : (∑i,(f i)^2)≤a^2) : rootSumSq f≤a := (Real.sqrt_le_left ha).mpr h
end FiniteNorm

lemma norm_average_sum4_sq_le (f : PathIndex → Fin 4 → ℍ) :
    ‖average (fun b => ∑i,f b i)‖^2≤(1/4:ℝ)*∑b,∑i,‖f b i‖^2 := by
  let F : PathIndex × Fin 4 → ℍ := fun bi => f bi.1 bi.2
  have hn := norm_sum_le (univ : Finset (PathIndex × Fin 4)) F
  have hs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun bi : PathIndex × Fin 4 => ‖F bi‖)
  norm_num only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    PathIndex,MaxwellAveragedBlock.Cell,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hs
  have hsq : ‖∑bi,F bi‖^2≤(∑bi,‖F bi‖)^2 := by
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr hn
  simp only [Fintype.sum_prod_type,F] at hs hsq
  rw [average,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  nlinarith

/-- Mean Wilson cost of the four-face rectangle over all sixteen translates. -/
def sourceBudget {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) : ℝ :=
  (1/16:ℝ)*∑b : PathIndex,∑i : Fin 4,
    potential (holonomy (fun j => U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j)))

/-- The actual parallel-transported fine face chords, before product remainders. -/
def sourceLinear {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) : ℍ :=
  average (fun b => ∑i : Fin 4,(quaternion (transportedFace U p b i)-1))

lemma sourceBudget_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    0≤sourceBudget U p := by
  unfold sourceBudget
  apply mul_nonneg (by norm_num)
  exact sum_nonneg (fun b _ => sum_nonneg (fun i _ => (potential_bounds _).1))

lemma sourceBudget_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) {ε : ℝ}
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (p : Plaquette 4 n) : sourceBudget U p≤4*ε := by
  unfold sourceBudget
  calc
    _ ≤ (1/16:ℝ)*∑_b : PathIndex,∑_i : Fin 4,ε := by
      gcongr with b _ i
      exact hU _
    _ = _ := by norm_num [PathIndex,MaxwellAveragedBlock.Cell];ring

lemma sum_sourceBudget {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p,sourceBudget U p)=(1/4:ℝ)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  simp only [sourceBudget,←mul_sum]
  rw [sum_rectangleSources (fun q => potential (holonomy (fun j => U (linkAt q j)))),SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  ring

lemma sum_sourceLinear_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p,‖sourceLinear U p‖^2)≤2*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have hp (p : Plaquette 4 n) : ‖sourceLinear U p‖^2≤8*sourceBudget U p := by
    have h := norm_average_sum4_sq_le (fun b i => quaternion (transportedFace U p b i)-1)
    simp_rw [norm_quaternion_sub_one_sq,potential_transportedFace] at h
    simp only [←mul_sum] at h
    change ‖sourceLinear U p‖^2≤_ at h
    unfold sourceBudget
    linarith
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) => hp p)
  rw [←mul_sum,sum_sourceBudget] at h
  linarith

lemma norm_coherent_linear_error_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) :
    ‖(average (fun b => quaternion (coherentLoop U p b))-1)-sourceLinear U p‖≤4*sourceBudget U p := by
  have he : (average (fun b => quaternion (coherentLoop U p b))-1)-sourceLinear U p=
      average (fun b => (quaternion (coherentLoop U p b)-1)-
        ∑i : Fin 4,(quaternion (transportedFace U p b i)-1)) := by
    rw [average_sub,average_sub,average_const]
    rfl
  rw [he]
  calc
    _ ≤ (1/16:ℝ)*∑b,‖(quaternion (coherentLoop U p b)-1)-
        ∑i : Fin 4,(quaternion (transportedFace U p b i)-1)‖ := average_norm_le _
    _ ≤ (1/16:ℝ)*∑b,4*∑i : Fin 4,
        potential (holonomy (fun j => U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j))) := by
      gcongr with b
      rw [norm_sub_rev]
      exact norm_rectangle_error_le U p b
    _ = _ := by simp only [sourceBudget,←mul_sum];ring


/-- Four link mean defects around an actual coarse plaquette. -/
def defectBudget {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) : ℝ :=
  ∑i : Fin 4,meanDefect U (linkAt p i)

/-- The single-link summand of the existing classical soft penalty. -/
def softGap {n : ℕ} (V : Link 4 n → SU2) (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) : ℝ :=
  ‖mean U l‖-pairing (V l) (mean U l)

lemma softGap_nonneg {n : ℕ} (V : Link 4 n → SU2) (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    0≤softGap V U l := sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) (mean U l))).2

def softRootBudget {n : ℕ} (V : Link 4 n → SU2) (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) : ℝ := ∑i : Fin 4,Real.sqrt (softGap V U (linkAt p i))

lemma defectBudget_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    0≤defectBudget U p := sum_nonneg (fun i _ => meanDefect_nonneg U (linkAt p i))

lemma defectBudget_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) {ε : ℝ} (hε : 0≤ε)
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (p : Plaquette 4 n) : defectBudget U p≤8192*ε := by
  calc
    _ ≤ ∑_i : Fin 4,2048*ε := sum_le_sum (fun i _ => meanDefect_le U hε hU (linkAt p i))
    _ = _ := by simp;ring

lemma sum_defectBudget_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p,defectBudget U p)≤6144*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  unfold defectBudget
  rw [sum_linkAt_total]
  linarith [sum_meanDefect_le U]

lemma rootSumSq_defectBudget_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) {ε : ℝ} (hε : 0≤ε)
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε) :
    rootSumSq (defectBudget U)≤8192*Real.sqrt ε*
      Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U) := by
  have hS := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  apply rootSumSq_le_of_sq_le _ (by positivity)
  have hp (p : Plaquette 4 n) : (defectBudget U p)^2≤(8192*ε)*defectBudget U p := by
    nlinarith [mul_le_mul_of_nonneg_right (defectBudget_le U hε hU p) (defectBudget_nonneg U p)]
  have hs := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) => hp p)
  rw [←mul_sum] at hs
  have ht := mul_le_mul_of_nonneg_left (sum_defectBudget_le U) (by positivity : 0≤8192*ε)
  rw [mul_pow,mul_pow,Real.sq_sqrt hε,Real.sq_sqrt hS]
  nlinarith [mul_nonneg hε hS]

lemma rootSumSq_sourceBudget_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) {ε : ℝ} (hε : 0≤ε)
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε) :
    rootSumSq (sourceBudget U)≤Real.sqrt ε*
      Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U) := by
  have hS := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  apply rootSumSq_le_of_sq_le _ (by positivity)
  have hp (p : Plaquette 4 n) : (sourceBudget U p)^2≤(4*ε)*sourceBudget U p := by
    nlinarith [mul_le_mul_of_nonneg_right (sourceBudget_le U hU p) (sourceBudget_nonneg U p)]
  have hs := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) => hp p)
  rw [←mul_sum,sum_sourceBudget] at hs
  rw [mul_pow,Real.sq_sqrt hε,Real.sq_sqrt hS]
  linarith

lemma rootSumSq_softRootBudget_le {n : ℕ} (V : Link 4 n → SU2)
    (U : Link 4 (doubleIndex n) → SU2) :
    rootSumSq (softRootBudget V U)≤5*Real.sqrt (softPenalty V U) := by
  apply rootSumSq_le_of_sq_le _ (by positivity)
  have hp (p : Plaquette 4 n) : (softRootBudget V U p)^2≤4*∑i : Fin 4,softGap V U (linkAt p i) := by
    have h := sq_sum_le_card_mul_sum_sq (s:=univ)
      (f:=fun i : Fin 4 => Real.sqrt (softGap V U (linkAt p i)))
    norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
    simp_rw [Real.sq_sqrt (softGap_nonneg V U _)] at h
    exact h
  have hs := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) => hp p)
  rw [←mul_sum,sum_linkAt_total] at hs
  change (∑p,(softRootBudget V U p)^2)≤4*(6*softPenalty V U) at hs
  rw [mul_pow,Real.sq_sqrt (softPenalty_nonneg V U)]
  nlinarith [softPenalty_nonneg V U]

/-- Full quaternion curvature, retaining the scalar and commutator terms. -/
def plaquetteChord {n : ℕ} (V : Link 4 n → SU2) (p : Plaquette 4 n) : ℍ :=
  quaternion (holonomy (fun i => V (linkAt p i)))-1

lemma norm_plaquetteChord_le {n : ℕ} (V : Link 4 n → SU2) (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) :
    ‖plaquetteChord V p‖≤‖sourceLinear U p‖+4*defectBudget U p+4*sourceBudget U p+2*softRootBudget V U p := by
  let a := quaternion (holonomy (fun i => V (linkAt p i)))-meanLoop U p
  let b := meanLoop U p-average (fun b => quaternion (coherentLoop U p b))
  let c := (average (fun b => quaternion (coherentLoop U p b))-1)-sourceLinear U p
  have h1 : ‖a‖≤defectBudget U p+2*softRootBudget V U p := norm_holonomy_sub_meanLoop_le U V p
  have h2 : ‖b‖≤3*defectBudget U p := by
    dsimp [b]
    rw [norm_sub_rev]
    exact norm_coherent_sub_meanLoop_le U p
  have h3 : ‖c‖≤4*sourceBudget U p := norm_coherent_linear_error_le U p
  have he : plaquetteChord V p-sourceLinear U p=a+b+c := by
    dsimp [plaquetteChord,a,b,c]
    abel
  have hb : ‖plaquetteChord V p-sourceLinear U p‖≤4*defectBudget U p+4*sourceBudget U p+2*softRootBudget V U p := by
    rw [he]
    have ht : ‖a+b+c‖≤‖a‖+‖b‖+‖c‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hn := norm_add_le (plaquetteChord V p-sourceLinear U p) (sourceLinear U p)
  rw [sub_add_cancel] at hn
  linarith

lemma rootSumSq_sourceLinear_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    rootSumSq (fun p => ‖sourceLinear U p‖)≤Real.sqrt 2*
      Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U) := by
  have hS := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  apply rootSumSq_le_of_sq_le _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt hS]
  exact sum_sourceLinear_sq_le U

lemma rootSumSq_plaquetteChord {n : ℕ} (V : Link 4 n → SU2) :
    rootSumSq (fun p => ‖plaquetteChord V p‖)=
      Real.sqrt 2*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n V) := by
  unfold rootSumSq
  simp only [plaquetteChord,norm_quaternion_sub_one_sq,←mul_sum]
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]


lemma rootSumSq_four_add_le {ι : Type*} [Fintype ι] (f g h k : ι → ℝ) :
    rootSumSq (fun i => f i+g i+h i+k i)≤rootSumSq f+rootSumSq g+rootSumSq h+rootSumSq k := by
  have h1 := rootSumSq_add_le (fun i => f i+g i+h i) k
  have h2 := rootSumSq_add_le (fun i => f i+g i) h
  have h3 := rootSumSq_add_le f g
  linarith

/-- An actual finite-field estimate, with the leading coefficient one.
The constant precedes volume, both fields and the local fine curvature bound.
The soft penalty is that of the unchanged normalized averaging kernel. -/
theorem action_comparison {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε)
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (V : Link 4 n → SU2) :
    Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n V)≤
      (1+65536*Real.sqrt ε)*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)+
        8*Real.sqrt (softPenalty V U) := by
  have hM := rootSumSq_mono (fun p => norm_nonneg (plaquetteChord V p)) (norm_plaquetteChord_le V U)
  have hT := rootSumSq_four_add_le (fun p => ‖sourceLinear U p‖)
    (fun p => 4*defectBudget U p) (fun p => 4*sourceBudget U p) (fun p => 2*softRootBudget V U p)
  rw [rootSumSq_const_mul 4 (by norm_num),rootSumSq_const_mul 4 (by norm_num),
    rootSumSq_const_mul 2 (by norm_num)] at hT
  rw [rootSumSq_plaquetteChord] at hM
  have hL := rootSumSq_sourceLinear_le U
  have hD := rootSumSq_defectBudget_le U hε hU
  have hS := rootSumSq_sourceBudget_le U hε hU
  have hP := rootSumSq_softRootBudget_le V U
  have hbound : Real.sqrt 2*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n V)≤
      Real.sqrt 2*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)+
      32772*Real.sqrt ε*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)+
      10*Real.sqrt (softPenalty V U) := by
    linarith
  have htwo : 1≤Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num : (0:ℝ)≤2)).mpr (by norm_num)
  have hfour : (5/4:ℝ)≤Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num : (0:ℝ)≤2)).mpr (by norm_num)
  have hconstant : (32772:ℝ)≤65536*Real.sqrt 2 := by linarith
  have hsoft : (10:ℝ)≤8*Real.sqrt 2 := by linarith
  have he := mul_le_mul_of_nonneg_right hconstant
    (mul_nonneg (Real.sqrt_nonneg ε) (Real.sqrt_nonneg (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)))
  have hp := mul_le_mul_of_nonneg_right hsoft (Real.sqrt_nonneg (softPenalty V U))
  have hfinal : Real.sqrt 2*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n V)≤
      Real.sqrt 2*((1+65536*Real.sqrt ε)*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)+
        8*Real.sqrt (softPenalty V U)) := by nlinarith
  exact le_of_mul_le_mul_left hfinal (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))

/-- The actual polar block has zero leading soft penalty; the same bound
therefore controls its full nonlinear Wilson curvature. -/
theorem action_block_comparison {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε)
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε) :
    Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U))≤
      (1+65536*Real.sqrt ε)*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U) := by
  have h := action_comparison U hε hU (SU2WilsonAveragedJets.block U)
  simpa only [SU2WilsonAveragedJets.softPenalty_block,Real.sqrt_zero,mul_zero,add_zero] using h

theorem action_block_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {ε : ℝ} (hε : 0≤ε)
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i => U (linkAt p i)))≤ε) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)≤
      (1+65536*Real.sqrt ε)^2*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have h := action_block_comparison U hε hU
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity :
    0≤(1+65536*Real.sqrt ε)*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U))).mpr h
  rwa [mul_pow,Real.sq_sqrt (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n _),
    Real.sq_sqrt (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U)] at hs

lemma norm_coherent_loop_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) (b : PathIndex) :
    ‖quaternion (coherentLoop U p b)-1‖^2≤8*∑i : Fin 4,
      potential (holonomy (fun j => U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j))) := by
  have h := WilsonBianchi.norm_product_sub_one_le (List.ofFn (transportedFace U p b))
  rw [←coherentLoop_eq_product,List.map_ofFn,List.sum_ofFn] at h
  simp only [Function.comp_apply] at h
  have hs := sq_sum_le_card_mul_sum_sq (s:=univ)
    (f:=fun i : Fin 4 => ‖quaternion (transportedFace U p b i)-1‖)
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hs
  have hh := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  simp_rw [norm_quaternion_sub_one_sq,potential_transportedFace] at hs
  rw [←mul_sum] at hs
  linarith

def coherentChord {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) : ℍ :=
  average (fun b => quaternion (coherentLoop U p b))-1

lemma norm_coherentChord_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    ‖coherentChord U p‖^2≤8*sourceBudget U p := by
  have hv := SU2WilsonAveragedHessian.variance_nonneg (fun b => quaternion (coherentLoop U p b)-1)
  have he : average (fun b => quaternion (coherentLoop U p b)-1)=coherentChord U p := by
    rw [average_sub,average_const]
    rfl
  change 0≤(1/16:ℝ)*∑b,‖quaternion (coherentLoop U p b)-1‖^2-
    ‖average (fun b => quaternion (coherentLoop U p b)-1)‖^2 at hv
  rw [he] at hv
  have hs := sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex)) => norm_coherent_loop_sq_le U p b)
  rw [←mul_sum] at hs
  unfold sourceBudget
  linarith

/-- The quaternion mean of complete translated plaquette holonomies has
contracting chord energy. This proxy is not a coarse SU(2) connection;
comparison with the polar link block still requires its covariance and
normalization corrections. No small-field premise is used. -/
theorem coherent_energy_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (1/2:ℝ)*(∑p,‖coherentChord U p‖^2)≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) => norm_coherentChord_sq_le U p)
  rw [←mul_sum,sum_sourceBudget] at h
  linarith

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature
