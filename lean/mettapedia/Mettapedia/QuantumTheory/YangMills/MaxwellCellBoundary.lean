/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.MaxwellCellBoundaryData
import Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge

/-!
# A complete Maxwell cell can be forced by its fixed exterior

Regional quadratic completion applies when stationarity holds only on the
integrated links. The exact side-six field has a bad central (0,1) plaquette
at the unique rooted conditional minimum for all six independent links in
the six plaquettes based at zero. All plaquettes based elsewhere and all
complete-cell kernel mismatches are strictly below the half-threshold.
The calibration scales to every positive threshold.

The cost is curl energy plus four times block-mismatch mass: twice the
leading Wilson/kernel action divided by beta at s = 4 beta. This result
rules out a universal minimum-relative barrier for this zero-collar region.
It does not rule out integrating a good collar, nor assert a nonlinear
SU(2) obstruction or a bound under a generated history.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.MaxwellCellBoundary
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open MaxwellRootChartCalibration

/-- Stationarity on the integrated physical links, with the exterior fixed. -/
def StationaryOn {n : ℕ} (S : Finset (Link 4 (doubleIndex n)))
    (V : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ) : Prop :=
  ∀l∈S,curlAdjoint A l+(1/4:ℝ)*
    ((MaxwellAveragedBlock.block A-V) (halfLink l)+
      (MaxwellAveragedBlock.block A-V) (halfLink (l.1-step l.2,l.2)))=0

/-- The exact quadratic remainder is retained; no exterior force is discarded. -/
theorem regional_softCost_difference {n : ℕ}
    (S : Finset (Link 4 (doubleIndex n))) (V : Link 4 n→ℝ)
    (A B : Link 4 (doubleIndex n)→ℝ) (hstat : StationaryOn S V A)
    (hext : ∀l∉S,B l=A l) :
    softCost V B=softCost V A+MaxwellAveragedBlock.energy (B-A)+
      4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block (B-A)) := by
  let D:=B-A
  have he : A+D=B:=by dsimp only [D];abel
  have ho : (∑p,curl A p*curl D p)+
      4*(∑l,(MaxwellAveragedBlock.block A l-V l)*MaxwellAveragedBlock.block D l)=0 := by
    rw [curl_pairing]
    change (∑l : Link 4 (doubleIndex n),D l*curlAdjoint A l)+
      4*(∑l : Link 4 n,(MaxwellAveragedBlock.block A-V) l*MaxwellAveragedBlock.block D l)=0
    rw [block_pairing]
    have heq : (∑l : Link 4 (doubleIndex n),D l*curlAdjoint A l)+
        4*((1/16:ℝ)*∑l : Link 4 (doubleIndex n),D l*
          ((MaxwellAveragedBlock.block A-V) (halfLink l)+
            (MaxwellAveragedBlock.block A-V) (halfLink (l.1-step l.2,l.2))))=
        ∑l : Link 4 (doubleIndex n),D l*(curlAdjoint A l+(1/4:ℝ)*
          ((MaxwellAveragedBlock.block A-V) (halfLink l)+
            (MaxwellAveragedBlock.block A-V) (halfLink (l.1-step l.2,l.2)))) := by
      simp only [mul_add,mul_left_comm (D _) (1/4:ℝ),sum_add_distrib,←mul_sum]
      ring
    rw [heq]
    apply sum_eq_zero
    intro l _
    by_cases hl : l∈S
    · rw [hstat l hl,mul_zero]
    · have hz : D l=0:=by simp only [D,Pi.sub_apply,hext l hl,sub_self]
      rw [hz,zero_mul]
  change softCost V B=softCost V A+MaxwellAveragedBlock.energy D+
    4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block D)
  conv_lhs => rw [←he,softCost_add,ho,mul_zero,add_zero]

theorem regional_softCost_minimum {n : ℕ}
    (S : Finset (Link 4 (doubleIndex n))) (V : Link 4 n→ℝ)
    (A B : Link 4 (doubleIndex n)→ℝ) (hstat : StationaryOn S V A)
    (hext : ∀l∉S,B l=A l) : softCost V A≤softCost V B := by
  rw [regional_softCost_difference S V A B hstat hext]
  linarith [MaxwellAveragedBlock.energy_nonneg (B-A),
    MaxwellAveragedGap.mass_nonneg (MaxwellAveragedBlock.block (B-A))]

theorem regional_softCost_unique {n : ℕ}
    (S : Finset (Link 4 (doubleIndex n))) (V : Link 4 n→ℝ)
    (A B : Link 4 (doubleIndex n)→ℝ) (hstat : StationaryOn S V A)
    (hext : ∀l∉S,B l=A l)
    (hA : MaxwellAveragedGap.rooted A=A) (hB : MaxwellAveragedGap.rooted B=B)
    (hle : softCost V B≤softCost V A) : B=A :=
  softCost_unique V A B hA hB (regional_softCost_difference S V A B hstat hext) hle

lemma stationaryOn_smul {n : ℕ} (S : Finset (Link 4 (doubleIndex n)))
    (V : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ)
    (hstat : StationaryOn S V A) (t : ℝ) : StationaryOn S (t•V) (t•A) := by
  intro l hl
  have ha : curlAdjoint (t•A) l=t*curlAdjoint A l := by
    simp only [curlAdjoint,curl_smul,←mul_sub,←mul_sum]
  simp only [ha,block_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hs:=hstat l hl
  simp only [Pi.sub_apply] at hs
  linear_combination t*hs

/-- All six independent links in the plaquettes of the central fine cell. -/
def region : Finset Data.FineLink := univ.image Data.selectedLink

lemma selectedLink_injective : Function.Injective Data.selectedLink := by
  have h : ∀i j : Fin 6,Data.selectedLink i=Data.selectedLink j→i=j := by decide +kernel
  exact fun i j=>h i j

lemma card_region : region.card=6 := by
  rw [region,card_image_of_injective _ selectedLink_injective]
  simp

lemma central_non_tree_iff (v : Plane 4) (k : Fin 4) :
    ¬WilsonBlockGauge.IsTree (n:=0) (linkAt (0,v) k)↔k=2 := by
  have h : ∀v : Plane 4,∀k : Fin 4,
      ¬WilsonBlockGauge.IsTree (n:=0) (linkAt (0,v) k)↔k=2 := by
    unfold WilsonBlockGauge.IsTree
    decide +kernel
  exact h v k

lemma central_free_link (v : Plane 4) : ∃i : Fin 6,Data.selectedLink i=linkAt (0,v) 2 := by
  have h : ∀v : Plane 4,∃i : Fin 6,Data.selectedLink i=linkAt (0,v) 2 := by decide +kernel
  exact h v

/-- Every independent edge of every central plaquette is integrated. -/
lemma central_support_covered (p : Data.FinePlaquette) (hp : p.1=0)
    (l : Data.FineLink) (hl : l∈support p) (hfree : ¬WilsonBlockGauge.IsTree (n:=0) l) :
    l∈region := by
  obtain ⟨k,_,rfl⟩:=mem_image.mp hl
  have hk : k=2:=(central_non_tree_iff p.2 k).mp (by simpa only [←hp] using hfree)
  subst k
  obtain ⟨i,hi⟩:=central_free_link p.2
  apply mem_image.mpr
  refine ⟨i,mem_univ i,?_⟩
  rw [show p=(0,p.2) from Prod.ext hp rfl]
  exact hi

def fine (l : Data.FineLink) : ℝ := (Data.coefficient l:ℝ)/(Data.denominator:ℝ)

lemma denominator_pos : (0:ℝ)<Data.denominator := by norm_num [Data.denominator]

lemma fine_curlAt (x : Site 4 3) (μ ν : Fin 4) :
    curlAt fine x μ ν=((curlAt Data.coefficient x μ ν:ℤ):ℝ)/(Data.denominator:ℝ) := by
  simp only [curlAt,fine,Int.cast_sub,Int.cast_add]
  ring

lemma fine_curl (p : Data.FinePlaquette) :
    curl fine p=(Data.linearCurl Data.coefficient p:ℝ)/(Data.denominator:ℝ) := by
  rw [curl,fine_curlAt]
  rfl

lemma fine_adjoint (l : Data.FineLink) :
    curlAdjoint fine l=(MaxwellRootChartCalibration.curlAdj Data.coefficient l:ℝ)/
      (Data.denominator:ℝ) := by
  simp only [curlAdjoint,MaxwellRootChartCalibration.curlAdj,Int.cast_sum,
    Int.cast_sub,fine_curlAt,sum_div]
  apply sum_congr rfl
  intro ν _
  ring

lemma fine_block (l : Link 4 0) :
    MaxwellAveragedBlock.block (n:=0) fine l=
      (Data.block16 Data.coefficient l:ℝ)/(16*(Data.denominator:ℝ)) := by
  have hc : (∑ε : MaxwellAveragedBlock.Cell 4,
      ((Data.coefficient (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε,l.2):ℝ)+
        Data.coefficient (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε+step l.2,l.2)))=
      (Data.block16 Data.coefficient l:ℝ) := by
    simp only [Data.block16,Int.cast_sum,Int.cast_add]
  unfold MaxwellAveragedBlock.block fine
  simp_rw [←add_div,←sum_div]
  rw [hc]
  ring

lemma fine_stationary : StationaryOn (n:=0) region 0 fine := by
  intro l hl
  obtain ⟨i,_,rfl⟩:=mem_image.mp hl
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,fine_adjoint,fine_block]
  have hs : 64*(MaxwellRootChartCalibration.curlAdj Data.coefficient (Data.selectedLink i):ℝ)+
      (Data.block16 Data.coefficient (halfLink (n:=0) (Data.selectedLink i)):ℝ)+
      (Data.block16 Data.coefficient (halfLink (n:=0)
        ((Data.selectedLink i).1-step (Data.selectedLink i).2,(Data.selectedLink i).2)):ℝ)=0 := by
    exact_mod_cast Data.stationary i
  linear_combination hs/(64*(Data.denominator:ℝ))

lemma fine_gauge : ∀x : Site 4 3,gaugePotential (n:=0) fine x=0 := by
  intro x
  have h : gaugePotential (n:=0) fine x=((gaugePotential (n:=0) Data.coefficient x:ℤ):ℝ)/
      (Data.denominator:ℝ) := by
    simp only [gaugePotential,Int.cast_sum,sum_div]
    apply sum_congr rfl
    intro μ _
    split_ifs <;> simp only [fine,Int.cast_zero,zero_div]
  rw [h,Data.gauge_certificate,Int.cast_zero,zero_div]

lemma fine_rooted : MaxwellAveragedGap.rooted (n:=0) fine=fine := by
  ext l
  simp only [MaxwellAveragedGap.rooted,Pi.sub_apply,gradient,fine_gauge,sub_self,sub_zero]

theorem fine_minimum (B : Data.FineLink→ℝ) (hext : ∀l∉region,B l=fine l) :
    softCost (n:=0) 0 fine≤softCost (n:=0) 0 B :=
  regional_softCost_minimum (n:=0) region 0 fine B fine_stationary hext

theorem fine_minimum_unique (B : Data.FineLink→ℝ) (hext : ∀l∉region,B l=fine l)
    (hB : MaxwellAveragedGap.rooted (n:=0) B=B)
    (hle : softCost (n:=0) 0 B≤softCost (n:=0) 0 fine) : B=fine :=
  regional_softCost_unique (n:=0) region 0 fine B fine_stationary hext fine_rooted hB hle

lemma fine_target_curvature : curl fine Data.target=9/8 := by
  rw [fine_curl]
  have h : 8*(Data.linearCurl Data.coefficient Data.target:ℝ)=9*(Data.denominator:ℝ) := by
    exact_mod_cast Data.target_curvature
  apply (div_eq_iff (ne_of_gt denominator_pos)).mpr
  linarith

lemma fine_other_curvatures (p : Data.FinePlaquette) (hp : p.1≠0) :
    |curl fine p|≤15/32 := by
  rw [fine_curl,abs_div,abs_of_pos denominator_pos]
  apply (div_le_iff₀ denominator_pos).mpr
  have h : 32*|(Data.linearCurl Data.coefficient p:ℝ)|≤15*(Data.denominator:ℝ) := by
    exact_mod_cast Data.other_curvatures p hp
  linarith

lemma fine_kernel_mismatch (l : Link 4 0) : |MaxwellAveragedBlock.block fine l|≤15/32 := by
  rw [fine_block,abs_div,abs_of_pos (mul_pos (by norm_num) denominator_pos)]
  apply (div_le_iff₀ (mul_pos (by norm_num) denominator_pos)).mpr
  have h : 2*|(Data.block16 Data.coefficient l:ℝ)|≤15*(Data.denominator:ℝ) := by
    exact_mod_cast Data.kernel_mismatch l
  linarith

/-- The bad central cell occurs at a regional minimum at every positive scale.
The exterior cells and every kernel mismatch stay below half that scale. -/
theorem scaled_regional_minimum {θ : ℝ} (hθ : 0<θ) :
    ∃A : Data.FineLink→ℝ,
      MaxwellAveragedGap.rooted (n:=0) A=A ∧
      StationaryOn (n:=0) region 0 A ∧
      (∀B : Data.FineLink→ℝ,(∀l∉region,B l=A l)→
        softCost (n:=0) 0 A≤softCost (n:=0) 0 B) ∧
      curl A Data.target=(9/8:ℝ)*θ ∧
      (∀p : Data.FinePlaquette,p.1≠0→|curl A p|≤(15/32:ℝ)*θ) ∧
      (∀l : Link 4 0,|MaxwellAveragedBlock.block A l|≤(15/32:ℝ)*θ) := by
  have hs : StationaryOn (n:=0) region 0 (θ•fine) := by
    simpa only [smul_zero] using stationaryOn_smul (n:=0) region 0 fine fine_stationary θ
  refine ⟨θ•fine,?_,hs,?_,?_,?_,?_⟩
  · rw [rooted_smul,fine_rooted]
  · intro B hB
    exact regional_softCost_minimum (n:=0) region 0 (θ•fine) B hs hB
  · rw [curl,curl_smul,←curl,fine_target_curvature,mul_comm]
  · intro p hp
    rw [curl,curl_smul,←curl,abs_mul,abs_of_pos hθ,mul_comm (15/32:ℝ) θ]
    exact mul_le_mul_of_nonneg_left (fine_other_curvatures p hp) hθ.le
  · intro l
    rw [block_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hθ,
      mul_comm (15/32:ℝ) θ]
    exact mul_le_mul_of_nonneg_left (fine_kernel_mismatch l) hθ.le

end Mettapedia.QuantumTheory.YangMills.MaxwellCellBoundary
