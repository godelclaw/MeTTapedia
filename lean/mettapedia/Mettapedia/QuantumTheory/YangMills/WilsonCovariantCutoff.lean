import Mettapedia.QuantumTheory.YangMills.WilsonCovariantLocalization
/-!
# Local Wilson curvature estimates with explicit cutoff flux

The actual covariant exterior derivative and divergence obey exact
product rules. All eight rows, twelve Hodge contacts, shifted Bianchi
faces and derivative-of-cutoff terms are retained.

If the Wilson action in each plane is at most `delta <= 2^(-40)` on
one cutoff support and its eight adjacent translates, then

`G(chi F) <= 8 Force_chi + 65536 Boundary_chi
  + 262144 sqrt(delta) Mass_chi / L^2`.

The cubic and quartic potential moments have the same local force and
boundary control. A normalized radius-R tent changes by at most `1/R`
per edge. Its boundary energy is bounded by `2/R^2` times the explicit
Wilson action on those nine supports. No hypothesis concerns distant
fields; no gauge fixing or continuum estimate is imported.

These are local analytic estimates for actual SU(2) fields. They do not
yet propagate local smallness through arbitrary soft histories, prove
extensive generated coercivity or cancel identity-reference Haar entropy.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedDissipation SU2WilsonBlockIntegration

lemma commutator_cutoff_abs_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) {M : ℝ}
    (hlocal : ∀μ ν : Fin 4,μ<ν → localChordEnergy U w c μ ν≤M) (F : Form n) :
    |commutatorEnergy U (cutoffForm w c F)|≤4*Real.sqrt M*
      ∑i : Fin 6,Real.sqrt (fourthEnergy (cutoff w c (F i))) := by
  have hp (μ ν : Fin 4) (hlt : μ<ν) (i j : Fin 6) := abs_le.mp
    ((cutoff_mixed_le U w c μ ν (F i) (F j)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlocal μ ν hlt)) (by positivity)))
  have h0:=hp 1 2 (by decide) 0 1
  have h1:=hp 1 3 (by decide) 0 2
  have h2:=hp 2 3 (by decide) 1 2
  have h3:=hp 0 2 (by decide) 0 3
  have h4:=hp 0 3 (by decide) 0 4
  have h5:=hp 2 3 (by decide) 3 4
  have h6:=hp 0 1 (by decide) 1 3
  have h7:=hp 0 3 (by decide) 1 5
  have h8:=hp 1 3 (by decide) 3 5
  have h9:=hp 0 1 (by decide) 2 4
  have h10:=hp 0 2 (by decide) 2 5
  have h11:=hp 1 2 (by decide) 4 5
  let R : Fin 6 → ℝ := fun i=>Real.sqrt (fourthEnergy (cutoff w c (F i)))
  have he : (∑i : Fin 6,R i)=R 0+R 1+R 2+R 3+R 4+R 5 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change R 0+(R 1+(R 2+(R 3+(R 4+R 5))))=_
    ring
  change |commutatorEnergy U (cutoffForm w c F)|≤4*Real.sqrt M*(∑i : Fin 6,R i)
  rw [he]
  dsimp only [R,commutatorEnergy,cutoffForm]
  apply abs_le.mpr
  constructor <;> nlinarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,
    h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2]

/-- Local critical Hodge control for an arbitrary test form in the actual connection. -/
lemma cutoff_hodge_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) {M : ℝ} (hM : M≤1/(2:ℝ)^24)
    (hlocal : ∀μ ν : Fin 4,μ<ν → localChordEnergy U w c μ ν≤M) (F : Form n) :
    gradientEnergy U (cutoffForm w c F)≤
      2*((∑i : Fin 4,energy (exterior U (cutoffForm w c F) i))+
        (∑i : Fin 4,energy (divergence U (cutoffForm w c F) i)))+
        32*Real.sqrt M*formEnergy (cutoffForm w c F)/(n+3:ℝ)^2 := by
  let H:=cutoffForm w c F
  let E:=(∑i : Fin 4,energy (exterior U H i))+(∑i : Fin 4,energy (divergence U H i))
  let G:=gradientEnergy U H
  let T:=formEnergy H
  let x:=Real.sqrt M
  have hnE : 0≤E := add_nonneg (sum_nonneg (fun _ _=>energy_nonneg _)) (sum_nonneg (fun _ _=>energy_nonneg _))
  have hnG : 0≤G := gradientEnergy_nonneg U H
  have hnT : 0≤T := sum_nonneg (fun _ _=>energy_nonneg _)
  have hx : x≤1/4096 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1/4096)).mpr
    norm_num at hM ⊢
    exact hM
  have hc:=commutator_cutoff_abs_le U w c hlocal F
  have hs:=form_sobolev U H
  have hh:=hodge_identity U H
  have hneg : -commutatorEnergy U H≤4*x*(72*G+2*T/(n+3:ℝ)^2) := by
    have h:=mul_le_mul_of_nonneg_left hs (by dsimp only [x];positivity : 0≤4*x)
    exact (neg_le_abs _).trans (hc.trans h)
  have hcoef : 576*x≤1/4 := by nlinarith only [hx]
  have hcoefG:=mul_le_mul_of_nonneg_right hcoef hnG
  have hT : 0≤x*T/(n+3:ℝ)^2 := by dsimp only [x];positivity
  change E=G+2*commutatorEnergy U H at hh
  change G≤2*E+32*x*T/(n+3:ℝ)^2
  have he : 4*x*(72*G+2*T/(n+3:ℝ)^2)=288*x*G+8*(x*T/(n+3:ℝ)^2) := by ring
  rw [he] at hneg
  calc
    _≤2*E+32*(x*T/(n+3:ℝ)^2) := by nlinarith only [hh,hneg,hcoefG,hT,hnE]
    _=_ := by ring

lemma plus_cutoff_product {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) (x : Site 4 n) :
    plus U μ (cutoff w c f) x=w (x-c) • plus U μ f x+
      (w (x+step μ-c)-w (x-c)) • forward U μ f x := by
  simp only [plus,Pi.sub_apply,forward_cutoff,cutoff,smul_sub,sub_smul]
  abel

lemma minus_cutoff_product {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) (x : Site 4 n) :
    minus U μ (cutoff w c f) x=w (x-c) • minus U μ f x+
      (w (x-step μ-c)-w (x-c)) • backward U μ f x := by
  simp only [minus,Pi.sub_apply,backward_cutoff,cutoff,smul_sub,sub_smul]
  abel


def forwardCutoffError {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) : Field n :=
  fun x=>(w (x+step μ-c)-w (x-c)) • forward U μ f x

def backwardCutoffError {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) : Field n :=
  fun x=>(w (x-step μ-c)-w (x-c)) • backward U μ f x

def exteriorCutoffError {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) : Fin 4 → Field n :=
  ![forwardCutoffError U w c 0 (F 3)-forwardCutoffError U w c 1 (F 1)+forwardCutoffError U w c 2 (F 0),
    forwardCutoffError U w c 0 (F 4)-forwardCutoffError U w c 1 (F 2)+forwardCutoffError U w c 3 (F 0),
    forwardCutoffError U w c 0 (F 5)-forwardCutoffError U w c 2 (F 2)+forwardCutoffError U w c 3 (F 1),
    forwardCutoffError U w c 1 (F 5)-forwardCutoffError U w c 2 (F 4)+forwardCutoffError U w c 3 (F 3)]

def divergenceCutoffError {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) : Fin 4 → Field n :=
  ![-(backwardCutoffError U w c 1 (F 0)+backwardCutoffError U w c 2 (F 1)+backwardCutoffError U w c 3 (F 2)),
    backwardCutoffError U w c 0 (F 0)-backwardCutoffError U w c 2 (F 3)-backwardCutoffError U w c 3 (F 4),
    backwardCutoffError U w c 0 (F 1)+backwardCutoffError U w c 1 (F 3)-backwardCutoffError U w c 3 (F 5),
    backwardCutoffError U w c 0 (F 2)+backwardCutoffError U w c 1 (F 4)+backwardCutoffError U w c 2 (F 5)]

lemma exterior_cutoff_product {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) (i : Fin 4) :
    exterior U (cutoffForm w c F) i=cutoff w c (exterior U F i)+exteriorCutoffError U w c F i := by
  funext x
  fin_cases i
  · change (plus U 0 (cutoff w c (F 3)) x-plus U 1 (cutoff w c (F 1)) x+plus U 2 (cutoff w c (F 0)) x)=w (x-c) • (plus U 0 (F 3) x-plus U 1 (F 1) x+plus U 2 (F 0) x)+(forwardCutoffError U w c 0 (F 3) x-forwardCutoffError U w c 1 (F 1) x+forwardCutoffError U w c 2 (F 0) x)
    simp only [plus_cutoff_product,forwardCutoffError,smul_add,smul_sub]
    abel
  · change (plus U 0 (cutoff w c (F 4)) x-plus U 1 (cutoff w c (F 2)) x+plus U 3 (cutoff w c (F 0)) x)=w (x-c) • (plus U 0 (F 4) x-plus U 1 (F 2) x+plus U 3 (F 0) x)+(forwardCutoffError U w c 0 (F 4) x-forwardCutoffError U w c 1 (F 2) x+forwardCutoffError U w c 3 (F 0) x)
    simp only [plus_cutoff_product,forwardCutoffError,smul_add,smul_sub]
    abel
  · change (plus U 0 (cutoff w c (F 5)) x-plus U 2 (cutoff w c (F 2)) x+plus U 3 (cutoff w c (F 1)) x)=w (x-c) • (plus U 0 (F 5) x-plus U 2 (F 2) x+plus U 3 (F 1) x)+(forwardCutoffError U w c 0 (F 5) x-forwardCutoffError U w c 2 (F 2) x+forwardCutoffError U w c 3 (F 1) x)
    simp only [plus_cutoff_product,forwardCutoffError,smul_add,smul_sub]
    abel
  · change (plus U 1 (cutoff w c (F 5)) x-plus U 2 (cutoff w c (F 4)) x+plus U 3 (cutoff w c (F 3)) x)=w (x-c) • (plus U 1 (F 5) x-plus U 2 (F 4) x+plus U 3 (F 3) x)+(forwardCutoffError U w c 1 (F 5) x-forwardCutoffError U w c 2 (F 4) x+forwardCutoffError U w c 3 (F 3) x)
    simp only [plus_cutoff_product,forwardCutoffError,smul_add,smul_sub]
    abel

lemma divergence_cutoff_product {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) (i : Fin 4) :
    divergence U (cutoffForm w c F) i=cutoff w c (divergence U F i)+divergenceCutoffError U w c F i := by
  funext x
  fin_cases i
  · change (-(minus U 1 (cutoff w c (F 0)) x+minus U 2 (cutoff w c (F 1)) x+minus U 3 (cutoff w c (F 2)) x))=w (x-c) • (-(minus U 1 (F 0) x+minus U 2 (F 1) x+minus U 3 (F 2) x))+(-(backwardCutoffError U w c 1 (F 0) x+backwardCutoffError U w c 2 (F 1) x+backwardCutoffError U w c 3 (F 2) x))
    simp only [minus_cutoff_product,backwardCutoffError,smul_add,smul_sub,smul_neg]
    abel
  · change (minus U 0 (cutoff w c (F 0)) x-minus U 2 (cutoff w c (F 3)) x-minus U 3 (cutoff w c (F 4)) x)=w (x-c) • (minus U 0 (F 0) x-minus U 2 (F 3) x-minus U 3 (F 4) x)+(backwardCutoffError U w c 0 (F 0) x-backwardCutoffError U w c 2 (F 3) x-backwardCutoffError U w c 3 (F 4) x)
    simp only [minus_cutoff_product,backwardCutoffError,smul_add,smul_sub,smul_neg]
    abel
  · change (minus U 0 (cutoff w c (F 1)) x+minus U 1 (cutoff w c (F 3)) x-minus U 3 (cutoff w c (F 5)) x)=w (x-c) • (minus U 0 (F 1) x+minus U 1 (F 3) x-minus U 3 (F 5) x)+(backwardCutoffError U w c 0 (F 1) x+backwardCutoffError U w c 1 (F 3) x-backwardCutoffError U w c 3 (F 5) x)
    simp only [minus_cutoff_product,backwardCutoffError,smul_add,smul_sub,smul_neg]
    abel
  · change (minus U 0 (cutoff w c (F 2)) x+minus U 1 (cutoff w c (F 4)) x+minus U 2 (cutoff w c (F 5)) x)=w (x-c) • (minus U 0 (F 2) x+minus U 1 (F 4) x+minus U 2 (F 5) x)+(backwardCutoffError U w c 0 (F 2) x+backwardCutoffError U w c 1 (F 4) x+backwardCutoffError U w c 2 (F 5) x)
    simp only [minus_cutoff_product,backwardCutoffError,smul_add,smul_sub,smul_neg]
    abel

def forwardBoundaryEnergy {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) : ℝ := ∑μ : Fin 4,∑i : Fin 6,energy (forwardCutoffError U w c μ (F i))

def backwardBoundaryEnergy {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) : ℝ := ∑μ : Fin 4,∑i : Fin 6,energy (backwardCutoffError U w c μ (F i))

def boundaryEnergy {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) : ℝ := forwardBoundaryEnergy U w c F+backwardBoundaryEnergy U w c F

lemma forwardBoundaryEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) : 0≤forwardBoundaryEnergy U w c F :=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>energy_nonneg _))
lemma backwardBoundaryEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) : 0≤backwardBoundaryEnergy U w c F :=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>energy_nonneg _))

lemma forwardCutoffError_energy_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) (μ : Fin 4) (i : Fin 6) :
    energy (forwardCutoffError U w c μ (F i))≤forwardBoundaryEnergy U w c F := by
  have h1 : energy (forwardCutoffError U w c μ (F i))≤
      ∑j : Fin 6,energy (forwardCutoffError U w c μ (F j)) :=
    single_le_sum (s:=univ) (f:=fun j : Fin 6=>energy (forwardCutoffError U w c μ (F j)))
      (fun _ _=>energy_nonneg _) (mem_univ i)
  have h2 : (∑j : Fin 6,energy (forwardCutoffError U w c μ (F j)))≤
      ∑ν : Fin 4,∑j : Fin 6,energy (forwardCutoffError U w c ν (F j)) :=
    single_le_sum (s:=univ) (f:=fun ν : Fin 4=>∑j : Fin 6,energy (forwardCutoffError U w c ν (F j)))
      (fun _ _=>sum_nonneg (fun _ _=>energy_nonneg _)) (mem_univ μ)
  exact h1.trans h2

lemma backwardCutoffError_energy_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) (μ : Fin 4) (i : Fin 6) :
    energy (backwardCutoffError U w c μ (F i))≤backwardBoundaryEnergy U w c F := by
  have h1 : energy (backwardCutoffError U w c μ (F i))≤
      ∑j : Fin 6,energy (backwardCutoffError U w c μ (F j)) :=
    single_le_sum (s:=univ) (f:=fun j : Fin 6=>energy (backwardCutoffError U w c μ (F j)))
      (fun _ _=>energy_nonneg _) (mem_univ i)
  have h2 : (∑j : Fin 6,energy (backwardCutoffError U w c μ (F j)))≤
      ∑ν : Fin 4,∑j : Fin 6,energy (backwardCutoffError U w c ν (F j)) :=
    single_le_sum (s:=univ) (f:=fun ν : Fin 4=>∑j : Fin 6,energy (backwardCutoffError U w c ν (F j)))
      (fun _ _=>sum_nonneg (fun _ _=>energy_nonneg _)) (mem_univ μ)
  exact h1.trans h2

lemma energy_three_budget {n : ℕ} (a b c : Field n) {B : ℝ}
    (ha : energy a≤B) (hb : energy b≤B) (hc : energy c≤B) : energy (a+b+c)≤9*B := by
  have h:=energy_sum_le (![a,b,c] : Fin 3 → Field n)
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Fintype.card_fin] at h
  change energy (a+b+c)≤3*(energy a+energy b+energy c) at h
  linarith only [h,ha,hb,hc]

lemma exteriorCutoffError_energy_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) (i : Fin 4) :
    energy (exteriorCutoffError U w c F i)≤9*forwardBoundaryEnergy U w c F := by
  fin_cases i
  · change energy ((forwardCutoffError U w c 0 (F 3))+(-(forwardCutoffError U w c 1 (F 1)))+(forwardCutoffError U w c 2 (F 0)))≤9*forwardBoundaryEnergy U w c F
    apply energy_three_budget
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 0 3
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 1 1
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 2 0
  · change energy ((forwardCutoffError U w c 0 (F 4))+(-(forwardCutoffError U w c 1 (F 2)))+(forwardCutoffError U w c 3 (F 0)))≤9*forwardBoundaryEnergy U w c F
    apply energy_three_budget
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 0 4
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 1 2
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 3 0
  · change energy ((forwardCutoffError U w c 0 (F 5))+(-(forwardCutoffError U w c 2 (F 2)))+(forwardCutoffError U w c 3 (F 1)))≤9*forwardBoundaryEnergy U w c F
    apply energy_three_budget
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 0 5
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 2 2
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 3 1
  · change energy ((forwardCutoffError U w c 1 (F 5))+(-(forwardCutoffError U w c 2 (F 4)))+(forwardCutoffError U w c 3 (F 3)))≤9*forwardBoundaryEnergy U w c F
    apply energy_three_budget
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 1 5
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 2 4
    · simpa only [energy_neg] using forwardCutoffError_energy_le U w c F 3 3

lemma divergenceCutoffError_energy_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) (i : Fin 4) :
    energy (divergenceCutoffError U w c F i)≤9*backwardBoundaryEnergy U w c F := by
  fin_cases i
  · change energy (-((backwardCutoffError U w c 1 (F 0))+(backwardCutoffError U w c 2 (F 1))+(backwardCutoffError U w c 3 (F 2))))≤9*backwardBoundaryEnergy U w c F
    rw [energy_neg]
    apply energy_three_budget
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 1 0
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 2 1
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 3 2
  · change energy ((backwardCutoffError U w c 0 (F 0))+(-(backwardCutoffError U w c 2 (F 3)))+(-(backwardCutoffError U w c 3 (F 4))))≤9*backwardBoundaryEnergy U w c F
    apply energy_three_budget
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 0 0
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 2 3
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 3 4
  · change energy ((backwardCutoffError U w c 0 (F 1))+(backwardCutoffError U w c 1 (F 3))+(-(backwardCutoffError U w c 3 (F 5))))≤9*backwardBoundaryEnergy U w c F
    apply energy_three_budget
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 0 1
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 1 3
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 3 5
  · change energy ((backwardCutoffError U w c 0 (F 2))+(backwardCutoffError U w c 1 (F 4))+(backwardCutoffError U w c 2 (F 5)))≤9*backwardBoundaryEnergy U w c F
    apply energy_three_budget
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 0 2
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 1 4
    · simpa only [energy_neg] using backwardCutoffError_energy_le U w c F 2 5

lemma cutoff_differential_energy_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) :
    (∑i : Fin 4,energy (exterior U (cutoffForm w c F) i))+
      (∑i : Fin 4,energy (divergence U (cutoffForm w c F) i))≤
    2*((∑i : Fin 4,energy (cutoff w c (exterior U F i)))+
      (∑i : Fin 4,energy (cutoff w c (divergence U F i))))+72*boundaryEnergy U w c F := by
  have he (i : Fin 4) : energy (exterior U (cutoffForm w c F) i)≤
      2*energy (cutoff w c (exterior U F i))+18*forwardBoundaryEnergy U w c F := by
    rw [exterior_cutoff_product]
    have h:=energy_add_le (cutoff w c (exterior U F i)) (exteriorCutoffError U w c F i)
    have hb:=exteriorCutoffError_energy_le U w c F i
    linarith only [h,hb]
  have hd (i : Fin 4) : energy (divergence U (cutoffForm w c F) i)≤
      2*energy (cutoff w c (divergence U F i))+18*backwardBoundaryEnergy U w c F := by
    rw [divergence_cutoff_product]
    have h:=energy_add_le (cutoff w c (divergence U F i)) (divergenceCutoffError U w c F i)
    have hb:=divergenceCutoffError_energy_le U w c F i
    linarith only [h,hb]
  have hes:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 4)))=>he i)
  have hds:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 4)))=>hd i)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hes hds
  dsimp only [boundaryEnergy]
  linarith only [hes,hds]


lemma energy_cutoff_eq {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (f : Field n) :
    energy (cutoff w c f)=∑x : Site 4 n,(w (x-c))^2*‖f x‖^2 := by
  simp only [energy,cutoff,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

def weightedPlaneQuartic {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) : ℝ :=
  ∑x : Site 4 n,(w (x-c))^2*potential (faceAlong U x μ ν)^2

def cutoffQuartic {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) : ℝ :=
  ∑i : Fin 6,weightedPlaneQuartic U w c (planeAxes i).1 (planeAxes i).2

lemma weightedPlaneQuartic_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) : 0≤weightedPlaneQuartic U w c μ ν :=
  sum_nonneg (fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma cutoffQuartic_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) :
    0≤cutoffQuartic U w c := sum_nonneg (fun _ _=>weightedPlaneQuartic_nonneg _ _ _ _ _)

lemma local_plane_point {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c x : Site 4 n) (μ ν : Fin 4) (hx : w (x-c)≠0) :
    potential (faceAlong U x μ ν)≤localPlaneAction U w c μ ν := by
  have h:=single_le_sum (s:=univ) (f:=fun y : Site 4 n=>
    if w (y-c)=0 then 0 else potential (faceAlong U y μ ν))
    (fun _ _=>by split_ifs;exact le_rfl;exact (potential_bounds _).1) (mem_univ x)
  change potential (faceAlong U x μ ν)≤
    ∑y : Site 4 n,if w (y-c)=0 then 0 else potential (faceAlong U y μ ν)
  simpa only [ite_eq_right hx] using h

lemma potential_sq_le_curvature_sq (q : SU2) (hq : potential q≤1) :
    potential q^2≤‖(quaternion q).im‖^2 := by
  have h:=WilsonBianchi.norm_skew_potential q
  rw [skew_eq_im] at h
  have hn:=mul_nonneg (potential_bounds q).1 (sub_nonneg.mpr hq)
  nlinarith only [h,hn]

lemma cutoffQuartic_le_roots {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) {δ : ℝ} (hδone : δ≤1)
    (hlocal : ∀μ ν : Fin 4,μ<ν → localPlaneAction U w c μ ν≤δ) :
    cutoffQuartic U w c≤2*δ*∑i : Fin 6,Real.sqrt (fourthEnergy (cutoff w c (curvature U i))) := by
  have hp (i : Fin 6) : weightedPlaneQuartic U w c (planeAxes i).1 (planeAxes i).2≤
      2*δ*Real.sqrt (fourthEnergy (cutoff w c (curvature U i))) := by
    have hb (x : Site 4 n) : (w (x-c))^2*potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)^2≤
        (w (x-c))^2*‖curvature U i x‖^4 := by
      by_cases hx : w (x-c)=0
      · simp [hx]
      · rw [curvature_eq]
        have hq:=((local_plane_point U w c x _ _ hx).trans (hlocal _ _ (planeAxes_lt i))).trans hδone
        exact mul_le_mul_of_nonneg_left (potential_sq_le_norm_im_fourth _ hq) (sq_nonneg _)
    have hs:=sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hb x)
    have hm:=(local_curvature_mass_le U w c i).trans
      (mul_le_mul_of_nonneg_left (hlocal _ _ (planeAxes_lt i)) (by norm_num))
    exact (hs.trans (weighted_fourth_le w c (curvature U i))).trans
      (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))
  have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>hp i)
  simpa only [cutoffQuartic,←mul_sum] using h

lemma weightedPlaneQuartic_le_cutoff {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) (hlt : μ<ν) : weightedPlaneQuartic U w c μ ν≤cutoffQuartic U w c := by
  have h (i : Fin 6) : weightedPlaneQuartic U w c (planeAxes i).1 (planeAxes i).2≤cutoffQuartic U w c :=
    single_le_sum (s:=univ) (f:=fun j : Fin 6=>weightedPlaneQuartic U w c (planeAxes j).1 (planeAxes j).2)
      (fun _ _=>weightedPlaneQuartic_nonneg _ _ _ _ _) (mem_univ i)
  fin_cases μ <;> fin_cases ν <;> norm_num at hlt
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5

lemma forwardCutoffError_face_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (a μ ν : Fin 4) (hlt : μ<ν) :
    energy (forwardCutoffError U w c a (fun x=>(quaternion (faceAlong U x μ ν)).im))≤
      forwardBoundaryEnergy U w c (curvature U) := by
  have h (i : Fin 6) := forwardCutoffError_energy_le U w c (curvature U) a i
  fin_cases μ <;> fin_cases ν <;> norm_num at hlt
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5

lemma weighted_plane_shift_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (a μ ν : Fin 4)
    (hlocal : localPlaneAction U w (c+step a) μ ν≤1) :
    (∑x : Site 4 n,(w (x-c))^2*potential (faceAlong U (x+step a) μ ν)^2)≤
      2*weightedPlaneQuartic U w c μ ν+
        2*energy (forwardCutoffError U w c a (fun x=>(quaternion (faceAlong U x μ ν)).im)) := by
  let f : Field n := fun x=>(quaternion (faceAlong U x μ ν)).im
  have hp (x : Site 4 n) :
      (w (x-c))^2*potential (faceAlong U (x+step a) μ ν)^2≤
        2*(w (x+step a-c))^2*potential (faceAlong U (x+step a) μ ν)^2+
          2*‖forwardCutoffError U w c a f x‖^2 := by
    by_cases hx : w (x-c)=0
    · have hn : 0≤2*(w (x+step a-c))^2*potential (faceAlong U (x+step a) μ ν)^2+
          2*‖forwardCutoffError U w c a f x‖^2 := by positivity
      simpa [hx] using hn
    · have he : x+step a-(c+step a)=x-c := by abel
      have hq:=(local_plane_point U w (c+step a) (x+step a) μ ν (by simpa only [he] using hx)).trans hlocal
      have hv:=potential_sq_le_curvature_sq (faceAlong U (x+step a) μ ν) hq
      have hw : (w (x-c))^2≤2*(w (x+step a-c))^2+2*(w (x+step a-c)-w (x-c))^2 := by
        nlinarith only [sq_nonneg (2*w (x+step a-c)-w (x-c))]
      have h1:=mul_le_mul_of_nonneg_right hw (sq_nonneg (potential (faceAlong U (x+step a) μ ν)))
      have h2:=mul_le_mul_of_nonneg_left hv (sq_nonneg (w (x+step a-c)-w (x-c)))
      have hErr : ‖forwardCutoffError U w c a f x‖^2=
          (w (x+step a-c)-w (x-c))^2*‖(quaternion (faceAlong U (x+step a) μ ν)).im‖^2 := by
        simp only [forwardCutoffError,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_forward,f]
      rw [hErr]
      nlinarith only [h1,h2]
  have h:=sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)
  simp only [sum_add_distrib,mul_assoc,←mul_sum] at h
  have hs:=Equiv.sum_comp (Equiv.addRight (step (n:=n) a))
    (fun x : Site 4 n=>(w (x-c))^2*potential (faceAlong U x μ ν)^2)
  change (∑x : Site 4 n,(w (x+step a-c))^2*potential (faceAlong U (x+step a) μ ν)^2)=weightedPlaneQuartic U w c μ ν at hs
  rw [hs] at h
  exact h


def cutoffBianchiEnergy {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) : ℝ :=
  ∑i : Fin 4,∑x : Site 4 n,(w (x-c))^2*‖WilsonBianchi.covariantDefect U x (triple i 0) (triple i 1) (triple i 2)‖^2

def cutoffForceEnergy {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) : ℝ :=
  ∑μ : Fin 4,∑x : Site 4 n,(w (x-c))^2*‖wilsonForce U (x,μ)‖^2

lemma cutoff_differential_wilson {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) :
    (∑i : Fin 4,energy (exterior U (cutoffForm w c (curvature U)) i))+
      (∑i : Fin 4,energy (divergence U (cutoffForm w c (curvature U)) i))≤
    2*(cutoffBianchiEnergy U w c+cutoffForceEnergy U w c)+72*boundaryEnergy U w c (curvature U) := by
  have h:=cutoff_differential_energy_le U w c (curvature U)
  have he : (∑i : Fin 4,energy (cutoff w c (exterior U (curvature U) i)))=cutoffBianchiEnergy U w c := by
    simp only [energy_cutoff_eq,exterior_curvature,norm_neg,cutoffBianchiEnergy]
  have hd : (∑i : Fin 4,energy (cutoff w c (divergence U (curvature U) i)))=cutoffForceEnergy U w c := by
    simp only [energy_cutoff_eq,divergence_curvature,cutoffForceEnergy]
  rwa [he,hd] at h

lemma weighted_bianchi_triple_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν ρ : Fin 4) (hμν : μ<ν) (hνρ : ν<ρ)
    (hlocal : ∀a σ τ : Fin 4,σ<τ → localPlaneAction U w (c+step a) σ τ≤1) :
    (∑x : Site 4 n,(w (x-c))^2*‖WilsonBianchi.covariantDefect U x μ ν ρ‖^2)≤
      2048*(cutoffQuartic U w c+forwardBoundaryEnergy U w c (curvature U)) := by
  let Q:=cutoffQuartic U w c
  let B:=forwardBoundaryEnergy U w c (curvature U)
  have hQ : 0≤Q := cutoffQuartic_nonneg U w c
  have hB : 0≤B := forwardBoundaryEnergy_nonneg U w c _
  have hμρ : μ<ρ := hμν.trans hνρ
  have hP (σ τ : Fin 4) (hlt : σ<τ) : weightedPlaneQuartic U w c σ τ≤Q :=
    weightedPlaneQuartic_le_cutoff U w c σ τ hlt
  have hS (a σ τ : Fin 4) (hlt : σ<τ) :
      (∑x : Site 4 n,(w (x-c))^2*potential (faceAlong U (x+step a) σ τ)^2)≤2*Q+2*B := by
    have hs:=weighted_plane_shift_le U w c a σ τ (hlocal a σ τ hlt)
    have hp:=hP σ τ hlt
    have he:=forwardCutoffError_face_le U w c a σ τ hlt
    change _≤2*Q+2*B
    linarith only [hs,hp,he]
  have hp (x : Site 4 n) :
      (w (x-c))^2*‖WilsonBianchi.covariantDefect U x μ ν ρ‖^2≤216*(
        (w (x-c))^2*potential (faceAlong U x μ ν)^2+
        (w (x-c))^2*potential (faceAlong U (x+step ν) μ ρ)^2+
        (w (x-c))^2*potential (faceAlong U x ν ρ)^2+
        (w (x-c))^2*potential (faceAlong U (x+step ρ) μ ν)^2+
        (w (x-c))^2*potential (faceAlong U x μ ρ)^2+
        (w (x-c))^2*potential (faceAlong U (x+step μ) ν ρ)^2) := by
    calc
      _≤(w (x-c))^2*(216*∑i : Fin 6,potential (WilsonBianchi.orientedFaces U x μ ν ρ i)^2) :=
        mul_le_mul_of_nonneg_left (bianchi_squared_at U x μ ν ρ) (sq_nonneg _)
      _=_ := by rw [orientedFaces_squared_sum];ring
  have h:=sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)
  rw [←mul_sum] at h
  simp only [sum_add_distrib] at h
  have h0:=hP μ ν hμν
  have h1:=hS ν μ ρ hμρ
  have h2:=hP ν ρ hνρ
  have h3:=hS ρ μ ν hμν
  have h4:=hP μ ρ hμρ
  have h5:=hS μ ν ρ hνρ
  change (∑x : Site 4 n,(w (x-c))^2*‖WilsonBianchi.covariantDefect U x μ ν ρ‖^2)≤
    216*(weightedPlaneQuartic U w c μ ν+
      (∑x : Site 4 n,(w (x-c))^2*potential (faceAlong U (x+step ν) μ ρ)^2)+
      weightedPlaneQuartic U w c ν ρ+
      (∑x : Site 4 n,(w (x-c))^2*potential (faceAlong U (x+step ρ) μ ν)^2)+
      weightedPlaneQuartic U w c μ ρ+
      (∑x : Site 4 n,(w (x-c))^2*potential (faceAlong U (x+step μ) ν ρ)^2)) at h
  change _≤2048*(Q+B)
  linarith only [h,h0,h1,h2,h3,h4,h5,hQ,hB]

lemma cutoffBianchiEnergy_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n)
    (hlocal : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U w (c+step a) μ ν≤1) :
    cutoffBianchiEnergy U w c≤8192*(cutoffQuartic U w c+forwardBoundaryEnergy U w c (curvature U)) := by
  have h (i : Fin 4) :
      (∑x : Site 4 n,(w (x-c))^2*‖WilsonBianchi.covariantDefect U x (triple i 0) (triple i 1) (triple i 2)‖^2)≤
        2048*(cutoffQuartic U w c+forwardBoundaryEnergy U w c (curvature U)) := by
    fin_cases i
    · exact weighted_bianchi_triple_le U w c 0 1 2 (by decide) (by decide) hlocal
    · exact weighted_bianchi_triple_le U w c 0 1 3 (by decide) (by decide) hlocal
    · exact weighted_bianchi_triple_le U w c 0 2 3 (by decide) (by decide) hlocal
    · exact weighted_bianchi_triple_le U w c 1 2 3 (by decide) (by decide) hlocal
  have hs:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 4)))=>h i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  change cutoffBianchiEnergy U w c≤4*(2048*(cutoffQuartic U w c+forwardBoundaryEnergy U w c (curvature U))) at hs
  linarith only [hs]


/-- A local covariant Caccioppoli estimate for the actual Wilson curvature.
Only the cutoff support and its one-step translates enter the hypotheses;
all derivative-of-cutoff energy is retained. -/
theorem wilson_cutoff_caccioppoli {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^40)
    (h0 : ∀μ ν : Fin 4,μ<ν → localPlaneAction U w c μ ν≤δ)
    (hp : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U w (c+step a) μ ν≤δ)
    (hm : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U w (c-step a) μ ν≤δ) :
    gradientEnergy U (cutoffForm w c (curvature U))≤
      8*cutoffForceEnergy U w c+65536*boundaryEnergy U w c (curvature U)+
        262144*Real.sqrt δ*formEnergy (cutoffForm w c (curvature U))/(n+3:ℝ)^2 := by
  let H:=cutoffForm w c (curvature U)
  let G:=gradientEnergy U H
  let E:=(∑i : Fin 4,energy (exterior U H i))+(∑i : Fin 4,energy (divergence U H i))
  let P:=cutoffForceEnergy U w c
  let Q:=cutoffQuartic U w c
  let B:=boundaryEnergy U w c (curvature U)
  let Bp:=forwardBoundaryEnergy U w c (curvature U)
  let M:=formEnergy H
  let y:=M/(n+3:ℝ)^2
  let x:=Real.sqrt δ
  have hnG : 0≤G := gradientEnergy_nonneg U H
  have hnP : 0≤P := sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by positivity))
  have hnBp : 0≤Bp := forwardBoundaryEnergy_nonneg U w c _
  have hnBm := backwardBoundaryEnergy_nonneg U w c (curvature U)
  have hnB : 0≤B := add_nonneg hnBp hnBm
  have hBp : Bp≤B := le_add_of_nonneg_right hnBm
  have hnM : 0≤M := sum_nonneg (fun _ _=>energy_nonneg _)
  have hny : 0≤y := div_nonneg hnM (sq_nonneg _)
  have hnx : 0≤x := Real.sqrt_nonneg _
  have hδone : δ≤1 := hδsmall.trans (by norm_num)
  have hC (μ ν : Fin 4) (hlt : μ<ν) : localChordEnergy U w c μ ν≤2*δ := by
    rw [localChordEnergy_eq]
    exact mul_le_mul_of_nonneg_left (hm ν μ ν hlt) (by norm_num)
  have hMsmall : 2*δ≤1/(2:ℝ)^24 := by nlinarith only [hδsmall]
  have hh:=cutoff_hodge_le U w c hMsmall hC (curvature U)
  change G≤2*E+32*Real.sqrt (2*δ)*M/(n+3:ℝ)^2 at hh
  have hh' : G≤2*E+32*Real.sqrt (2*δ)*y := by simpa only [y,mul_div_assoc] using hh
  have hd:=cutoff_differential_wilson U w c
  change E≤2*(cutoffBianchiEnergy U w c+P)+72*B at hd
  have hb:=cutoffBianchiEnergy_le U w c (fun a μ ν hlt=>(hp a μ ν hlt).trans hδone)
  change cutoffBianchiEnergy U w c≤8192*(Q+Bp) at hb
  have hmain : G≤4*P+32768*Q+32912*B+32*Real.sqrt (2*δ)*y := by
    linarith only [hh',hd,hb,hBp]
  have hqr:=cutoffQuartic_le_roots U w c hδone h0
  have hs:=form_sobolev U H
  have hq' := hqr.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hδ))
  have hq : Q≤144*δ*G+4*δ*y := by
    change Q≤2*δ*(72*G+2*M/(n+3:ℝ)^2) at hq'
    calc
      _≤2*δ*(72*G+2*M/(n+3:ℝ)^2) := hq'
      _=_ := by dsimp only [y];ring
  have hcoef : 4718592*δ≤1/4 := by nlinarith only [hδsmall]
  have hcoefG:=mul_le_mul_of_nonneg_right hcoef hnG
  have hqpay:=mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤32768)
  have hx : x≤1/1048576 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1/1048576)).mpr
    norm_num at hδsmall ⊢
    exact hδsmall
  have hδx : δ≤x := by
    have he:=Real.sq_sqrt hδ
    change x^2=δ at he
    nlinarith only [he,hx,hnx]
  have hroot : Real.sqrt (2*δ)≤2*x := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have he:=Real.sq_sqrt hδ
    change x^2=δ at he
    nlinarith only [he,hδ]
  have hmass : (131072*δ+32*Real.sqrt (2*δ))*y≤131136*x*y := by
    have h1:=mul_le_mul_of_nonneg_right hδx hny
    have h2:=mul_le_mul_of_nonneg_right hroot hny
    nlinarith only [h1,h2]
  have hxy : 0≤x*y := mul_nonneg hnx hny
  calc
    _≤8*P+65536*B+262144*x*y := by nlinarith only [hmain,hqpay,hcoefG,hmass,hnP,hnB,hxy]
    _=_ := by dsimp only [P,B,x,y,M,H];ring

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy




namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedDissipation SU2WilsonBlockIntegration

lemma forwardCutoffError_energy_eq {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) :
    energy (forwardCutoffError U w c μ f)=
      ∑x : Site 4 n,(w (x+step μ-c)-w (x-c))^2*‖f (x+step μ)‖^2 := by
  simp only [energy,forwardCutoffError,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_forward]

lemma backwardCutoffError_energy_eq {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) :
    energy (backwardCutoffError U w c μ f)=
      ∑x : Site 4 n,(w (x+step μ-c)-w (x-c))^2*‖f x‖^2 := by
  simp only [energy,backwardCutoffError,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_backward]
  have h:=Equiv.sum_comp (Equiv.addRight (step (n:=n) μ))
    (fun x : Site 4 n=>(w (x-step μ-c)-w (x-c))^2*‖f (x-step μ)‖^2)
  change (∑x : Site 4 n,(w (x+step μ-step μ-c)-w (x+step μ-c))^2*‖f (x+step μ-step μ)‖^2)=_ at h
  rw [←h]
  apply sum_congr rfl
  intro x _
  simp only [add_sub_cancel_right]
  ring

lemma boundaryEnergy_eq {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) :
    boundaryEnergy U w c F=∑μ : Fin 4,∑i : Fin 6,∑x : Site 4 n,
      (w (x+step μ-c)-w (x-c))^2*(‖F i (x+step μ)‖^2+‖F i x‖^2) := by
  simp only [boundaryEnergy,forwardBoundaryEnergy,backwardBoundaryEnergy,
    forwardCutoffError_energy_eq,backwardCutoffError_energy_eq]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro μ _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- Curvature mass at precisely those edge endpoints where the cutoff changes. -/
def boundaryFieldMass {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (F : Form n) : ℝ :=
  ∑μ : Fin 4,∑i : Fin 6,∑x : Site 4 n,
    if w (x+step μ-c)=w (x-c) then 0 else ‖F i (x+step μ)‖^2+‖F i x‖^2

lemma boundaryFieldMass_nonneg {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (F : Form n) :
    0≤boundaryFieldMass w c F :=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by split_ifs <;> positivity)))

lemma boundaryEnergy_le_slope {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (F : Form n) {slope : ℝ} (hslope0 : 0≤slope)
    (hslope : ∀x : Site 4 n,∀μ : Fin 4,|w (x+step μ-c)-w (x-c)|≤slope) :
    boundaryEnergy U w c F≤slope^2*boundaryFieldMass w c F := by
  rw [boundaryEnergy_eq]
  unfold boundaryFieldMass
  simp only [mul_sum]
  apply sum_le_sum
  intro μ _
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro x _
  by_cases hx : w (x+step μ-c)=w (x-c)
  · simp [hx]
  · rw [ite_eq_right hx]
    have h:=(sq_le_sq₀ (abs_nonneg _) hslope0).mpr (hslope x μ)
    rw [sq_abs] at h
    exact mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma localPlaneAction_normalizedWindow {n R : ℕ} (hR : 0<R) (U : Link 4 n → SU2)
    (c : Site 4 n) (μ ν : Fin 4) :
    localPlaneAction U (WilsonLatticeWindows.normalizedWindow n R) c μ ν=
      localPlaneAction U (WilsonLatticeWindows.window n R) c μ ν := by
  unfold localPlaneAction
  simp only [WilsonLatticeWindows.normalizedWindow_zero_iff hR]

lemma boundaryEnergy_normalizedWindow_le {n R : ℕ} (hR : 0<R) (U : Link 4 n → SU2)
    (c : Site 4 n) (F : Form n) :
    boundaryEnergy U (WilsonLatticeWindows.normalizedWindow n R) c F≤
      boundaryFieldMass (WilsonLatticeWindows.normalizedWindow n R) c F/(R : ℝ)^2 := by
  have hr : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have hslope (x : Site 4 n) (μ : Fin 4) :
      |WilsonLatticeWindows.normalizedWindow n R (x+step μ-c)-
        WilsonLatticeWindows.normalizedWindow n R (x-c)|≤1/(R : ℝ) := by
    have he : x+step μ-c=(x-c)+step μ := by abel
    rw [he]
    exact WilsonLatticeWindows.normalizedWindow_difference_abs hR (x-c) μ
  have h:=boundaryEnergy_le_slope U _ c F (by positivity : (0:ℝ)≤1/(R : ℝ)) hslope
  calc
    _≤(1/(R : ℝ))^2*boundaryFieldMass (WilsonLatticeWindows.normalizedWindow n R) c F := h
    _=_ := by rw [div_pow,one_pow];ring

/-- An actual local Wilson estimate with its explicit R^-2 boundary cost. -/
theorem wilson_tent_caccioppoli {n R : ℕ} (hR : R≤n+3) (hRpos : 0<R)
    (U : Link 4 n → SU2) (c : Site 4 n) {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^40)
    (h0 : ∀μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window n R) c μ ν≤δ)
    (hp : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window n R) (c+step a) μ ν≤δ)
    (hm : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window n R) (c-step a) μ ν≤δ) :
    gradientEnergy U (cutoffForm (WilsonLatticeWindows.normalizedWindow n R) c (curvature U))≤
      8*cutoffForceEnergy U (WilsonLatticeWindows.normalizedWindow n R) c+
      65536*boundaryFieldMass (WilsonLatticeWindows.normalizedWindow n R) c (curvature U)/(R : ℝ)^2+
      262144*Real.sqrt δ*formEnergy (cutoffForm (WilsonLatticeWindows.normalizedWindow n R) c (curvature U))/(R : ℝ)^2 := by
  let w:=WilsonLatticeWindows.normalizedWindow n R
  have he (x : Site 4 n) (μ ν : Fin 4) : localPlaneAction U w x μ ν=
      localPlaneAction U (WilsonLatticeWindows.window n R) x μ ν := localPlaneAction_normalizedWindow hRpos U x μ ν
  have h:=wilson_cutoff_caccioppoli U w c hδ hδsmall
    (fun μ ν hlt=>by rw [he];exact h0 μ ν hlt)
    (fun a μ ν hlt=>by rw [he];exact hp a μ ν hlt)
    (fun a μ ν hlt=>by rw [he];exact hm a μ ν hlt)
  have hb:=boundaryEnergy_normalizedWindow_le hRpos U c (curvature U)
  have hm0 : 0≤formEnergy (cutoffForm w c (curvature U)) := sum_nonneg (fun _ _=>energy_nonneg _)
  have hscale : formEnergy (cutoffForm w c (curvature U))/(n+3:ℝ)^2≤
      formEnergy (cutoffForm w c (curvature U))/(R : ℝ)^2 := by
    apply div_le_div_of_nonneg_left hm0 (sq_pos_of_pos (Nat.cast_pos.mpr hRpos))
    have hr : (R : ℝ)≤n+3 := by exact_mod_cast hR
    nlinarith only [hr,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) R]
  have hb' := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤65536)
  have hm' := mul_le_mul_of_nonneg_left hscale (by positivity : 0≤262144*Real.sqrt δ)
  calc
    _≤8*cutoffForceEnergy U w c+65536*boundaryEnergy U w c (curvature U)+
      262144*Real.sqrt δ*formEnergy (cutoffForm w c (curvature U))/(n+3:ℝ)^2 := h
    _≤8*cutoffForceEnergy U w c+
      65536*boundaryFieldMass w c (curvature U)/(R : ℝ)^2+
      262144*Real.sqrt δ*formEnergy (cutoffForm w c (curvature U))/(R : ℝ)^2 := by
      have hbEq : 65536*boundaryFieldMass w c (curvature U)/(R : ℝ)^2=
        65536*(boundaryFieldMass w c (curvature U)/(R : ℝ)^2) := by ring
      have hmEq : 262144*Real.sqrt δ*formEnergy (cutoffForm w c (curvature U))/(R : ℝ)^2=
        262144*Real.sqrt δ*(formEnergy (cutoffForm w c (curvature U))/(R : ℝ)^2) := by ring
      rw [hbEq,hmEq]
      simpa only [mul_div_assoc] using add_le_add (add_le_add le_rfl hb') hm'

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy

namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedDissipation SU2WilsonBlockIntegration


def cutoffCubic {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) : ℝ :=
  ∑i : Fin 6,∑x : Site 4 n,(w (x-c))^2*
    potentialCubic (potential (faceAlong U x (planeAxes i).1 (planeAxes i).2))

lemma cutoffCubic_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) :
    0≤cutoffCubic U w c :=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>mul_nonneg (sq_nonneg _) (potentialCubic_nonneg (potential_bounds _).1)))

lemma cutoffCubic_le_roots {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) {δ : ℝ} (hδone : δ≤1)
    (hlocal : ∀μ ν : Fin 4,μ<ν → localPlaneAction U w c μ ν≤δ) :
    cutoffCubic U w c≤Real.sqrt δ*∑i : Fin 6,Real.sqrt (fourthEnergy (cutoff w c (curvature U i))) := by
  have hp (i : Fin 6) := (weighted_plane_cubic_local_le U w c i (fun x hx=>(local_plane_point U w c x _ _ hx).trans ((hlocal _ _ (planeAxes_lt i)).trans hδone))).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlocal _ _ (planeAxes_lt i))) (Real.sqrt_nonneg _))
  have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>hp i)
  simpa only [cutoffCubic,←mul_sum] using h

/-- Local nonlinear moments paid by the actual force and the cutoff boundary. -/
theorem wilson_cutoff_moments {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^40)
    (h0 : ∀μ ν : Fin 4,μ<ν → localPlaneAction U w c μ ν≤δ)
    (hp : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U w (c+step a) μ ν≤δ)
    (hm : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U w (c-step a) μ ν≤δ) :
    cutoffCubic U w c≤1024*Real.sqrt δ*cutoffForceEnergy U w c+
        8388608*Real.sqrt δ*boundaryEnergy U w c (curvature U)+
        33554432*Real.sqrt δ*formEnergy (cutoffForm w c (curvature U))/(n+3:ℝ)^2 ∧
    cutoffQuartic U w c≤2048*δ*cutoffForceEnergy U w c+
        16777216*δ*boundaryEnergy U w c (curvature U)+
        67108864*δ*formEnergy (cutoffForm w c (curvature U))/(n+3:ℝ)^2 := by
  let G:=gradientEnergy U (cutoffForm w c (curvature U))
  let P:=cutoffForceEnergy U w c
  let B:=boundaryEnergy U w c (curvature U)
  let y:=formEnergy (cutoffForm w c (curvature U))/(n+3:ℝ)^2
  let x:=Real.sqrt δ
  have hnx : 0≤x := Real.sqrt_nonneg _
  have hx : x≤1 := (Real.sqrt_le_left (by norm_num)).mpr (hδsmall.trans (by norm_num))
  have hnP : 0≤P := sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by positivity))
  have hnB : 0≤B := add_nonneg (forwardBoundaryEnergy_nonneg U w c _) (backwardBoundaryEnergy_nonneg U w c _)
  have hny : 0≤y := div_nonneg (sum_nonneg (fun _ _=>energy_nonneg _)) (sq_nonneg _)
  have hc:=cutoffCubic_le_roots U w c (hδsmall.trans (by norm_num)) h0
  have hq:=cutoffQuartic_le_roots U w c (hδsmall.trans (by norm_num)) h0
  have hs:=form_sobolev U (cutoffForm w c (curvature U))
  have hg:=wilson_cutoff_caccioppoli U w c hδ hδsmall h0 hp hm
  have hg' : G≤8*P+65536*B+262144*x*y := by
    simpa only [G,P,B,x,y,mul_div_assoc] using hg
  have hs' : (∑i : Fin 6,Real.sqrt (fourthEnergy (cutoff w c (curvature U i))))≤72*G+2*y := by
    simpa only [G,y,cutoffForm,mul_div_assoc] using hs
  have hr:=hs'.trans (add_le_add (mul_le_mul_of_nonneg_left hg' (by norm_num : (0:ℝ)≤72)) le_rfl)
  have hcx:=hc.trans (mul_le_mul_of_nonneg_left hr hnx)
  have hqx:=hq.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num) hδ))
  have hxy:=mul_le_mul_of_nonneg_right hx hny
  have hxx : x*x*y≤x*y := by simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_left hxy hnx
  have hδxy : δ*x*y≤δ*y := by simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_left hxy hδ
  have hxp : 0≤x*P := mul_nonneg hnx hnP
  have hxb : 0≤x*B := mul_nonneg hnx hnB
  have hxy0 : 0≤x*y := mul_nonneg hnx hny
  have hδp : 0≤δ*P := mul_nonneg hδ hnP
  have hδb : 0≤δ*B := mul_nonneg hδ hnB
  have hδy : 0≤δ*y := mul_nonneg hδ hny
  constructor
  · have hC : cutoffCubic U w c≤1024*x*P+8388608*x*B+33554432*x*y := by
      nlinarith only [hcx,hxx,hxp,hxb,hxy0]
    simpa only [x,P,B,y,mul_div_assoc] using hC
  · have hQ : cutoffQuartic U w c≤2048*δ*P+16777216*δ*B+67108864*δ*y := by
      nlinarith only [hqx,hδxy,hδp,hδb,hδy]
    simpa only [P,B,y,mul_div_assoc] using hQ

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy

namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedDissipation SU2WilsonBlockIntegration

lemma boundaryFieldMass_component_le {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n)
    (μ : Fin 4) (f : Field n) :
    (∑x : Site 4 n,if w (x+step μ-c)=w (x-c) then 0 else ‖f (x+step μ)‖^2+‖f x‖^2)≤
      2*localFieldMass w c f+localFieldMass w (c-step μ) f+localFieldMass w (c+step μ) f := by
  have hp (x : Site 4 n) :
      (if w (x+step μ-c)=w (x-c) then 0 else ‖f (x+step μ)‖^2+‖f x‖^2)≤
      (if w (x-c)=0 then 0 else ‖f x‖^2)+
      (if w (x+step μ-c)=0 then 0 else ‖f x‖^2)+
      (if w (x-c)=0 then 0 else ‖f (x+step μ)‖^2)+
      (if w (x+step μ-c)=0 then 0 else ‖f (x+step μ)‖^2) := by
    by_cases hc : w (x+step μ-c)=w (x-c)
    · simp only [ite_eq_left hc]
      positivity
    · rw [ite_eq_right hc]
      by_cases hx : w (x-c)=0
      · have hy : w (x+step μ-c)≠0 := by intro hy;exact hc (hy.trans hx.symm)
        simp only [ite_eq_left hx,ite_eq_right hy,zero_add,add_zero]
        ring_nf
        exact le_rfl
      · rw [ite_eq_right hx]
        by_cases hy : w (x+step μ-c)=0
        · simp only [ite_eq_left hy,ite_eq_right hx,add_zero]
          exact le_of_eq (add_comm _ _)
        · simp only [ite_eq_right hy,ite_eq_right hx]
          nlinarith only [sq_nonneg ‖f x‖,sq_nonneg ‖f (x+step μ)‖]
  have h:=sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)
  simp only [sum_add_distrib] at h
  have hminus : (∑x : Site 4 n,if w (x+step μ-c)=0 then 0 else ‖f x‖^2)=
      localFieldMass w (c-step μ) f := by
    unfold localFieldMass
    apply sum_congr rfl
    intro x _
    have he : x+step μ-c=x-(c-step μ) := by abel
    rw [he]
  have hplus : (∑x : Site 4 n,if w (x-c)=0 then 0 else ‖f (x+step μ)‖^2)=
      localFieldMass w (c+step μ) f := by
    have h:=Equiv.sum_comp (Equiv.addRight (step (n:=n) μ))
      (fun x : Site 4 n=>if w (x-(c+step μ))=0 then 0 else ‖f x‖^2)
    have he (x : Site 4 n) : x+step μ-(c+step μ)=x-c := by abel
    change (∑x : Site 4 n,if w (x+step μ-(c+step μ))=0 then 0 else ‖f (x+step μ)‖^2)=_ at h
    simpa only [he,localFieldMass] using h
  have hsame : (∑x : Site 4 n,if w (x+step μ-c)=0 then 0 else ‖f (x+step μ)‖^2)=
      localFieldMass w c f := by
    exact Equiv.sum_comp (Equiv.addRight (step (n:=n) μ))
      (fun x : Site 4 n=>if w (x-c)=0 then 0 else ‖f x‖^2)
  rw [hminus,hplus,hsame] at h
  change _≤localFieldMass w c f+localFieldMass w (c-step μ) f+localFieldMass w (c+step μ) f+localFieldMass w c f at h
  change _≤2*localFieldMass w c f+localFieldMass w (c-step μ) f+localFieldMass w (c+step μ) f
  linarith only [h]

/-- Literal action on the cutoff support and its adjacent translates. -/
def cutoffOuterAction {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) : ℝ :=
  ∑μ : Fin 4,∑i : Fin 6,
    (2*localPlaneAction U w c (planeAxes i).1 (planeAxes i).2+
      localPlaneAction U w (c-step μ) (planeAxes i).1 (planeAxes i).2+
      localPlaneAction U w (c+step μ) (planeAxes i).1 (planeAxes i).2)

lemma cutoffOuterAction_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) :
    0≤cutoffOuterAction U w c := by
  unfold cutoffOuterAction
  apply sum_nonneg
  intro μ _
  apply sum_nonneg
  intro i _
  apply add_nonneg
  · apply add_nonneg
    · apply mul_nonneg (by norm_num)
      exact sum_nonneg (fun _ _=>by split_ifs;exact le_rfl;exact (potential_bounds _).1)
    · exact sum_nonneg (fun _ _=>by split_ifs;exact le_rfl;exact (potential_bounds _).1)
  · exact sum_nonneg (fun _ _=>by split_ifs;exact le_rfl;exact (potential_bounds _).1)

lemma boundaryFieldMass_curvature_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) : boundaryFieldMass w c (curvature U)≤2*cutoffOuterAction U w c := by
  unfold boundaryFieldMass cutoffOuterAction
  simp only [mul_sum]
  apply sum_le_sum
  intro μ _
  apply sum_le_sum
  intro i _
  have h:=boundaryFieldMass_component_le w c μ (curvature U i)
  have h0:=local_curvature_mass_le U w c i
  have hm:=local_curvature_mass_le U w (c-step μ) i
  have hp:=local_curvature_mass_le U w (c+step μ) i
  linarith only [h,h0,hm,hp]

lemma boundaryEnergy_tent_action_le {n R : ℕ} (hR : 0<R) (U : Link 4 n → SU2)
    (c : Site 4 n) :
    boundaryEnergy U (WilsonLatticeWindows.normalizedWindow n R) c (curvature U)≤
      2*cutoffOuterAction U (WilsonLatticeWindows.window n R) c/(R : ℝ)^2 := by
  have h:=boundaryEnergy_normalizedWindow_le hR U c (curvature U)
  have hb:=boundaryFieldMass_curvature_le U (WilsonLatticeWindows.normalizedWindow n R) c
  have he : cutoffOuterAction U (WilsonLatticeWindows.normalizedWindow n R) c=
      cutoffOuterAction U (WilsonLatticeWindows.window n R) c := by
    unfold cutoffOuterAction
    simp only [localPlaneAction_normalizedWindow hR]
  rw [he] at hb
  exact h.trans (div_le_div_of_nonneg_right hb (sq_nonneg _))

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy

namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedDissipation SU2WilsonBlockIntegration

lemma sum_planeAxes_value (f : Plane 4 → ℝ) :
    (∑i : Fin 6,f ⟨planeAxes i,planeAxes_lt i⟩)=∑a : Plane 4,f a := by
  rw [WilsonMaxwellBlock.PathBlock.sum_plane_four]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  norm_num only [planeAxes,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.reduceFinMk]
  ring

lemma sum_weighted_plane_value {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (v : SU2 → ℝ) :
    (∑i : Fin 6,∑x : Site 4 n,(w (x-c))^2*v (faceAlong U x (planeAxes i).1 (planeAxes i).2))=
      ∑p : Plaquette 4 n,(w (p.1-c))^2*v (holonomy (fun j=>U (linkAt p j))) := by
  rw [sum_comm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  calc
    _=∑a : Plane 4,(w (x-c))^2*v (faceAlong U x a.1.1 a.1.2) :=
      sum_planeAxes_value (fun a=>(w (x-c))^2*v (faceAlong U x a.1.1 a.1.2))
    _=_ := by
      apply sum_congr rfl
      intro a _
      rw [faceAlong_eq_holonomy U (x,a)]

lemma cutoffCubic_eq_plaquettes {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) :
    cutoffCubic U w c=∑p : Plaquette 4 n,(w (p.1-c))^2*
      potentialCubic (potential (holonomy (fun j=>U (linkAt p j)))) :=
  sum_weighted_plane_value U w c (fun q=>potentialCubic (potential q))

lemma cutoffQuartic_eq_plaquettes {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) :
    cutoffQuartic U w c=∑p : Plaquette 4 n,(w (p.1-c))^2*
      potential (holonomy (fun j=>U (linkAt p j)))^2 :=
  sum_weighted_plane_value U w c (fun q=>potential q^2)

lemma weighted_plaquette_moment_interior_le {n R : ℕ} (hR : 0<R)
    (v : Plaquette 4 n → ℝ) (hv : ∀p,0≤v p) (c : Site 4 n) (p : Plaquette 4 n)
    (hnear : dist (linkAt p 0) ((c,0) : Link 4 n)≤(R : ℝ)/2) :
    v p≤256*∑q : Plaquette 4 n,(WilsonLatticeWindows.normalizedWindow n R (q.1-c))^2*v q := by
  let w:=WilsonLatticeWindows.normalizedWindow n R
  have hw:=WilsonLatticeWindows.normalizedWindow_interior_dist hR (linkAt p 0) ((c,0) : Link 4 n) hnear
  change (1/16:ℝ)≤w (p.1-c) at hw
  have hw2 : (1/256:ℝ)≤(w (p.1-c))^2 := by nlinarith only [hw,sq_nonneg (w (p.1-c)-1/16)]
  have hs:=single_le_sum (s:=univ) (f:=fun q : Plaquette 4 n=>(w (q.1-c))^2*v q)
    (fun q _=>mul_nonneg (sq_nonneg _) (hv q)) (mem_univ p)
  have h:=mul_le_mul_of_nonneg_right hw2 (hv p)
  change _≤256*∑q : Plaquette 4 n,(w (q.1-c))^2*v q
  nlinarith only [hs,h]

lemma cubic_potential_near_le_cutoff {n R : ℕ} (hR : 0<R) (U : Link 4 n → SU2)
    (c : Site 4 n) (p : Plaquette 4 n)
    (hnear : dist (linkAt p 0) ((c,0) : Link 4 n)≤(R : ℝ)/2) :
    potentialCubic (potential (holonomy (fun j=>U (linkAt p j))))≤
      256*cutoffCubic U (WilsonLatticeWindows.normalizedWindow n R) c := by
  rw [cutoffCubic_eq_plaquettes]
  exact weighted_plaquette_moment_interior_le hR
    (fun q=>potentialCubic (potential (holonomy (fun j=>U (linkAt q j)))))
    (fun _=>potentialCubic_nonneg (potential_bounds _).1) c p hnear

lemma energy_cutoff_le_local_mass {n : ℕ} (w : Site 4 n → ℝ) (hw : ∀x,|w x|≤1)
    (c : Site 4 n) (f : Field n) : energy (cutoff w c f)≤localFieldMass w c f := by
  rw [energy_cutoff_eq]
  unfold localFieldMass
  apply sum_le_sum
  intro x _
  by_cases hx : w (x-c)=0
  · simp [hx]
  · rw [ite_eq_right hx]
    have h:=(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr (hw (x-c))
    simp only [sq_abs,one_pow] at h
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖f x‖)

lemma cutoff_form_mass_le_outer_action {n : ℕ} (U : Link 4 n → SU2)
    (w : Site 4 n → ℝ) (hw : ∀x,|w x|≤1) (c : Site 4 n) :
    formEnergy (cutoffForm w c (curvature U))≤2*cutoffOuterAction U w c := by
  let A:=∑i : Fin 6,localPlaneAction U w c (planeAxes i).1 (planeAxes i).2
  have hM : formEnergy (cutoffForm w c (curvature U))≤2*A := by
    have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>
      (energy_cutoff_le_local_mass w hw c (curvature U i)).trans (local_curvature_mass_le U w c i))
    simpa only [formEnergy,cutoffForm,←mul_sum,A] using h
  let B : Fin 4 → ℝ := fun μ=>∑i : Fin 6,
    (2*localPlaneAction U w c (planeAxes i).1 (planeAxes i).2+
      localPlaneAction U w (c-step μ) (planeAxes i).1 (planeAxes i).2+
      localPlaneAction U w (c+step μ) (planeAxes i).1 (planeAxes i).2)
  have hnB (μ : Fin 4) : 0≤B μ := sum_nonneg (fun i _=>
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (localPlaneAction_nonneg U w c _ _))
      (localPlaneAction_nonneg U w (c-step μ) _ _)) (localPlaneAction_nonneg U w (c+step μ) _ _))
  have hB : B 0≤cutoffOuterAction U w c :=
    single_le_sum (s:=univ) (f:=B) (fun μ _=>hnB μ) (mem_univ 0)
  have hAB : A≤B 0 := by
    apply sum_le_sum
    intro i _
    have h0:=localPlaneAction_nonneg U w c (planeAxes i).1 (planeAxes i).2
    have hm:=localPlaneAction_nonneg U w (c-step (0 : Fin 4)) (planeAxes i).1 (planeAxes i).2
    have hp:=localPlaneAction_nonneg U w (c+step (0 : Fin 4)) (planeAxes i).1 (planeAxes i).2
    linarith only [h0,hm,hp]
  linarith only [hM,hAB,hB]

lemma tent_cutoff_mass_le_outer_action {n R : ℕ} (hR : 0<R) (U : Link 4 n → SU2)
    (c : Site 4 n) :
    formEnergy (cutoffForm (WilsonLatticeWindows.normalizedWindow n R) c (curvature U))≤
      2*cutoffOuterAction U (WilsonLatticeWindows.window n R) c := by
  have hw (x : Site 4 n) : |WilsonLatticeWindows.normalizedWindow n R x|≤1 := by
    rw [abs_of_nonneg (WilsonLatticeWindows.normalizedWindow_nonneg n R x)]
    exact WilsonLatticeWindows.normalizedWindow_le_one hR x
  have h:=cutoff_form_mass_le_outer_action U _ hw c
  have he : cutoffOuterAction U (WilsonLatticeWindows.normalizedWindow n R) c=
      cutoffOuterAction U (WilsonLatticeWindows.window n R) c := by
    unfold cutoffOuterAction
    simp only [localPlaneAction_normalizedWindow hR]
  rw [he] at h
  exact h

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
