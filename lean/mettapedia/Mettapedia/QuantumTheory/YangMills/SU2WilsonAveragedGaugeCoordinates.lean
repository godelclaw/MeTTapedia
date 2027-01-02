import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedAlias
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness

/-!
# Exact gauge coordinates for the averaged Wilson tangent

The charged covariant gradient is rooted along the actual cell tree. All 49
free link coordinates and all sixteen scalar gauge coordinates remain
explicit. The within-cell and augmented coordinate changes have determinant
modulus one; the former also preserves product Lebesgue measure.

The raw complete translate average obeys the gauge transport identity after
adjoining the remaining coarse gauge scalar. The actual Maxwell symbol and
one-step generated Wilson symbol retain their gauge kernels. These are finite
Gaussian coordinate identities, with no nonlinear free-energy sign asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaugeCoordinates
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open MaxwellAveragedBackground (cellPhase)

abbrev Corner := WilsonMaxwellBlock.Cell.Corner

def prefixCorner (ε : Corner) (μ : Fin 4) : Corner := fun ν => if ν<μ then ε ν else 0

def pathPotential (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ) (ε : Corner) : ℂ :=
  ∑ μ, if ε μ=1 then cellPhase ζ (prefixCorner ε μ)*A (prefixCorner ε μ) μ else 0

def cellGradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (φ : Corner → ℂ) (ε : Corner) (μ : Fin 4) : ℂ :=
  ζ μ*wrap ψ ε μ*φ (SU2WilsonAveragedFourier.flip ε μ)-φ ε

lemma prefixCorner_tree (ε : Corner) (μ : Fin 4) :
    IsCellTree (prefixCorner ε μ,μ) := by
  constructor
  · simp only [prefixCorner,lt_self_iff_false,ite_false]
  · intro ν hν
    simp only [prefixCorner,not_lt.mpr hν.le,ite_false]

lemma pathPotential_free (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ)
    (hA : ∀ε μ,IsCellTree (ε,μ) → A ε μ=0) (ε : Corner) : pathPotential ζ A ε=0 := by
  unfold pathPotential
  apply sum_eq_zero
  intro μ _
  split_ifs
  · rw [hA _ _ (prefixCorner_tree ε μ),mul_zero]
  · rfl

lemma pathPotential_zero (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ) :
    pathPotential ζ A 0=0 := by simp only [pathPotential,Pi.zero_apply,Fin.zero_ne_one,ite_false,sum_const_zero]

lemma pathPotential_add (ζ : Fin 4 → ℂ) (A B : Corner → Fin 4 → ℂ) (ε : Corner) :
    pathPotential ζ (A+B) ε=pathPotential ζ A ε+pathPotential ζ B ε := by
  unfold pathPotential
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro μ _
  split_ifs <;> simp only [Pi.add_apply,mul_add,add_zero]

lemma pathPotential_tree_step (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ)
    (ε : Corner) (μ : Fin 4) (hε : IsCellTree (ε,μ)) :
    pathPotential ζ A (SU2WilsonAveragedFourier.flip ε μ)=pathPotential ζ A ε+cellPhase ζ ε*A ε μ := by
  have he : ε μ=0:=hε.1
  have hp : prefixCorner ε μ=ε := by
    funext ν
    by_cases h : ν<μ
    · simp only [prefixCorner,h,ite_true]
    · simp only [prefixCorner,h,ite_false]
      by_cases hv : ν=μ
      · subst ν;exact he.symm
      · exact (hε.2 ν (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hv))).symm
  have ht (ν : Fin 4) :
      (if (SU2WilsonAveragedFourier.flip ε μ) ν=1 then cellPhase ζ (prefixCorner (SU2WilsonAveragedFourier.flip ε μ) ν)*A (prefixCorner (SU2WilsonAveragedFourier.flip ε μ) ν) ν else 0)=
      (if ε ν=1 then cellPhase ζ (prefixCorner ε ν)*A (prefixCorner ε ν) ν else 0)+
      (if ν=μ then cellPhase ζ ε*A ε μ else 0) := by
    by_cases h : ν=μ
    · subst ν
      have hf : prefixCorner (SU2WilsonAveragedFourier.flip ε μ) μ=prefixCorner ε μ := by
        funext κ
        by_cases hk : κ<μ
        · simp only [prefixCorner,hk,ite_true,SU2WilsonAveragedFourier.flip,Function.update_of_ne (ne_of_lt hk)]
        · simp only [prefixCorner,hk,ite_false]
      rw [hf,hp]
      simp only [SU2WilsonAveragedFourier.flip,Function.update_self,he,zero_add,ite_true,Fin.zero_ne_one,ite_false,zero_add]
    · have hflip : (SU2WilsonAveragedFourier.flip ε μ) ν=ε ν:=Function.update_of_ne h _ _
      rw [hflip]
      by_cases hv : ε ν=1
      · have hn : ν<μ := by
          by_contra hh
          have hz:=hε.2 ν (lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm h))
          exact Fin.zero_ne_one (hz.symm.trans hv)
        have hf : prefixCorner (SU2WilsonAveragedFourier.flip ε μ) ν=prefixCorner ε ν := by
          funext κ
          by_cases hk : κ<ν
          · simp only [prefixCorner,hk,ite_true,SU2WilsonAveragedFourier.flip,Function.update_of_ne (ne_of_lt (hk.trans hn))]
          · simp only [prefixCorner,hk,ite_false]
        simp only [hv,ite_true,h,ite_false,add_zero,hf]
      · simp only [hv,ite_false,h,zero_add]
  unfold pathPotential
  simp_rw [ht]
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]

lemma cellPhase_flip {ζ : Fin 4 → ℂ} {ε : Corner} {μ : Fin 4} (he : ε μ=0) :
    cellPhase ζ (SU2WilsonAveragedFourier.flip ε μ)=cellPhase ζ ε*ζ μ := by
  have hh (ν : Fin 4) : ζ ν^((SU2WilsonAveragedFourier.flip ε μ) ν).val=
      ζ ν^(ε ν).val*(if ν=μ then ζ μ else 1) := by
    by_cases h : ν=μ
    · subst ν
      simp only [SU2WilsonAveragedFourier.flip,Function.update_self,he,zero_add,Fin.val_one,Fin.val_zero,pow_one,pow_zero,
        ite_true,one_mul]
    · simp only [SU2WilsonAveragedFourier.flip,Function.update_of_ne h,h,ite_false,mul_one]
  unfold cellPhase
  simp_rw [hh]
  rw [prod_mul_distrib]
  simp only [prod_ite_eq',mem_univ,ite_true]

lemma cellPhase_zero (ζ : Fin 4 → ℂ) : cellPhase ζ 0=1 := by
  simp only [cellPhase,Pi.zero_apply,Fin.val_zero,pow_zero,prod_const_one]

lemma cellPhase_ne_zero (ζ : Fin 4 → ℂ) (hζ : ∀μ,ζ μ≠0) (ε : Corner) : cellPhase ζ ε≠0 := by
  exact prod_ne_zero_iff.mpr (fun μ _=>pow_ne_zero _ (hζ μ))

def rootPotential (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ) (c : ℂ) (ε : Corner) : ℂ :=
  (c-pathPotential ζ A ε)/cellPhase ζ ε

lemma rootPotential_zero (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ) (c : ℂ) :
    rootPotential ζ A c 0=c := by rw [rootPotential,pathPotential_zero,cellPhase_zero,sub_zero,div_one]

lemma root_profile_tree {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (A : Corner → Fin 4 → ℂ) (c : ℂ)
    (ε : Corner) (μ : Fin 4) (hε : IsCellTree (ε,μ)) :
    (A+cellGradient ψ ζ (rootPotential ζ A c)) ε μ=0 := by
  have he : ε μ=0:=hε.1
  have hz:=cellPhase_ne_zero ζ hζ ε
  have hu:=hζ μ
  change A ε μ+(ζ μ*wrap ψ ε μ*rootPotential ζ A c (SU2WilsonAveragedFourier.flip ε μ)-rootPotential ζ A c ε)=0
  rw [show wrap ψ ε μ=1 by simp only [wrap,he,Fin.zero_ne_one,ite_false],mul_one]
  rw [rootPotential,rootPotential,cellPhase_flip he,pathPotential_tree_step ζ A ε μ hε]
  field_simp
  ring

lemma prefixCorner_eq_vec (ε : Corner) (μ : Fin 4) :
    prefixCorner ε μ=![if (0:Fin 4)<μ then ε 0 else 0,if (1:Fin 4)<μ then ε 1 else 0,
      if (2:Fin 4)<μ then ε 2 else 0,if (3:Fin 4)<μ then ε 3 else 0] := by
  ext i;fin_cases i <;> rfl

lemma flip_eq_vec (ε : Corner) (μ : Fin 4) :
    SU2WilsonAveragedFourier.flip ε μ=![if μ=0 then ε 0+1 else ε 0,if μ=1 then ε 1+1 else ε 1,
      if μ=2 then ε 2+1 else ε 2,if μ=3 then ε 3+1 else ε 3] := by
  funext i
  fin_cases μ <;> fin_cases i <;> rfl

lemma zero_corner : (0:Corner)=![0,0,0,0] := by ext i;fin_cases i <;> rfl

lemma pathPotential_gradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (φ : Corner → ℂ) (ε : Corner) :
    pathPotential ζ (cellGradient ψ ζ φ) ε=cellPhase ζ ε*φ ε-φ 0 := by
  have he : ε=![ε 0,ε 1,ε 2,ε 3] := by ext i;fin_cases i <;> rfl
  rw [he]
  generalize ε 0=a
  generalize ε 1=b
  generalize ε 2=c
  generalize ε 3=d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pathPotential,cellGradient,prefixCorner_eq_vec,flip_eq_vec,
      wrap,cellPhase,Fin.sum_univ_four,Fin.prod_univ_four,zero_corner] <;> ring

lemma flip_flip (ε : Corner) (μ : Fin 4) :
    SU2WilsonAveragedFourier.flip (SU2WilsonAveragedFourier.flip ε μ) μ=ε := by
  funext ν
  by_cases h : ν=μ
  · subst ν
    simp only [SU2WilsonAveragedFourier.flip,Function.update_self]
    exact (show ∀a : Fin 2,a+1+1=a by decide) (ε μ)
  · simp only [SU2WilsonAveragedFourier.flip,Function.update_of_ne h]

lemma wrap_mul_flip {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ε : Corner) (μ : Fin 4) :
    wrap ψ ε μ*wrap ψ (SU2WilsonAveragedFourier.flip ε μ) μ=ψ (step μ) := by
  by_cases he : ε μ=0
  · simp [wrap,SU2WilsonAveragedFourier.flip,he]
  · have he1 : ε μ=1:=by omega
    simp [wrap,SU2WilsonAveragedFourier.flip,he1]

def cellMean (ζ : Fin 4 → ℂ) (φ : Corner → ℂ) : ℂ :=
  (1/16:ℂ)*∑ε,cellPhase ζ ε*φ ε

def coarseGradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  (ζ μ)^2*ψ (step μ)-1

lemma cellBlock_gradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (φ : Corner → ℂ) (μ : Fin 4) :
    cellBlock ψ ζ (cellGradient ψ ζ φ) μ=coarseGradient ψ ζ μ*cellMean ζ φ := by
  have he (ε : Corner) :
      cellGradient ψ ζ φ ε μ+ζ μ*wrap ψ ε μ*cellGradient ψ ζ φ (SU2WilsonAveragedFourier.flip ε μ) μ=
      coarseGradient ψ ζ μ*φ ε := by
    unfold cellGradient coarseGradient
    rw [flip_flip]
    have hh:=wrap_mul_flip ψ ε μ
    calc
      _=(ζ μ)^2*(wrap ψ ε μ*wrap ψ (SU2WilsonAveragedFourier.flip ε μ) μ)*φ ε-φ ε:=by ring
      _=_:=by rw [hh];ring
  unfold cellBlock cellMean
  simp_rw [he]
  calc
    _=(1/16:ℂ)*∑ε,coarseGradient ψ ζ μ*(cellPhase ζ ε*φ ε) := by
      congr 1
      apply sum_congr rfl
      intro ε _
      ring
    _=_:=by rw [←mul_sum];ring

def connectorMean (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ) : ℂ :=
  (1/16:ℂ)*∑ε,pathPotential ζ A ε

lemma connectorMean_add (ζ : Fin 4 → ℂ) (A B : Corner → Fin 4 → ℂ) :
    connectorMean ζ (A+B)=connectorMean ζ A+connectorMean ζ B := by
  simp only [connectorMean,pathPotential_add,sum_add_distrib,mul_add]

lemma connectorMean_gradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (φ : Corner → ℂ) :
    connectorMean ζ (cellGradient ψ ζ φ)=cellMean ζ φ-φ 0 := by
  simp only [connectorMean,pathPotential_gradient,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card Corner:ℂ)=16 := by norm_num [Corner,Cell.Corner,Fintype.card_fun]
  rw [hc]
  unfold cellMean
  ring

lemma connectorMean_free (ζ : Fin 4 → ℂ) (A : Corner → Fin 4 → ℂ)
    (hA : ∀ε μ,IsCellTree (ε,μ) → A ε μ=0) : connectorMean ζ A=0 := by
  simp only [connectorMean,pathPotential_free ζ A hA,sum_const_zero,mul_zero]

def anchoredBlock {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (A : Corner → Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  cellBlock ψ ζ A μ-coarseGradient ψ ζ μ*connectorMean ζ A

lemma cellBlock_add {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (A B : Corner → Fin 4 → ℂ) (μ : Fin 4) :
    cellBlock ψ ζ (A+B) μ=cellBlock ψ ζ A μ+cellBlock ψ ζ B μ := by
  unfold cellBlock
  rw [←mul_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro ε _
  simp only [Pi.add_apply]
  ring

lemma anchoredBlock_add {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (A B : Corner → Fin 4 → ℂ) (μ : Fin 4) :
    anchoredBlock ψ ζ (A+B) μ=anchoredBlock ψ ζ A μ+anchoredBlock ψ ζ B μ := by
  simp only [anchoredBlock,cellBlock_add,connectorMean_add]
  ring

lemma anchoredBlock_gradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (φ : Corner → ℂ) (μ : Fin 4) :
    anchoredBlock ψ ζ (cellGradient ψ ζ φ) μ=coarseGradient ψ ζ μ*φ 0 := by
  rw [anchoredBlock,cellBlock_gradient,connectorMean_gradient]
  ring

lemma anchoredBlock_free {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (A : Corner → Fin 4 → ℂ) (hA : ∀ε μ,IsCellTree (ε,μ) → A ε μ=0) (μ : Fin 4) :
    anchoredBlock ψ ζ A μ=cellBlock ψ ζ A μ := by
  rw [anchoredBlock,connectorMean_free ζ A hA,mul_zero,sub_zero]

lemma root_profile_block {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (A : Corner → Fin 4 → ℂ) (c : ℂ) (μ : Fin 4) :
    cellBlock ψ ζ (A+cellGradient ψ ζ (rootPotential ζ A c)) μ=
      anchoredBlock ψ ζ A μ+coarseGradient ψ ζ μ*c := by
  rw [←anchoredBlock_free ψ ζ _ (root_profile_tree ψ ζ hζ A c),
    anchoredBlock_add,anchoredBlock_gradient,rootPotential_zero]

def scalarAmplitude {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (φ : Corner → ℂ)
    (x : Site 4 (doubleIndex n)) : ℂ := ψ (lowerSite x)*φ (parity x)

lemma gradient_amplitude {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (φ : Corner → ℂ) :
    MaxwellAveragedBackground.gradient ζ (scalarAmplitude ψ φ)=amplitude ψ (cellGradient ψ ζ φ) := by
  funext l
  have hs:=amplitude_shift ψ (fun ε _=>φ ε) l.1 l.2 0
  change scalarAmplitude ψ φ (l.1+step l.2)=
    ψ (lowerSite l.1)*wrap ψ (parity l.1) l.2*φ (SU2WilsonAveragedFourier.flip (parity l.1) l.2) at hs
  change ζ l.2*scalarAmplitude ψ φ (l.1+step l.2)-scalarAmplitude ψ φ l.1=_
  rw [hs]
  simp only [scalarAmplitude,amplitude,cellGradient]
  ring

lemma cellCurl_gradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (φ : Corner → ℂ) (ε : Corner) (μ ν : Fin 4) :
    cellCurl ψ ζ (cellGradient ψ ζ φ) ε μ ν=0 := by
  have hg:=MaxwellAveragedBackground.curlAt_add_gradient ζ (0 : StrongCouplingCrossing.Link 4 (doubleIndex n) → ℂ)
    (scalarAmplitude ψ φ) (MaxwellAveragedBlock.cellPoint (0 : Site 4 n) ε) μ ν
  simp only [zero_add,MaxwellAveragedBackground.curlAt,Pi.zero_apply,mul_zero,zero_add,sub_zero] at hg
  have hz : MaxwellAveragedBackground.curlAt ζ
      (MaxwellAveragedBackground.gradient ζ (scalarAmplitude ψ φ))
      (MaxwellAveragedBlock.cellPoint (0 : Site 4 n) ε) μ ν=0 := hg
  rw [gradient_amplitude,curl_amplitude,lowerSite_cellPoint,AddChar.map_zero_eq_one,one_mul,
    parity_cellPoint] at hz
  exact hz

lemma cellCurl_add {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (A B : Corner → Fin 4 → ℂ) (ε : Corner) (μ ν : Fin 4) :
    cellCurl ψ ζ (A+B) ε μ ν=cellCurl ψ ζ A ε μ ν+cellCurl ψ ζ B ε μ ν := by
  simp only [cellCurl,Pi.add_apply]
  ring

lemma root_profile_curl {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (A : Corner → Fin 4 → ℂ) (c : ℂ) (ε : Corner) (μ ν : Fin 4) :
    cellCurl ψ ζ (A+cellGradient ψ ζ (rootPotential ζ A c)) ε μ ν=cellCurl ψ ζ A ε μ ν := by
  rw [cellCurl_add,cellCurl_gradient,add_zero]

lemma freeProfile_restrict (A : Corner → Fin 4 → ℂ)
    (hA : ∀ε μ,IsCellTree (ε,μ) → A ε μ=0) :
    freeProfile (fun e=>A e.val.1 e.val.2)=A := by
  funext ε μ
  unfold freeProfile
  split_ifs with ht
  · exact (hA ε μ ht).symm
  · rfl

/-- Every full charged Bloch profile has an actual 49-coordinate rooted representative.
The scalar parameter is the retained coarse gauge value, not a discarded mode. -/
theorem exists_rooted_profile {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (A : Corner → Fin 4 → ℂ) (c : ℂ) :
    ∃z : FreeCell → ℂ,
      (∀ε μ ν,cellCurl ψ ζ (freeProfile z) ε μ ν=cellCurl ψ ζ A ε μ ν) ∧
      (∀μ,cellBlock ψ ζ (freeProfile z) μ=anchoredBlock ψ ζ A μ+coarseGradient ψ ζ μ*c) := by
  let B:=A+cellGradient ψ ζ (rootPotential ζ A c)
  have ht:=root_profile_tree ψ ζ hζ A c
  refine ⟨fun e=>B e.val.1 e.val.2,?_,?_⟩
  · rw [freeProfile_restrict B ht]
    exact root_profile_curl ψ ζ A c
  · rw [freeProfile_restrict B ht]
    exact root_profile_block ψ ζ hζ A c

/-! Exact rooted gauge-coordinate Jacobian. -/
def cornerCode (ε : Corner) : ℕ:=∑μ : Fin 4,2^μ.val*(ε μ).val

lemma cornerCode_injective : Function.Injective cornerCode := by decide

abbrev NonzeroCorner := {ε : Corner // ε≠0}

def nonzeroCornerOrder : LinearOrder NonzeroCorner :=
  LinearOrder.lift' (fun ε=>cornerCode ε.val) (cornerCode_injective.comp Subtype.val_injective)

def topDirection (ε : Corner) : Fin 4 := if ε 3=1 then 3 else if ε 2=1 then 2 else if ε 1=1 then 1 else 0

def parentCorner (ε : Corner) : Corner := Function.update ε (topDirection ε) 0

def incomingEdge (ε : NonzeroCorner) : Corner × Fin 4 := (parentCorner ε.val,topDirection ε.val)

lemma parent_code (ε : NonzeroCorner) : cornerCode (parentCorner ε.val)<cornerCode ε.val := by
  exact (show ∀ε : Corner,ε≠0 → cornerCode (parentCorner ε)<cornerCode ε by decide) ε.val ε.property

lemma parent_ne_self (ε : NonzeroCorner) : parentCorner ε.val≠ε.val := by
  intro h
  exact (parent_code ε).ne (congrArg cornerCode h)

lemma incomingEdge_tree (ε : NonzeroCorner) : IsCellTree (incomingEdge ε) := by
  exact (show ∀ε : Corner,ε≠0 → IsCellTree (parentCorner ε,topDirection ε) by decide) ε.val ε.property

lemma incomingEdge_child (ε : NonzeroCorner) :
    SU2WilsonAveragedFourier.flip (incomingEdge ε).1 (incomingEdge ε).2=ε.val := by
  exact (show ∀ε : Corner,ε≠0 →
    SU2WilsonAveragedFourier.flip (parentCorner ε) (topDirection ε)=ε by decide) ε.val ε.property

lemma incomingEdge_inverse (ε : Corner) (μ : Fin 4) (ht : IsCellTree (ε,μ)) :
    (parentCorner (SU2WilsonAveragedFourier.flip ε μ),
      topDirection (SU2WilsonAveragedFourier.flip ε μ))=(ε,μ) := by
  exact (show ∀ε : Corner,∀μ : Fin 4,IsCellTree (ε,μ) →
    (parentCorner (SU2WilsonAveragedFourier.flip ε μ),
      topDirection (SU2WilsonAveragedFourier.flip ε μ))=(ε,μ) by decide) ε μ ht

def gaugeMatrix (ζ : Fin 4 → ℂ) : Matrix NonzeroCorner NonzeroCorner ℂ := fun i j=>
  (if j=i then ζ (topDirection i.val) else 0)-(if j.val=parentCorner i.val then 1 else 0)

lemma gaugeMatrix_lower (ζ : Fin 4 → ℂ) :
    @Matrix.IsLowerTriangular NonzeroCorner ℂ _ nonzeroCornerOrder.toLT (gaugeMatrix ζ) := by
  intro i j hij
  change cornerCode i.val<cornerCode j.val at hij
  have hji : j≠i:=by intro h;subst j;exact hij.false
  have hp : j.val≠parentCorner i.val := by
    intro h
    have hh:=parent_code i
    rw [←h] at hh
    exact (hij.trans hh).false
  simp only [gaugeMatrix,hji,hp,ite_false,sub_self]

lemma gaugeMatrix_diag (ζ : Fin 4 → ℂ) (i : NonzeroCorner) : gaugeMatrix ζ i i=ζ (topDirection i.val) := by
  simp only [gaugeMatrix,ite_true,Ne.symm (parent_ne_self i),ite_false,sub_zero]

lemma det_gaugeMatrix (ζ : Fin 4 → ℂ) : (gaugeMatrix ζ).det=∏i : NonzeroCorner,ζ (topDirection i.val) := by
  letI : LinearOrder NonzeroCorner:=nonzeroCornerOrder
  rw [Matrix.det_of_isLowerTriangular _ (gaugeMatrix_lower ζ)]
  simp only [gaugeMatrix_diag]

lemma norm_det_gaugeMatrix (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1) : ‖(gaugeMatrix ζ).det‖=1 := by
  rw [det_gaugeMatrix,norm_prod]
  simp only [hζ,prod_const_one]

def extendGauge (v : NonzeroCorner → ℂ) (ε : Corner) : ℂ :=
  if h : ε=0 then 0 else v ⟨ε,h⟩

lemma extendGauge_zero (v : NonzeroCorner → ℂ) : extendGauge v 0=0 := by
  simp only [extendGauge,dite_eq_left]

lemma extendGauge_nonzero (v : NonzeroCorner → ℂ) (ε : NonzeroCorner) : extendGauge v ε.val=v ε := by
  simp only [extendGauge,dite_eq_right ε.property]

lemma gaugeMatrix_mulVec (ζ : Fin 4 → ℂ) (v : NonzeroCorner → ℂ) (i : NonzeroCorner) :
    (gaugeMatrix ζ *ᵥ v) i=ζ (topDirection i.val)*v i-extendGauge v (parentCorner i.val) := by
  simp only [Matrix.mulVec,dotProduct,gaugeMatrix,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true]
  congr 1
  by_cases hp : parentCorner i.val=0
  · have hz (j : NonzeroCorner) : j.val≠parentCorner i.val := by rw [hp];exact j.property
    rw [hp,extendGauge_zero]
    apply sum_eq_zero
    intro j _
    exact ite_eq_right j.property
  · let p : NonzeroCorner:=⟨parentCorner i.val,hp⟩
    have hh (j : NonzeroCorner) : j.val=parentCorner i.val ↔ j=p := by
      change j.val=p.val ↔ j=p
      exact Subtype.ext_iff.symm
    simp only [hh,sum_ite_eq',mem_univ,ite_true]
    exact (extendGauge_nonzero v p).symm

lemma gaugeMatrix_is_actual_gradient {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (v : NonzeroCorner → ℂ) (i : NonzeroCorner) :
    (gaugeMatrix ζ *ᵥ v) i=cellGradient ψ ζ (extendGauge v) (incomingEdge i).1 (incomingEdge i).2 := by
  rw [gaugeMatrix_mulVec,cellGradient,incomingEdge_child,extendGauge_nonzero]
  have ht:=(incomingEdge_tree i).1
  have hw : wrap ψ (incomingEdge i).1 (incomingEdge i).2=1 := by
    simp only [wrap,ht,Fin.zero_ne_one,ite_false]
  rw [hw,mul_one]
  rfl

lemma root_cost_zero_parent {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (α : ℝ) (A : Corner → Fin 4 → ℂ) :
    ∃z : FreeCell → ℂ,
      cellAction ψ ζ α z=(1/2:ℝ)*(cellEnergy ψ ζ A+
        α*∑μ : Fin 4,‖anchoredBlock ψ ζ A μ‖^2) := by
  obtain ⟨z,hcurl,hblock⟩:=exists_rooted_profile ψ ζ hζ A 0
  refine ⟨z,?_⟩
  unfold cellAction
  simp only [hblock,mul_zero,add_zero]
  have he : cellEnergy ψ ζ (freeProfile z) = cellEnergy ψ ζ A := by
    unfold cellEnergy
    apply sum_congr rfl
    intro ε _
    apply sum_congr rfl
    intro p _
    rw [hcurl]
  rw [he]

abbrev TreeCell := {e : Corner × Fin 4 // IsCellTree e}

lemma tree_child_ne_zero (e : TreeCell) : SU2WilsonAveragedFourier.flip e.val.1 e.val.2≠0 := by
  exact (show ∀ε : Corner,∀μ : Fin 4,IsCellTree (ε,μ) →
    SU2WilsonAveragedFourier.flip ε μ≠0 by decide) e.val.1 e.val.2 e.property

def treeCellEquiv : NonzeroCorner ≃ TreeCell where
  toFun ε:=⟨incomingEdge ε,incomingEdge_tree ε⟩
  invFun e:=⟨SU2WilsonAveragedFourier.flip e.val.1 e.val.2,tree_child_ne_zero e⟩
  left_inv ε:=Subtype.ext (incomingEdge_child ε)
  right_inv e:=Subtype.ext (incomingEdge_inverse e.val.1 e.val.2 e.property)

def cellEdgeEquiv : FreeCell ⊕ NonzeroCorner ≃ Corner × Fin 4 :=
  ((Equiv.refl FreeCell).sumCongr treeCellEquiv).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl IsCellTree))

lemma cellEdgeEquiv_free (e : FreeCell) : cellEdgeEquiv (.inl e)=e.val:=rfl
lemma cellEdgeEquiv_tree (e : NonzeroCorner) : cellEdgeEquiv (.inr e)=incomingEdge e:=rfl

lemma extendGauge_basis_sum (v : NonzeroCorner → ℂ) (ε : Corner) :
    (∑j : NonzeroCorner,extendGauge (Pi.single j (1:ℂ)) ε*v j)=extendGauge v ε := by
  by_cases hε : ε=0
  · simp only [hε,extendGauge_zero,zero_mul,sum_const_zero]
  · let e : NonzeroCorner:=⟨ε,hε⟩
    change (∑j : NonzeroCorner,extendGauge (Pi.single j (1:ℂ)) e.val*v j)=extendGauge v e.val
    simp only [extendGauge_nonzero,Pi.single_apply,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true]

def freeGaugeMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix FreeCell NonzeroCorner ℂ := fun e j=>
  cellGradient ψ ζ (extendGauge (Pi.single j (1:ℂ))) e.val.1 e.val.2

lemma freeGaugeMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (v : NonzeroCorner → ℂ) (e : FreeCell) :
    (freeGaugeMatrix ψ ζ *ᵥ v) e=cellGradient ψ ζ (extendGauge v) e.val.1 e.val.2 := by
  simp only [Matrix.mulVec,dotProduct,freeGaugeMatrix,cellGradient,sub_mul,sum_sub_distrib,←mul_assoc]
  simp_rw [mul_assoc (ζ e.val.2*wrap ψ e.val.1 e.val.2)]
  rw [←mul_sum,extendGauge_basis_sum,extendGauge_basis_sum]

def coordinateMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix (FreeCell ⊕ NonzeroCorner) (FreeCell ⊕ NonzeroCorner) ℂ :=
  Matrix.fromBlocks 1 (freeGaugeMatrix ψ ζ) 0 (gaugeMatrix ζ)

/-- This determinant is that of the actual charged free-plus-rooted-gauge
coordinate map, with edges reindexed by the explicit cell equivalence. -/
lemma norm_det_coordinateMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) : ‖(coordinateMatrix ψ ζ).det‖=1 := by
  rw [coordinateMatrix,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,norm_det_gaugeMatrix ζ hζ]

lemma coordinateMatrix_mulVec_actual {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (z : FreeCell → ℂ) (v : NonzeroCorner → ℂ) (e : FreeCell ⊕ NonzeroCorner) :
    (coordinateMatrix ψ ζ *ᵥ Sum.elim z v) e=
      (freeProfile z+cellGradient ψ ζ (extendGauge v)) (cellEdgeEquiv e).1 (cellEdgeEquiv e).2 := by
  rw [coordinateMatrix,Matrix.fromBlocks_mulVec]
  cases e with
  | inl e=>
    change ((1 : Matrix FreeCell FreeCell ℂ) *ᵥ z+freeGaugeMatrix ψ ζ *ᵥ v) e=_
    rw [Matrix.one_mulVec,Pi.add_apply,freeGaugeMatrix_mulVec,cellEdgeEquiv_free]
    simp only [Pi.add_apply,freeProfile,dite_eq_right e.property]
  | inr e=>
    change ((0 : Matrix NonzeroCorner FreeCell ℂ) *ᵥ z+gaugeMatrix ζ *ᵥ v) e=_
    rw [Matrix.zero_mulVec,zero_add,gaugeMatrix_is_actual_gradient ψ ζ v e,cellEdgeEquiv_tree]
    change _=freeProfile z (incomingEdge e).1 (incomingEdge e).2+
      cellGradient ψ ζ (extendGauge v) (incomingEdge e).1 (incomingEdge e).2
    dsimp only [incomingEdge]
    rw [SU2WilsonAveragedFourier.freeProfile_tree z _ _ (incomingEdge_tree e),zero_add]

open MeasureTheory

lemma real_det_coordinateMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) :
    ((Matrix.toLin' (coordinateMatrix ψ ζ)).restrictScalars ℝ).det=1 := by
  rw [Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.real_det_complex,
    Complex.normSq_eq_norm_sq,norm_det_coordinateMatrix ψ ζ hζ,one_pow]

/-- Exact product-Lebesgue preservation of the actual free-plus-gauge map.
There is no omitted Faddeev--Popov factor for this local coordinate change. -/
theorem coordinateMatrix_measurePreserving {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) :
    MeasurePreserving (fun x : FreeCell ⊕ NonzeroCorner → ℂ=>coordinateMatrix ψ ζ *ᵥ x)
      volume volume := by
  let f:=((Matrix.toLin' (coordinateMatrix ψ ζ)).restrictScalars ℝ)
  have hd : f.det=1:=real_det_coordinateMatrix ψ ζ hζ
  have hc : Continuous f:=f.continuous_of_finiteDimensional
  refine ⟨hc.measurable,?_⟩
  have hm:=Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (FreeCell ⊕ NonzeroCorner → ℂ)) (f:=f) (by rw [hd];norm_num)
  have hf : (f : (FreeCell ⊕ NonzeroCorner → ℂ) → (FreeCell ⊕ NonzeroCorner → ℂ))=
      (fun x=>coordinateMatrix ψ ζ *ᵥ x) := by
    funext x
    exact Matrix.toLin'_apply _ x
  rw [hf] at hm
  simpa only [hd,inv_one,abs_one,ENNReal.ofReal_one,one_smul] using hm

/-! Bare Maxwell propagator on the complete four-component physical sector. -/
def modeGradient {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ :=
  ζ μ*ψ (step μ)-1

def modeLaplacian {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) : ℂ :=
  ∑μ : Fin 4,star (modeGradient ζ ψ μ)*modeGradient ζ ψ μ

lemma sum_plane_complex (f : Plane 4 → ℂ) :
    ∑p,f p=f ⟨(0,1),by decide⟩+f ⟨(0,2),by decide⟩+f ⟨(0,3),by decide⟩+
      f ⟨(1,2),by decide⟩+f ⟨(1,3),by decide⟩+f ⟨(2,3),by decide⟩ := by
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.add_re] using WilsonMaxwellBlock.PathBlock.sum_plane_four (fun p=>(f p).re)
  · simpa only [Complex.im_sum,Complex.add_im] using WilsonMaxwellBlock.PathBlock.sum_plane_four (fun p=>(f p).im)

lemma planeSymbol_apply {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ)
    (p : Plane 4) (μ : Fin 4) :
    planeSymbol ζ ψ p μ=
      (if p.1.2=μ then modeGradient ζ ψ p.1.1 else 0)-
      (if p.1.1=μ then modeGradient ζ ψ p.1.2 else 0) := by
  simp only [planeSymbol,LinearMap.toMatrix'_apply,planeSymbolL,LinearMap.pi_apply,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp_all only [modeGradient,mul_one,mul_zero] <;> ring

/-- The actual bare four-component Maxwell symbol, including its gauge kernel. -/
lemma maxwellSymbol_hodge {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    maxwellSymbol ζ ψ=modeLaplacian ζ ψ • 1-
      Matrix.vecMulVec (modeGradient ζ ψ) (star (modeGradient ζ ψ)) := by
  ext i j
  simp only [maxwellSymbol,Matrix.mul_apply,Matrix.conjTranspose_apply,planeSymbol_apply]
  rw [sum_plane_complex]
  fin_cases i <;> fin_cases j <;>
    simp [modeLaplacian,Fin.sum_univ_four,Matrix.one_apply,Matrix.vecMulVec_apply,
      Pi.star_apply,star_sub,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

lemma modeLaplacian_eq_normSum {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    modeLaplacian ζ ψ=((∑μ : Fin 4,‖modeGradient ζ ψ μ‖^2 : ℝ):ℂ) :=
  (Mettapedia.ProbabilityTheory.GaussianQuadraticElimination.normSum_eq_dot (modeGradient ζ ψ)).symm

lemma maxwellSymbol_gradient_zero {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    maxwellSymbol ζ ψ *ᵥ modeGradient ζ ψ=0 := by
  rw [maxwellSymbol_hodge,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec]
  funext μ
  change modeLaplacian ζ ψ*modeGradient ζ ψ μ-modeGradient ζ ψ μ*modeLaplacian ζ ψ=0
  ring

lemma cellMean_rootPotential (ζ : Fin 4 → ℂ) (hζ : ∀μ,ζ μ≠0)
    (A : Corner → Fin 4 → ℂ) (c : ℂ) :
    cellMean ζ (rootPotential ζ A c)=c-connectorMean ζ A := by
  unfold cellMean rootPotential
  have he (ε : Corner) : cellPhase ζ ε*((c-pathPotential ζ A ε)/cellPhase ζ ε)=c-pathPotential ζ A ε := by
    field_simp [cellPhase_ne_zero ζ hζ ε]
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card Corner:ℂ)=16:=by norm_num [Corner,Cell.Corner,Fintype.card_fun]
  rw [hc]
  unfold connectorMean
  ring

lemma pathPotential_zeroField (ζ : Fin 4 → ℂ) (ε : Corner) :
    pathPotential ζ 0 ε=0 := by simp only [pathPotential,Pi.zero_apply,mul_zero,ite_self,sum_const_zero]

lemma connectorMean_zeroField (ζ : Fin 4 → ℂ) : connectorMean ζ 0=0 := by
  simp only [connectorMean,pathPotential_zeroField,sum_const_zero,mul_zero]

def parallelGauge (ζ : Fin 4 → ℂ) : Corner → ℂ := rootPotential ζ 0 1

def gaugeProfile {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) : FreeCell → ℂ :=
  fun e=>cellGradient ψ ζ (parallelGauge ζ) e.val.1 e.val.2

lemma freeProfile_gaugeProfile {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) : freeProfile (gaugeProfile ψ ζ)=cellGradient ψ ζ (parallelGauge ζ) := by
  apply freeProfile_restrict
  intro ε μ ht
  have h:=root_profile_tree ψ ζ hζ 0 1 ε μ ht
  simpa only [zero_add,parallelGauge] using h

lemma cellBlockMatrix_gauge {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) : cellBlockMatrix ψ ζ *ᵥ gaugeProfile ψ ζ=coarseGradient ψ ζ := by
  rw [cellBlockMatrix_mulVec]
  funext μ
  rw [cellBlockL_apply,freeProfile_gaugeProfile ψ ζ hζ,cellBlock_gradient]
  simp only [parallelGauge,cellMean_rootPotential ζ hζ,connectorMean_zeroField,sub_zero,mul_one]

lemma cellCurlMatrix_gauge {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) : cellCurlMatrix ψ ζ *ᵥ gaugeProfile ψ ζ=0 := by
  rw [cellCurlMatrix_mulVec]
  funext p
  rw [cellCurlL_apply,freeProfile_gaugeProfile ψ ζ hζ,cellCurl_gradient]
  rfl

lemma cellConditional_gauge {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (α : ℝ) :
    cellConditional ψ α ζ (maxwellSymbol ζ) *ᵥ gaugeProfile ψ ζ=
      (α:ℂ) • ((cellBlockMatrix ψ ζ).conjTranspose *ᵥ coarseGradient ψ ζ) := by
  rw [cellConditional,aliasMatrix_maxwell,Matrix.add_mulVec,←Matrix.mulVec_mulVec,
    cellCurlMatrix_gauge ψ ζ hζ,Matrix.mulVec_zero,zero_add,Matrix.smul_mulVec,
    ←Matrix.mulVec_mulVec,cellBlockMatrix_gauge ψ ζ hζ]

/-- The exact generated symbol retains the coarse gauge zero mode. -/
theorem generatedSymbol_gradient_zero {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (α : ℝ)
    (hH : IsUnit (cellConditional ψ α ζ (maxwellSymbol ζ))) :
    generatedSymbol α ζ (maxwellSymbol ζ) ψ *ᵥ coarseGradient ψ ζ=0 := by
  let H:=cellConditional ψ α ζ (maxwellSymbol ζ)
  let Q:=cellBlockMatrix ψ ζ
  let d:=coarseGradient ψ ζ
  have he : H⁻¹ *ᵥ ((α:ℂ) • (Q.conjTranspose *ᵥ d))=gaugeProfile ψ ζ := by
    rw [←cellConditional_gauge ψ ζ hζ α,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH),Matrix.one_mulVec]
  have hd : (α:ℂ) • (Q *ᵥ (H⁻¹ *ᵥ (Q.conjTranspose *ᵥ d)))=d := by
    rw [←Matrix.mulVec_smul,←Matrix.mulVec_smul,he]
    exact cellBlockMatrix_gauge ψ ζ hζ
  change ((α:ℂ) • 1-(α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose)) *ᵥ d=0
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  funext μ
  have hh:=congrFun hd μ
  change (α:ℂ)*(Q *ᵥ (H⁻¹ *ᵥ (Q.conjTranspose *ᵥ d))) μ=d μ at hh
  change (α:ℂ)*d μ-(α:ℂ)^2*(Q *ᵥ (H⁻¹ *ᵥ (Q.conjTranspose *ᵥ d))) μ=0
  rw [←hh]
  ring

lemma cellGradient_add {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (φ χ : Corner → ℂ) :
    cellGradient ψ ζ (φ+χ)=cellGradient ψ ζ φ+cellGradient ψ ζ χ := by
  funext ε μ
  simp only [cellGradient,Pi.add_apply]
  ring

lemma cellGradient_smul {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (c : ℂ) (φ : Corner → ℂ) :
    cellGradient ψ ζ (c • φ)=c • cellGradient ψ ζ φ := by
  funext ε μ
  simp only [cellGradient,Pi.smul_apply,smul_eq_mul]
  ring

lemma cellMean_add (ζ : Fin 4 → ℂ) (φ χ : Corner → ℂ) :
    cellMean ζ (φ+χ)=cellMean ζ φ+cellMean ζ χ := by
  simp only [cellMean,Pi.add_apply,mul_add,sum_add_distrib,mul_add]

lemma cellMean_smul (ζ : Fin 4 → ℂ) (c : ℂ) (φ : Corner → ℂ) :
    cellMean ζ (c • φ)=c*cellMean ζ φ := by
  simp only [cellMean,Pi.smul_apply,smul_eq_mul,mul_left_comm (b:=c)]
  rw [←mul_sum]
  ring

lemma parallelGauge_mean (ζ : Fin 4 → ℂ) (hζ : ∀μ,ζ μ≠0) : cellMean ζ (parallelGauge ζ)=1 := by
  rw [parallelGauge,cellMean_rootPotential ζ hζ,connectorMean_zeroField,sub_zero]

lemma parallelGauge_tree {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (ε : Corner) (μ : Fin 4) (ht : IsCellTree (ε,μ)) :
    cellGradient ψ ζ (parallelGauge ζ) ε μ=0 := by
  have h:=root_profile_tree ψ ζ hζ 0 1 ε μ ht
  simpa only [zero_add,parallelGauge] using h

def meanGaugeRow (ζ : Fin 4 → ℂ) : Matrix Unit NonzeroCorner ℂ:=fun _ j=>
  -cellMean ζ (extendGauge (Pi.single j (1:ℂ)))

lemma meanGaugeRow_mulVec (ζ : Fin 4 → ℂ) (v : NonzeroCorner → ℂ) :
    (meanGaugeRow ζ *ᵥ v) () = -cellMean ζ (extendGauge v) := by
  simp only [Matrix.mulVec,dotProduct,meanGaugeRow,neg_mul,sum_neg_distrib]
  refine congrArg (fun x : ℂ => -x) ?_
  calc
    _=(1/16:ℂ)*∑ε : Corner,cellPhase ζ ε*(∑j : NonzeroCorner,extendGauge (Pi.single j (1:ℂ)) ε*v j) := by
      simp only [cellMean,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro ε _
      apply sum_congr rfl
      intro j _
      ring
    _=_:=by simp_rw [extendGauge_basis_sum];rfl

abbrev FullGaugeIndex := NonzeroCorner ⊕ Unit
abbrev JointIndex := FreeCell ⊕ FullGaugeIndex

def fullGaugeMatrix (ζ : Fin 4 → ℂ) : Matrix FullGaugeIndex FullGaugeIndex ℂ :=
  Matrix.fromBlocks (gaugeMatrix ζ) 0 (meanGaugeRow ζ) (-1)

lemma norm_det_fullGaugeMatrix (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1) : ‖(fullGaugeMatrix ζ).det‖=1 := by
  rw [fullGaugeMatrix,Matrix.det_fromBlocks_zero₁₂,norm_mul,norm_det_gaugeMatrix ζ hζ,one_mul]
  simp

def fullFreeGaugeMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix FreeCell FullGaugeIndex ℂ :=
  Matrix.fromCols (freeGaugeMatrix ψ ζ)
    (fun e _=>cellGradient ψ ζ (parallelGauge ζ) e.val.1 e.val.2)

def jointCoordinateMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) : Matrix JointIndex JointIndex ℂ :=
  Matrix.fromBlocks 1 (fullFreeGaugeMatrix ψ ζ) 0 (fullGaugeMatrix ζ)

lemma norm_det_jointCoordinateMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) : ‖(jointCoordinateMatrix ψ ζ).det‖=1 := by
  rw [jointCoordinateMatrix,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,norm_det_fullGaugeMatrix ζ hζ]

def jointFineEquiv : JointIndex ≃ (Corner × Fin 4) ⊕ Unit :=
  (Equiv.sumAssoc FreeCell NonzeroCorner Unit).symm.trans
    (cellEdgeEquiv.sumCongr (Equiv.refl Unit))

def fullGaugePotential (ζ : Fin 4 → ℂ) (v : NonzeroCorner → ℂ) (c : ℂ) : Corner → ℂ :=
  extendGauge v+c • parallelGauge ζ

/-- The raw full average and the remaining coarse gauge scalar give exactly
one actual anchored free-coordinate block. -/
lemma raw_average_compensated {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (z : FreeCell → ℂ) (φ : Corner → ℂ) (μ : Fin 4) :
    cellBlock ψ ζ (freeProfile z+cellGradient ψ ζ φ) μ+
      coarseGradient ψ ζ μ*(-cellMean ζ φ)=cellBlock ψ ζ (freeProfile z) μ := by
  rw [cellBlock_add,cellBlock_gradient]
  ring

lemma fullFreeGaugeMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (v : NonzeroCorner → ℂ) (c : ℂ) (e : FreeCell) :
    (fullFreeGaugeMatrix ψ ζ *ᵥ Sum.elim v (fun _ : Unit=>c)) e=
      cellGradient ψ ζ (fullGaugePotential ζ v c) e.val.1 e.val.2 := by
  rw [fullFreeGaugeMatrix,Matrix.fromCols_mulVec_sumElim]
  change (freeGaugeMatrix ψ ζ *ᵥ v) e+
    (∑_ : Unit,cellGradient ψ ζ (parallelGauge ζ) e.val.1 e.val.2*c)=_
  rw [freeGaugeMatrix_mulVec]
  simp only [Finset.univ_unique,Finset.sum_singleton]
  rw [fullGaugePotential,cellGradient_add,cellGradient_smul]
  change _=_+c*cellGradient ψ ζ (parallelGauge ζ) e.val.1 e.val.2
  ring

lemma fullGaugeMatrix_mulVec_tree {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (v : NonzeroCorner → ℂ) (c : ℂ) (i : NonzeroCorner) :
    (fullGaugeMatrix ζ *ᵥ Sum.elim v (fun _ : Unit=>c)) (.inl i)=
      cellGradient ψ ζ (fullGaugePotential ζ v c) (incomingEdge i).1 (incomingEdge i).2 := by
  rw [fullGaugeMatrix,Matrix.fromBlocks_mulVec]
  change (gaugeMatrix ζ *ᵥ v) i+(∑_ : Unit,(0:ℂ)*c)=_
  simp only [mul_zero,zero_mul,sum_const_zero,add_zero]
  rw [gaugeMatrix_is_actual_gradient ψ ζ v i,fullGaugePotential,cellGradient_add,cellGradient_smul]
  change _=_+c*cellGradient ψ ζ (parallelGauge ζ) (incomingEdge i).1 (incomingEdge i).2
  dsimp only [incomingEdge]
  rw [parallelGauge_tree ψ ζ hζ _ _ (incomingEdge_tree i),mul_zero,add_zero]

lemma fullGaugeMatrix_mulVec_scalar (ζ : Fin 4 → ℂ) (hζ : ∀μ,ζ μ≠0)
    (v : NonzeroCorner → ℂ) (c : ℂ) :
    (fullGaugeMatrix ζ *ᵥ Sum.elim v (fun _ : Unit=>c)) (.inr ())=
      -cellMean ζ (fullGaugePotential ζ v c) := by
  rw [fullGaugeMatrix,Matrix.fromBlocks_mulVec]
  change (meanGaugeRow ζ *ᵥ v) ()+((-1 : Matrix Unit Unit ℂ) *ᵥ (fun _ : Unit=>c)) ()=_
  rw [meanGaugeRow_mulVec,Matrix.neg_mulVec,Matrix.one_mulVec]
  rw [fullGaugePotential,cellMean_add,cellMean_smul,parallelGauge_mean ζ hζ,mul_one]
  change -cellMean ζ (extendGauge v)+(-c)=-(cellMean ζ (extendGauge v)+c)
  ring

lemma jointCoordinateMatrix_mulVec_actual {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (z : FreeCell → ℂ) (v : NonzeroCorner → ℂ) (c : ℂ) (e : JointIndex) :
    (jointCoordinateMatrix ψ ζ *ᵥ Sum.elim z (Sum.elim v (fun _ : Unit=>c))) e=
      Sum.elim (fun l : Corner × Fin 4=>
        (freeProfile z+cellGradient ψ ζ (fullGaugePotential ζ v c)) l.1 l.2)
        (fun _ : Unit=>-cellMean ζ (fullGaugePotential ζ v c)) (jointFineEquiv e) := by
  rw [jointCoordinateMatrix,Matrix.fromBlocks_mulVec]
  cases e with
  | inl e=>
    change ((1 : Matrix FreeCell FreeCell ℂ) *ᵥ z) e+
      (fullFreeGaugeMatrix ψ ζ *ᵥ Sum.elim v (fun _ : Unit=>c)) e=_
    rw [Matrix.one_mulVec,fullFreeGaugeMatrix_mulVec]
    change _=(freeProfile z+cellGradient ψ ζ (fullGaugePotential ζ v c)) e.val.1 e.val.2
    simp only [Pi.add_apply,freeProfile,dite_eq_right e.property]
  | inr e=>cases e with
    | inl i=>
      change ((0 : Matrix FullGaugeIndex FreeCell ℂ) *ᵥ z) (.inl i)+
        (fullGaugeMatrix ζ *ᵥ Sum.elim v (fun _ : Unit=>c)) (.inl i)=_
      rw [Matrix.zero_mulVec,Pi.zero_apply,zero_add,fullGaugeMatrix_mulVec_tree ψ ζ hζ v c i]
      change _=freeProfile z (incomingEdge i).1 (incomingEdge i).2+
        cellGradient ψ ζ (fullGaugePotential ζ v c) (incomingEdge i).1 (incomingEdge i).2
      dsimp only [incomingEdge]
      rw [SU2WilsonAveragedFourier.freeProfile_tree z _ _ (incomingEdge_tree i),zero_add]
    | inr u=>
      cases u
      change ((0 : Matrix FullGaugeIndex FreeCell ℂ) *ᵥ z) (.inr ())+
        (fullGaugeMatrix ζ *ᵥ Sum.elim v (fun _ : Unit=>c)) (.inr ())=_
      rw [Matrix.zero_mulVec,Pi.zero_apply,zero_add,fullGaugeMatrix_mulVec_scalar ζ hζ v c]
      rfl

theorem wilson_generatedSymbol_gradient_zero {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (ψ : AddChar (Site 4 n) ℂ) :
    generatedSymbol α (fun μ=>(b 1 μ:ℂ)^2) (maxwellSymbol (fun μ=>(b 1 μ:ℂ)^2)) ψ *ᵥ
      coarseGradient ψ (fun μ=>(b 1 μ:ℂ)^2)=0 := by
  apply generatedSymbol_gradient_zero
  · intro μ
    apply pow_ne_zero
    have hn:‖(b 1 μ:ℂ)‖=1:=(b 1 μ).norm_coe
    exact norm_ne_zero_iff.mp (by rw [hn];norm_num)
  · rw [cellConditional_maxwell_eq_cellGram hα.le n ψ]
    exact (cellGram_posDef hα n b hb ψ).isUnit

def gaugeSiteEquiv : FullGaugeIndex ≃ Corner where
  toFun:=Sum.elim Subtype.val (fun _=>0)
  invFun ε:=if h : ε=0 then .inr () else .inl ⟨ε,h⟩
  left_inv e:=by
    cases e with
    | inl e=>simp only [Sum.elim_inl,dite_eq_right e.property]
    | inr u=>cases u;simp only [Sum.elim_inr,dite_eq_left]
  right_inv ε:=by
    dsimp only
    split_ifs with h
    · exact h.symm
    · rfl

def scalarCoordinateMatrix (ζ : Fin 4 → ℂ) : Matrix FullGaugeIndex FullGaugeIndex ℂ :=
  Matrix.fromBlocks 1 (fun (ε : NonzeroCorner) (_ : Unit)=>parallelGauge ζ ε.val) 0 1

lemma det_scalarCoordinateMatrix (ζ : Fin 4 → ℂ) : (scalarCoordinateMatrix ζ).det=1 := by
  rw [scalarCoordinateMatrix,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,one_mul]

lemma scalarCoordinateMatrix_mulVec_actual (ζ : Fin 4 → ℂ) (v : NonzeroCorner → ℂ) (c : ℂ)
    (e : FullGaugeIndex) :
    (scalarCoordinateMatrix ζ *ᵥ Sum.elim v (fun _ : Unit=>c)) e=
      fullGaugePotential ζ v c (gaugeSiteEquiv e) := by
  rw [scalarCoordinateMatrix,Matrix.fromBlocks_mulVec]
  cases e with
  | inl e=>
    change ((1 : Matrix NonzeroCorner NonzeroCorner ℂ) *ᵥ v) e+
      (∑_ : Unit,parallelGauge ζ e.val*c)=fullGaugePotential ζ v c e.val
    rw [Matrix.one_mulVec]
    simp only [Finset.univ_unique,Finset.sum_singleton,fullGaugePotential,Pi.add_apply,
      extendGauge_nonzero,Pi.smul_apply,smul_eq_mul]
    ring
  | inr u=>
    cases u
    change ((0 : Matrix Unit NonzeroCorner ℂ) *ᵥ v) ()+
      ((1 : Matrix Unit Unit ℂ) *ᵥ (fun _ : Unit=>c)) ()=fullGaugePotential ζ v c 0
    rw [Matrix.zero_mulVec,Matrix.one_mulVec]
    simp only [Pi.zero_apply,zero_add,fullGaugePotential,Pi.add_apply,extendGauge_zero,Pi.smul_apply,
      smul_eq_mul,parallelGauge,rootPotential_zero,mul_one]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaugeCoordinates
