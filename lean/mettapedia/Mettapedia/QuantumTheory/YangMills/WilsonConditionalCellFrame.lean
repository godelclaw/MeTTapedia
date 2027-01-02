/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedAlias
/-!
# Cell phases and the rooted reference seams

Removing the cell phase from the constant-background Maxwell curl and
sixteen-path average gives precisely the rooted reference seam factors.
The factors depend only on the squares of the fine phases, so square-root
branch choices do not change these rows. Unit phases preserve the curl
norm and the original one-half normalization of the cell action.
These are exact row identities, with no nonlinear remainder estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Finset Matrix
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellFrame
open StrongCouplingCrossing WilsonMaxwellBlock SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open MaxwellAveragedBackground

def seam (ζ : Fin 4→ℂ) (ε : Cell.Corner) (μ : Fin 4) : ℂ :=
  if ε μ=1 then (ζ μ)^2 else 1

lemma cellPhase_ne_zero (ζ : Fin 4→ℂ) (hζ : ∀μ,ζ μ≠0) (ε : Cell.Corner) :
    cellPhase ζ ε≠0 := Finset.prod_ne_zero_iff.mpr (fun μ _=>pow_ne_zero _ (hζ μ))

lemma cellPhase_flip_ratio (ζ : Fin 4→ℂ) (hζ : ∀μ,ζ μ≠0) (ε : Cell.Corner) (μ : Fin 4) :
    ζ μ*cellPhase ζ ε*(cellPhase ζ (flip ε μ))⁻¹=seam ζ ε μ := by
  let R : ℂ := ∏ν∈univ.erase μ,(ζ ν)^(ε ν).val
  have hR : R≠0 := Finset.prod_ne_zero_iff.mpr (fun ν _=>pow_ne_zero _ (hζ ν))
  have he : cellPhase ζ ε=(ζ μ)^(ε μ).val*R :=
    (Finset.mul_prod_erase univ (fun ν=>(ζ ν)^(ε ν).val) (mem_univ μ)).symm
  have hf : cellPhase ζ (flip ε μ)=(ζ μ)^((ε μ+1:Fin 2).val)*R := by
    rw [cellPhase,←Finset.mul_prod_erase univ _ (mem_univ μ)]
    simp only [SU2WilsonAveragedFourier.flip,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro ν hν
    rw [Function.update_of_ne (mem_erase.mp hν).1]
  rw [he,hf]
  generalize h : ε μ = e
  fin_cases e <;> simp [seam,h,hζ μ,hR,pow_two,mul_assoc]

/-- The seam coefficient is exactly the charged coefficient of the rooted reference lift. -/
def seamCurl (ζ : Fin 4→ℂ) (a : Cell.Corner→Fin 4→ℂ)
    (ε : Cell.Corner) (μ ν : Fin 4) : ℂ :=
  a ε μ+seam ζ ε μ*a (flip ε μ) ν-seam ζ ε ν*a (flip ε ν) μ-a ε ν

def seamAverage (ζ : Fin 4→ℂ) (a : Cell.Corner→Fin 4→ℂ) (μ : Fin 4) : ℂ :=
  (1/16:ℂ)*∑ε : Cell.Corner,(a ε μ+seam ζ ε μ*a (flip ε μ) μ)

def undoCellPhase (ζ : Fin 4→ℂ) (a : Cell.Corner→Fin 4→ℂ) : Cell.Corner→Fin 4→ℂ :=
  fun ε μ=>(cellPhase ζ ε)⁻¹*a ε μ

lemma cellCurl_undoCellPhase (ζ : Fin 4→ℂ) (hζ : ∀μ,ζ μ≠0)
    (a : Cell.Corner→Fin 4→ℂ) (ε : Cell.Corner) (μ ν : Fin 4) :
    cellPhase ζ ε*cellCurl (1 : AddChar (Site 4 0) ℂ) ζ (undoCellPhase ζ a) ε μ ν=
      seamCurl ζ a ε μ ν := by
  simp only [cellCurl,wrap,AddChar.one_apply,ite_self,mul_one,undoCellPhase,seamCurl]
  have h0 := cellPhase_ne_zero ζ hζ ε
  have hμ := cellPhase_flip_ratio ζ hζ ε μ
  have hν := cellPhase_flip_ratio ζ hζ ε ν
  linear_combination (norm := ring_nf)
    a ε μ*(mul_inv_cancel₀ h0) - a ε ν*(mul_inv_cancel₀ h0) +
    a (flip ε μ) ν*hμ - a (flip ε ν) μ*hν

lemma cellBlock_undoCellPhase (ζ : Fin 4→ℂ) (hζ : ∀μ,ζ μ≠0)
    (a : Cell.Corner→Fin 4→ℂ) (μ : Fin 4) :
    cellBlock (1 : AddChar (Site 4 0) ℂ) ζ (undoCellPhase ζ a) μ=seamAverage ζ a μ := by
  simp only [cellBlock,seamAverage]
  refine congrArg (fun z : ℂ => (1/16 : ℂ) * z) ?_
  apply sum_congr rfl
  intro ε _
  simp only [wrap,AddChar.one_apply,ite_self,mul_one,undoCellPhase]
  have h0 := cellPhase_ne_zero ζ hζ ε
  have hμ := cellPhase_flip_ratio ζ hζ ε μ
  linear_combination (norm := ring_nf)
    a ε μ*(mul_inv_cancel₀ h0)+a (flip ε μ) μ*hμ


lemma seam_eq_of_square (ζ ξ : Fin 4→ℂ) (h : ∀μ,(ζ μ)^2=(ξ μ)^2)
    (ε : Cell.Corner) (μ : Fin 4) : seam ζ ε μ=seam ξ ε μ := by
  simp only [seam,h]

lemma seamCurl_eq_of_square (ζ ξ : Fin 4→ℂ) (h : ∀μ,(ζ μ)^2=(ξ μ)^2)
    (a : Cell.Corner→Fin 4→ℂ) : seamCurl ζ a=seamCurl ξ a := by
  funext ε μ ν
  simp only [seamCurl,seam_eq_of_square ζ ξ h]

lemma seamAverage_eq_of_square (ζ ξ : Fin 4→ℂ) (h : ∀μ,(ζ μ)^2=(ξ μ)^2)
    (a : Cell.Corner→Fin 4→ℂ) : seamAverage ζ a=seamAverage ξ a := by
  funext μ
  simp only [seamAverage,seam_eq_of_square ζ ξ h]

lemma unit_ne_zero (ζ : Fin 4→ℂ) (hζ : ∀μ,‖ζ μ‖=1) (μ : Fin 4) : ζ μ≠0 := by
  exact norm_ne_zero_iff.mp (by rw [hζ μ];norm_num)

lemma cellCurl_undoCellPhase_norm (ζ : Fin 4→ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (a : Cell.Corner→Fin 4→ℂ) (ε : Cell.Corner) (μ ν : Fin 4) :
    ‖cellCurl (1 : AddChar (Site 4 0) ℂ) ζ (undoCellPhase ζ a) ε μ ν‖=
      ‖seamCurl ζ a ε μ ν‖ := by
  have hh := congrArg norm (cellCurl_undoCellPhase ζ (unit_ne_zero ζ hζ) a ε μ ν)
  simpa only [norm_mul,norm_cellPhase ζ hζ,one_mul] using hh

lemma freeProfile_undoCellPhase (ζ : Fin 4→ℂ) (a : FreeCell→ℂ) :
    freeProfile (fun e=>(cellPhase ζ e.val.1)⁻¹*a e)=undoCellPhase ζ (freeProfile a) := by
  funext ε μ
  by_cases h : IsCellTree (ε,μ) <;> simp [freeProfile,undoCellPhase,h]

lemma cellAction_undoCellPhase (ζ : Fin 4→ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (α : ℝ) (a : FreeCell→ℂ) :
    cellAction (1 : AddChar (Site 4 0) ℂ) ζ α (fun e=>(cellPhase ζ e.val.1)⁻¹*a e)=
      (1/2:ℝ)*((∑ε : Cell.Corner,∑p : Plane 4,‖seamCurl ζ (freeProfile a) ε p.1.1 p.1.2‖^2)+
        α*∑μ : Fin 4,‖seamAverage ζ (freeProfile a) μ‖^2) := by
  simp only [cellAction,cellEnergy,freeProfile_undoCellPhase,cellCurl_undoCellPhase_norm ζ hζ,
    cellBlock_undoCellPhase ζ (unit_ne_zero ζ hζ)]

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellFrame
