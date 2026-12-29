import Mettapedia.Combinatorics.WitnessRigidity.PercentPartners

/-!
# Likelihood ratios when a shared endpoint forces two zeros
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}
variable {i j : I} {S T : Finset I}

def sharedAt (S T : Finset I) (i j : I) := i ∈ S ∩ T ∨ j ∈ S ∩ T

def zeroPrice (t : ℝ) (S T : Finset I) (i : I) := if i ∈ S ∩ T then 1-t else 1

theorem separate_mass (ht : 0 ≤ t) (hf : x i = true → x j ≠ true)
    (hd : ¬ sharedAt S T i j) :
    localMass t x i j (S ∪ T) = factor t x i j S T *
      (localMass t x i j S * localMass t x i j T) := by
  have he : Disjoint (S ∩ {i,j}) (T ∩ {i,j}) := by
    refine disjoint_left.mpr ?_
    intro k h k'
    obtain ⟨hl,hh⟩ := mem_inter.mp h
    have hu := mem_inter.mpr ⟨hl,(mem_inter.mp k').1⟩
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact hd (Or.inl hu)
    · exact hd (Or.inr hu)
  have hh : divided (S ∩ {i,j}) (T ∩ {i,j}) i j ↔ divided S T i j := by simp [divided]
  by_cases hu : divided S T i j <;>
    simpa [localMass,factor,hh,hu] using factor_paid ht x i j hf he

theorem overlap_mass (ht : 0 ≤ t) (hl : t < 1) (hi : x i = false) (hj : x j = false)
    (hd : sharedAt S T i j) :
    zeroPrice t S T i * zeroPrice t S T j * localMass t x i j (S ∪ T) ≤
      localMass t x i j S * localMass t x i j T := by
  have hn := sub_pos.mpr hl
  have hp : 0 < 1+t := by positivity
  have he : (1-t) * (1+t) ≤ 1 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left he hn.le
  unfold sharedAt at hd
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
    by_cases c : j ∈ S <;> by_cases d : j ∈ T <;>
    simp [zeroPrice,localMass,hi,hj,a,b,c,d,marginal] at hd ⊢ <;>
    field_simp <;> nlinarith

theorem edge_mass (ht : 0 ≤ t) (hl : t < 1) (hf : x i = true → x j ≠ true)
    (hg : sharedAt S T i j → x i = false ∧ x j = false) :
    zeroPrice t S T i * zeroPrice t S T j * localMass t x i j (S ∪ T) ≤
      (if divided S T i j ∧ (x i || x j) = true then 1+t else 1) *
        (localMass t x i j S * localMass t x i j T) := by
  by_cases hh : sharedAt S T i j
  · obtain ⟨hi,hj⟩ := hg hh
    rw [ite_eq_right (by simp [hi,hj]),one_mul]
    exact overlap_mass ht hl hi hj hh
  rw [zeroPrice,zeroPrice,ite_eq_right (fun hi => hh (Or.inl hi)),
    ite_eq_right (fun hj => hh (Or.inr hj)),one_mul,one_mul,separate_mass ht hf hh]
  have hp (U) : 0 ≤ localMass t x i j U := by
    have := sub_pos.mpr hl
    unfold localMass marginal
    split_ifs <;> positivity
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hp S) (hp T))
  by_cases h : divided S T i j <;> cases hv : (x i || x j) <;>
    simp [factor,h,hv,sq_nonneg]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
