import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftWindow

/-!
# Conditioning on a finite observation, including uniqueness of the conditional laws
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {P : I → ℝ} {Q : J → ℝ} {w : I × J → ℝ}
variable {p : X → ℝ} {q : Y → ℝ} {f : X × Y → ℝ}
variable {r : I → X → ℝ} {s : J → Y → ℝ}
variable {K : I × J → X × Y → ℝ}
variable {α : X → I} {β : Y → J} {g : I × J → ℝ}

structure Split (p : X → ℝ) (α : X → I) (P : I → ℝ) (r : I → X → ℝ) : Prop where
  full : Full P
  law : Law P
  localLaw : ∀ i, Law (r i)
  project : push (read α) p = P
  restore : push r P = p
  visible : ∀ i x, 0 < r i x → α x = i

def condition (p : X → ℝ) (α : X → I) (P : I → ℝ) (i : I) (x : X) :=
  if α x = i then p x / P i else 0

omit [Fintype I] in
theorem weight (p : X → ℝ) (α : X → I) (i : I) :
    push (read α) p i = ∑ x, if α x = i then p x else 0 := by
  simp [push,read,point,mul_ite,eq_comm]

theorem split (hp : Law p) (hα : push (read α) p = P) (ha : Full P) :
    Split p α P (condition p α P) := by
  refine ⟨ha,hα ▸ push_law hp (fun _ => point_law _),?_,?_,?_,?_⟩
  · intro i
    refine ⟨fun x => ?_,?_⟩
    · unfold condition
      split
      · exact div_nonneg (hp.nn _) (ha i).le
      exact le_rfl
    · have h : ∑ x, (if α x = i then p x else 0) = P i :=
        (weight p α i).symm.trans (congrFun hα i)
      apply mul_right_cancel₀ (ha i).ne'
      rw [sum_mul,one_mul]
      conv => rhs; rw [← h]
      apply sum_congr rfl
      intro x _
      by_cases hx : α x = i <;> simp [condition,hx,div_mul_cancel₀ _ (ha i).ne']
  · exact hα
  · funext x
    simp [push,condition,mul_ite]
    rw [mul_comm,div_mul_cancel₀ _ (ha (α x)).ne']
  · intro i x hx
    by_contra hn
    simp [condition,hn] at hx

theorem Split.joint_mass (hs : Split p α P r) (i : I) (x : X) :
    P i * r i x = if α x = i then p x else 0 := by
  have hn (k : I) (he : α x ≠ k) : r k x = 0 :=
    ((hs.localLaw k).nn x).eq_of_not_lt (fun hx => he (hs.visible k x hx)) |>.symm
  by_cases he : α x = i
  · rw [ite_eq_left he,← hs.restore,push,sum_eq_single i]
    · intro k _ hne
      rw [hn k (he ▸ Ne.symm hne),mul_zero]
    · simp
  · simp [he,hn _ he]

theorem Split.unique (hs : Split p α P r) : r = condition p α P := by
  funext i x
  apply mul_left_cancel₀ (hs.full i).ne'
  rw [hs.joint_mass]
  simp [condition,mul_comm (P i),div_mul_cancel₀ _ (hs.full i).ne']

theorem Split.active (hs : Split p α P r) {i : I} {x : X} (hx : 0 < r i x) : 0 < p x := by
  have hh := mul_pos (hs.full i) hx
  rwa [hs.joint_mass,ite_eq_left (hs.visible i x hx)] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
