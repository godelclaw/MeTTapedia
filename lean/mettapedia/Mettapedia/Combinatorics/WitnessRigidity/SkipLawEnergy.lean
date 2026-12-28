import Mettapedia.Combinatorics.WitnessRigidity.CrossReadSavings

/-!
# A finite hard-core law with single-site odds 1 to 299
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

def Legal (G : I → I → Prop) (x : Bits I) :=
  ∀ ⦃i j⦄, G i j → x i = true → x j ≠ true

def toggle (i : I) (x : Bits I) (j : I) := if j = i then !(x j) else x j

def Clear (G : I → I → Prop) (x : Bits I) (i : I) :=
  ∀ j, G i j → x j = false

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}

@[simp] theorem toggle_self (i : I) (x : Bits I) : toggle i x i = !x i := by simp [toggle]

theorem toggle_else (h : j ≠ i) (x : Bits I) : toggle i x j = x j := ite_eq_right h

theorem twice (i : I) : Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases hh : j = i <;> simp [toggle,hh]

def flipAt (i : I) : Equiv.Perm (Bits I) := (twice i).toPerm _

theorem Legal.turn (h : Legal G x) (hs : ∀ i j, G i j → G j i) (hn : ∀ i, ¬ G i i)
    (hi : x i = true ∨ Clear G x i) : Legal G (toggle i x) := by
  intro a b hab ha hb
  by_cases h₁ : a = i
  · subst a
    rw [toggle_self] at ha
    rw [toggle_else (show b ≠ i from fun h => hn _ (h ▸ hab))] at hb
    rcases hi with hi|hi
    · simp [hi] at ha
    · exact Bool.false_ne_true ((hi b hab).symm.trans hb)
  by_cases h₂ : b = i
  · subst b
    rw [toggle_self] at hb
    rw [toggle_else h₁] at ha
    rcases hi with hi|hi
    · simp [hi] at hb
    · exact Bool.false_ne_true ((hi a (hs _ _ hab)).symm.trans ha)
  rw [toggle_else h₁] at ha
  rw [toggle_else h₂] at hb
  exact h hab ha hb

variable [Fintype I]

def activity (x : Bits I) (i : I) : ℝ := if x i then 1 else 299

def weight (G : I → I → Prop) (x : Bits I) : ℝ :=
  if Legal G x then ∏ i, activity x i else 0

theorem weight_pos (G : I → I → Prop) (x : Bits I) : 0 ≤ weight G x := by
  unfold weight activity
  split
  · exact prod_nonneg fun _ _ => by split <;> norm_num
  · exact le_rfl

theorem positive (G : I → I → Prop) : 0 < ∑ x, weight G x := by
  refine sum_pos' (fun x _ => weight_pos G x) ⟨fun _ => false,mem_univ _,?_⟩
  have hh : Legal G (fun _ => false) := by simp [Legal]
  simp [weight,hh,activity]

theorem weight_switch (h : Legal G x) (hi : x i = true) (hh : Legal G (toggle i x)) :
    weight G (toggle i x) = 299 * weight G x := by
  have he : (∏ j ∈ univ.erase i, activity (toggle i x) j) =
      ∏ j ∈ univ.erase i, activity x j := by
    exact prod_congr rfl fun j hj => by simp [activity,toggle_else (mem_erase.mp hj).1]
  simp only [weight,h,hh,ite_true]
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (activity x) (mem_univ i),he]
  simp [activity,hi,mul_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
