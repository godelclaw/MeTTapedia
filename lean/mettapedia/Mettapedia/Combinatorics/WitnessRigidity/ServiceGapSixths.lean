import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapIntegral

/-!
# A fractional witness using only sixths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


def mark (c : Bool) (x : Symbol) : ℕ := if c then 4^(x.val+1) else 1

def sixths (c : Choice) (x : Word) : ℕ :=
  match mark (c 0) (x 0) + mark (c 1) (x 1) + mark (c 2) (x 2) with
  | 18 => 2
  | 69 => 3
  | 81 => 1
  | 12 => 6
  | 24 => 4
  | 36 => 2
  | 144 => 2
  | 192 => 6
  | _ => 0

def witness (c : Choice) (x : Word) := (sixths c x : ℚ) / 6

def sumBits (f : Choice → ℕ) :=
  let step (g : Bool → ℕ) := g true + g false
  step fun a => step fun b => step fun c => f ![a,b,c]

def threeBits : Bits ≃ Choice where
  toFun := data
  invFun u := (u 0,u 1,u 2)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem sumBits_eq (f : Choice → ℕ) : ∑ c, (f c : ℚ) = (sumBits f : ℚ) := by
  rw [← Equiv.sum_comp threeBits (fun c => (f c : ℚ))]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sumBits,Nat.cast_add]
  rfl

theorem sixths_sum (x : Word) : sumBits (fun c => sixths c x) = 6 := by
  have he : ∀ i j k : Symbol, sumBits (fun c => sixths c ![i,j,k]) = 6 := by decide
  obtain ⟨⟨i,j,k⟩,rfl⟩ := triple.surjective x
  exact he i j k

theorem ignores_first (p : Fin 3 → Bool → Symbol) (c : Choice) :
    sixths c (fun i => p i (c i)) = sixths c (fun i => p i true) := by
  have he (i : Fin 3) : mark (c i) (p i (c i)) = mark (c i) (p i true) := by
    cases c i <;> rfl
  unfold sixths
  rw [he,he,he]

theorem fractional : Fractional witness := by
  refine ⟨fun _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num),?_⟩
  intro p
  have he := sumBits_eq (fun c => sixths c (fun i => p i true))
  rw [sixths_sum] at he
  simp only [witness,ignores_first,← sum_div]
  apply (div_eq_iff (by norm_num : (6 : ℚ) ≠ 0)).mpr
  rw [one_mul]
  convert he using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
