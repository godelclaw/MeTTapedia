import Mettapedia.Combinatorics.WitnessRigidity.SpliceRow

/-!
# Two positive product laws give a row of normalized likelihood ratios
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

open PercentRead CrossMass

variable {I : Type*} [Fintype I] {U : Bits I → Finset I} {T : I → Bits I → ℝ}
variable {m : Bits I → ℝ} {S : Finset I} {i j : I} {x y : Bits I}

variable {w : I → Bool → Bool → ℝ} {p : I → Bool → Bool}

def baseline (w : I → Bool → Bool → ℝ) (x : Bits I) := ∏ i, w i false (x i)

def change (w : I → Bool → Bool → ℝ) (i : I) (x : Bits I) :=
  w i true (x i) / w i false (x i)

theorem base_law (hw : UnitMass w) (hp : ∀ i c u, 0 < w i c u) :
    Distribution (baseline w) := by
  refine ⟨fun x => (prod_pos (fun i _ => hp i false (x i))).le,?_⟩
  unfold baseline
  rw [← Fintype.prod_sum (fun (i : I) (u : Bool) => w i false u)]
  exact prod_eq_one (fun i _ => hw i false)

theorem likelihood (hp : ∀ i c u, 0 < w i c u) (x : Bits I) (U : Bits I → Finset I) :
    baseline w x * observedProduct (change w) U x = picked (mask U) w x := by
  have he : U x = univ.filter (fun i => i ∈ U x) := by ext; simp
  unfold observedProduct
  conv_lhs => rhs; arg 1; rw [he]
  rw [prod_filter,baseline,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ U x
  · simp [change,mask,hi]
    have := hp i false (x i)
    field_simp
  · simp [mask,hi]

theorem change_row (hw : UnitMass w) (hp : ∀ i c u, 0 < w i c u) :
    Row (baseline w) (change w) where
  neutral i := by
    right
    refine ⟨fun j hj _ _ he => by simp [change,he j hj],?_⟩
    intro f hf
    let a := fun x => baseline w x * (change w i x * f x)
    let b := fun x => baseline w x * f x
    have hh (x : Bits I) : a x + a (toggle i x) = b x + b (toggle i x) := by
      let g := ∏ j ∈ univ.erase i, w j false (x j)
      have h₁ : baseline w x = g * w i false (x i) :=
        (prod_erase_mul _ _ (mem_univ i)).symm
      have h₂ : baseline w (toggle i x) = g * w i false (!(x i)) := by
        unfold baseline
        rw [← prod_erase_mul _ _ (mem_univ i),toggle_self]
        exact congrArg (· * _) (prod_congr rfl fun j hj => by rw [toggle_else (mem_erase.mp hj).1])
      have hu (c : Bool) : w i c (x i) + w i c (!(x i)) = 1 := by
        cases hx : x i <;> simpa [add_comm] using hw i c
      simp only [a,b,h₁,h₂,change,toggle_self,SkipLaw.outside hf]
      calc
        _ = g * (w i true (x i) + w i true (!(x i))) * f x := by
          have hg := hp i false (x i)
          have hh' := hp i false (!(x i))
          field_simp
        _ = _ := by rw [hu,← hu false]; ring
    have hs := sum_congr (s₁ := univ) rfl (fun x _ => hh x)
    rw [sum_add_distrib,sum_add_distrib] at hs
    have ha : ∑ x, a (toggle i x) = ∑ x, a x := Equiv.sum_comp (flipAt i) a
    have hb : ∑ x, b (toggle i x) = ∑ x, b x := Equiv.sum_comp (flipAt i) b
    change ∑ x, a x = ∑ x, b x
    linarith only [hs,ha,hb]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
