import Mettapedia.Combinatorics.WitnessRigidity.ServiceTwoSteps
import Mettapedia.Combinatorics.WitnessRigidity.ServiceCurve

/-!
# Profiles multiply across independent coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}
variable {r : X → ℚ} {w : Z → ℚ} {r' : X' → ℚ} {w' : Z' → ℚ}

def times (w : Z → ℚ) (w' : Z' → ℚ) (z : Z × Z') := w z.1 * w' z.2

theorem fiber_sum (a : Finset (X × X')) (f : X → X' → ℚ) :
    ∑ t ∈ a, f t.1 t.2 = ∑ y, ∑ x ∈ fiber a y, f x y := by
  have he : a = univ.filter (fun t => t ∈ a) := by ext; simp
  conv => lhs;rw [he,sum_filter,Fintype.sum_prod_type,sum_comm]
  simp only [fiber,sum_filter]

theorem column_sum (a : Finset (X × X')) (f : X → X' → ℚ) :
    ∑ t ∈ a, f t.1 t.2 = ∑ x, ∑ y ∈ fiber (flip a) x, f x y := by
  rw [fiber_sum]
  simp only [fiber,sum_filter]
  rw [sum_comm]
  simp only [mem_flip]

theorem Profile.product_cover (h : Profile d s r w) (h' : Profile d' s' r' w')
    (a : Finset (X × X')) :
    (a.card : ℚ) ≤ ∑ t ∈ access (Prod.map d d') (Prod.map s s') a, times w w' t := by
  let t := step d s a
  have he (y) : fiber (flip t) y = access d s (fiber a y) := by
    ext z
    simp [t,mem_fiber,mem_flip,mem_step,mem_access]
  have hf (z) : fiber (flip (step d' s' t)) z = access d' s' (fiber t z) := by
    ext z'
    simp [mem_fiber,mem_flip,mem_step,mem_access]
  calc
    _ ≤ ∑ y, ∑ z ∈ access d s (fiber a y), w z := by
      rw [fiber_card,Nat.cast_sum]
      exact sum_le_sum fun _ _ => h.cover _
    _ = ∑ i ∈ t, w i.2 := by
      rw [column_sum t (fun _ z => w z)]
      simp_rw [he]
    _ = ∑ z, ∑ _ ∈ fiber t z, w z := fiber_sum t (fun _ z => w z)
    _ ≤ ∑ z, ∑ z' ∈ access d' s' (fiber t z), w z*w' z' := by
      apply sum_le_sum
      intro z _
      rw [sum_const,nsmul_eq_mul,mul_comm,← mul_sum]
      exact mul_le_mul_of_nonneg_left (h'.cover _) (h.nonneg _)
    _ = _ := by
      unfold times
      rw [two_steps,column_sum _ (fun z z' => w z*w' z')]
      apply sum_congr rfl
      intro z _
      exact congrArg (fun u => ∑ z' ∈ u, w z*w' z') (hf z).symm

theorem Profile.product (h : Profile d s r w) (h' : Profile d' s' r' w') :
    Profile (Prod.map d d') (Prod.map s s') (times r r') (times w w') := by
  refine ⟨fun x => mul_pos (h.positive _) (h'.positive _),
    fun z => mul_nonneg (h.nonneg _) (h'.nonneg _),?_,h.product_cover h',?_⟩
  · intro x z he
    exact mul_le_mul (h.order _ _ he.1) (h'.order _ _ he.2)
      (h'.positive _).le (h.nonneg _)
  intro f
  simp only [times,Fintype.sum_prod_type]
  rw [h.balance (fun a => ∑ y, f (a*r' y))]
  apply sum_congr rfl
  intro z _
  rw [h'.balance (fun a => f (w z*a)),mul_sum]
  simp only [mul_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
