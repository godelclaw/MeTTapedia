import Mettapedia.Combinatorics.WitnessRigidity.JointTestMarginals

/-!
# Centering additive prices at the required marginals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {loss : I → X × Y → ℝ}

/-- Debit a price on each coordinate and rebate its mandated expectation. -/
def price (p : X → ℝ) (q : Y → ℝ) (g : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ)
    (z : X × Y) := g z - (a z.1 + b z.2) + (mean p a + mean q b)

theorem expected_price (hπ : Law π) (g : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) :
    mean π (price p q g a b) = mean π g -
      (mean π (fun z => a z.1) + mean π (fun z => b z.2)) + (mean p a + mean q b) := by
  simp only [mean,price,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  simp only [← sum_mul,hπ.total,one_mul]

theorem Joint.price_cancel (h : Joint p q π) (hp : Law p)
    (g : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) :
    mean π (price p q g a b) = mean π g := by
  rw [expected_price (h.law hp),h.left,h.right,sub_add_cancel]

def priced (p : X → ℝ) (q : Y → ℝ) (loss : I → X × Y → ℝ) : Set (X × Y → ℝ) :=
  {u | ∃ g a b, Mix loss g ∧ price p q g a b = u}

theorem priced_zero : 0 ∈ priced p q loss := by
  refine ⟨0,0,0,Mix.zero loss,?_⟩
  ext
  simp [price,mean]

theorem priced_scale {f} (h : f ∈ priced p q loss) {a : ℝ} (ha : 0 ≤ a) :
    a • f ∈ priced p q loss := by
  obtain ⟨g,u,v,hg,rfl⟩ := h
  refine ⟨a • g,a • u,a • v,hg.scale ha,?_⟩
  ext
  simp [price,mean_scale,mul_add,mul_sub]

theorem priced_convex : Convex ℝ (priced p q loss) := by
  intro f hf g hg a b ha hb _
  obtain ⟨j,u,v,hj,h1⟩ := priced_scale hf ha
  obtain ⟨k,w,r,hk,h2⟩ := priced_scale hg hb
  refine ⟨j + k,u + w,v + r,hj.add hk,?_⟩
  rw [← h1,← h2]
  ext
  simp only [price,mean_add,Pi.add_apply]
  ring

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
