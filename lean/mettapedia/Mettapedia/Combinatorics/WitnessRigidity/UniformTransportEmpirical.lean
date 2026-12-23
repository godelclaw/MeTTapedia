import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportThreshold

/-!
# Empirical marginals with repetitions

A window in a permutation may revisit a shipment. We retain its
multiplicity here. Uniform extraction can remove repetitions afterward.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y I : Type*} [Fintype I]

def tally (f : I → X) := ∑ i, atom (f i) 1

theorem tally_sum [Fintype X] (f : I → X) : ∑ x, tally f x = Fintype.card I := by
  simp only [tally,Finset.sum_apply]
  rw [sum_comm]
  simp [atom]

theorem tally_nn (f : I → X) (x : X) : 0 ≤ tally f x := by
  simp only [tally,Finset.sum_apply]
  exact sum_nonneg fun _ _ => by unfold atom; split <;> norm_num

theorem tally_equiv {J : Type*} [Fintype J] (e : J ≃ I) (f : I → X) :
    tally (f ∘ e) = tally f := e.sum_comp (fun i => atom (f i) 1)

theorem tally_inj (f : I → X) (hf : Function.Injective f) :
    tally f = mark (univ.image f) := by
  ext x
  simp only [tally,Finset.sum_apply,atom,mark]
  by_cases hx : x ∈ univ.image f
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [hf.eq_iff,hx]
  have hn (i : I) : x ≠ f i := fun hi => hx (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
  simp [hn,hx]

variable [Fintype X] [Fintype Y]

theorem tally_law (f : I → X) {a : ℝ} (ha : 0 < a) (he : a = Fintype.card I) :
    Law (a⁻¹ • tally f) := by
  refine ⟨fun x => mul_nonneg (by positivity) (tally_nn _ _),?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,tally_sum,← he,inv_mul_cancel₀ ha.ne']

theorem tally_live (f : I → X) (a : ℝ) :
    live (a • tally f) ⊆ univ.image f := by
  intro x hx
  by_contra hn
  have he (i : I) : x ≠ f i := fun hi => hn (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
  simp [live,tally,atom,he] at hx

theorem tally_joint (f : I → X) (g : I → Y) :
    Joint (tally f) (tally g) (tally (fun i => (f i,g i))) := by
  refine ⟨tally_nn _,?_,?_⟩
  · intro x
    simp only [tally,Finset.sum_apply]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp [atom,ite_and]
  intro y
  simp only [tally,Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [atom,ite_and]

theorem tally_cost (f : I → X) (g : I → Y) (d : X → Y → ℝ) :
    cost (tally (fun i => (f i,g i))) d = ∑ i, d (f i) (g i) := by
  unfold cost mean tally
  simp only [Finset.sum_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [atom,ite_mul]


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
