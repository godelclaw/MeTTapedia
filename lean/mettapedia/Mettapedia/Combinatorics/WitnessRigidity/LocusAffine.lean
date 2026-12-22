import Mettapedia.Combinatorics.WitnessRigidity.LocusGrid

/-!
# Affine probes and a degree cost for every excluded answer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I X K : Type*} [Field K] [Fintype I] [DecidableEq I]

variable {b : I → ℕ} {d : ℕ} {p : X → I → K} {f : X → K}

theorem Grid.coordinate (g : Grid p b) (i : I) (h : f ∈ space p b d) :
    (fun x => f x * p x i) ∈ space p b (d+1) := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,r,rfl⟩ := mem_image.mp hu
    exact g.shift i (mem_filter.mp r).2
  | zero => simp only [Pi.zero_apply,zero_mul]; exact Submodule.zero_mem _
  | add u v _ _ a c =>
    simpa only [Pi.add_apply,add_mul] using! (space p b (d+1)).add_mem a c
  | smul a u _ h =>
    simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using! (space p b (d+1)).smul_mem a h

theorem Grid.linear (g : Grid p b) (L : (I → K) →ₗ[K] K) (h : f ∈ space p b d) :
    (fun x => f x * L (p x)) ∈ space p b (d+1) := by
  let e (i : I) : I → K := Pi.single i 1
  have eq (x) : ∑ i, p x i • e i = p x := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  have z : (fun x => f x * L (p x)) = ∑ i, L (e i) • (fun x => f x * p x i) := by
    funext x
    conv_lhs => rw [← eq x]
    rw [map_sum,mul_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp only [map_smul,smul_eq_mul,Pi.smul_apply]
    ring
  rw [z]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (g.coordinate i h))

theorem Grid.difference (g : Grid p b) (a : X) (L : (I → K) →ₗ[K] K)
    (h : f ∈ space p b d) :
    (fun x => f x * L (p x - p a)) ∈ space p b (d+1) := by
  have u := (space p b (d+1)).sub_mem (g.linear L h)
    ((space p b (d+1)).smul_mem (L (p a)) (mono p b d.le_succ h))
  simp only [map_sub,mul_sub]
  simp_rw [mul_comm (f _) (L (p a))]
  exact u

theorem Grid.exclude (g : Grid p b) (a : X) (L : (I → K) →ₗ[K] K)
    (h : f ∈ space p b d) :
    (fun x => f x * (1 - L (p x - p a)^2)) ∈ space p b (d+2) := by
  have u := (space p b (d+2)).sub_mem (mono p b (by omega : d ≤ d+2) h)
    (g.difference a L (g.difference a L h))
  simpa only [Pi.sub_apply,mul_sub,mul_one,sq,mul_assoc] using! u

theorem Grid.product (g : Grid p b) (a : X) {J : Type*} (L : J → (I → K) →ₗ[K] K)
    (s : Finset J) :
    (fun x => ∏ i ∈ s, (1 - L i (p x - p a)^2)) ∈ space p b (2 * #s) := by
  induction s using Finset.induction_on with
  | empty => simpa using one p b
  | @insert j s n ih =>
    simp only [prod_insert n,card_insert_of_notMem n,mul_add,mul_one]
    simpa only [mul_comm] using g.exclude a (L j) ih

end Mettapedia.Combinatorics.WitnessRigidity.Locus
