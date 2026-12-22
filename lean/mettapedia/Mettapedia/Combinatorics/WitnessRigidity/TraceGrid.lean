import Mettapedia.Combinatorics.WitnessRigidity.TraceProduct

/-!
# A summation rule on a full ternary grid
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Radix (I : Type*) := fun _ : I => 2
abbrev Degree (f : Vec I → F) (d : ℕ) := f ∈ space id (Radix I) d

omit [Fintype I] [DecidableEq I] in
theorem grid : Grid (id : Vec I → Vec I) (Radix I) := by
  intro i a
  obtain ⟨t,l,r⟩ := (by decide : ∀ a : Fin 3, ∃ t : Fin 3, t.val ≤ a.val + 1 ∧
    ∀ x : F, x^t.val = x^a.val * x) a
  exact ⟨t,l,fun x => r (x i)⟩

theorem vanish_term (t : Index (Radix I)) (small : weight t < 2*Fintype.card I) :
    ∑ x : Vec I, term id t x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, (t i).val < 2 := by
    by_contra! h
    have le : ∑ _ : I, 2 ≤ weight t := sum_le_sum (fun i _ => h i)
    simp at le
    omega
  let f (i : I) (a : F) := a ^ (t i).val
  have e (x : Vec I) : term id t x = ∏ i, f i (x i) := rfl
  simp_rw [e]
  rw [← Fintype.prod_sum f]
  exact prod_eq_zero (mem_univ i)
    ((by decide : ∀ n : Fin 3, n.val < 2 → ∑ x : F, x ^ n.val = 0) _ hi)

theorem vanish {d : ℕ} (small : d < 2*Fintype.card I) {f : Vec I → F}
    (h : Degree f d) : ∑ x, f x = 0 := by
  let : DecidableEq (Vec I → F) := Classical.typeDecidableEq _
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,a,rfl⟩ := mem_image.mp hu
    exact vanish_term t (lt_of_le_of_lt (mem_filter.mp a).2 small)
  | zero => simp
  | add u v _ _ a b => simp only [Pi.add_apply,sum_add_distrib,a,b,add_zero]
  | smul c u _ r => simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,r,mul_zero]

theorem constant (c : F) (d : ℕ) : Degree (fun _ : Vec I => c) d := by
  have t := (space id (Radix I) d).smul_mem c (mono _ _ (Nat.zero_le d) (one _ _))
  rw [show (fun _ : Vec I => c) = c • (fun _ => (1 : F)) by funext; simp]
  exact t

theorem linear (L : Vec I →ₗ[F] F) : Degree L 1 := by
  simpa only [one_mul,id_eq] using! grid.linear L (one _ _)

theorem coordinate (i : I) : Degree (fun x : Vec I => x i) 1 :=
  linear (LinearMap.proj i)

end Mettapedia.Combinatorics.WitnessRigidity.Trace
