import Mettapedia.Combinatorics.WitnessRigidity.ParityBasis

/-!
# An exponential sum over the linear tests of a dense system

Price each column by its mass of nonzero evaluations under the
exponential weight of the entire system. A cheap basis for these
prices and a tangent line to the exponential replace the full
system by t copies of one basis.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V I K J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Fintype I] [Fintype J] {t : ℕ} {u : ℝ}

theorem tilt {a b : J → ℕ} (pos : 0 < u) (small : u ≤ 1)
    (cost : ∑ j, u^(a j) * (b j : ℝ) ≤ ∑ j, u^(a j) * (a j : ℝ)) :
    ∑ j, u^(a j) ≤ ∑ j, u^(b j) := by
  have term (j : J) :
      u^(a j) + Real.log u * (u^(a j) * b j - u^(a j) * a j) ≤ u^(b j) := by
    have e := Real.add_one_le_exp ((b j : ℝ)*Real.log u - (a j : ℝ)*Real.log u)
    rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log pos] at e
    linarith [(le_div_iff₀ (pow_pos pos _)).mp e]
  have sum := sum_le_sum (s := univ) (fun j _ => term j)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at sum
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (Real.log_nonpos pos.le small) (sub_nonpos.mpr cost))).trans sum

open scoped Classical in
noncomputable def act (a : I → V) (B : Finset I) (f : V →ₗ[K] K) :=
  #{i ∈ B | f (a i) ≠ 0}

variable {allow : Finset I → Prop}

theorem Dense.tilted [Fintype (V →ₗ[K] K)] {a : I → V} (hi : Dense K a allow t)
    (N : (V →ₗ[K] K) → ℕ) (charge : ∀ S, allow S → ∀ f, act a S f ≤ N f)
    (pt : 0 < t) (pos : 0 < u) (small : u ≤ 1) :
    ∃ B : Finset I, #B = finrank K V ∧ Submodule.span K (a '' (B : Set I)) = ⊤ ∧
      (∑ f : V →ₗ[K] K, u ^ N f) ≤ ∑ f : V →ₗ[K] K, u ^ (t * act a B f) := by
  classical
  let G (f : V →ₗ[K] K) := u ^ N f
  let w i := ∑ f : V →ₗ[K] K, if f (a i) ≠ 0 then G f else 0
  have nn (i) : 0 ≤ w i :=
    sum_nonneg fun f _ => by unfold G; split <;> positivity
  obtain ⟨B,hB,gen,S,ok,_,cost⟩ := hi.greedy pt w nn
  have eq (S : Finset I) : ∑ i ∈ S, w i = ∑ f : V →ₗ[K] K, G f * act a S f := by
    unfold w
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  refine ⟨B,hB,gen,tilt pos small ?_⟩
  rw [eq,eq,mul_sum] at cost
  have le : (∑ f : V →ₗ[K] K, G f * act a S f) ≤ ∑ f, G f * N f :=
    sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (charge _ ok f))
      (pow_nonneg pos.le _)
  simpa only [G,Nat.cast_mul,mul_left_comm (t:ℝ)] using cost.trans le

variable [Fintype K]

@[instance_reducible] noncomputable def dualFinite (K V : Type*) [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] : Fintype (V →ₗ[K] K) :=
  Fintype.ofEquiv _ ((finBasis K V).constr K (M' := K)).toEquiv

theorem dualSize [Fintype (V →ₗ[K] K)] :
    Fintype.card (V →ₗ[K] K) = Fintype.card K ^ finrank K V := by
  rw [← Fintype.card_congr ((finBasis K V).constr K (M' := K)).toEquiv,
    Fintype.card_fun,Fintype.card_fin]

omit [Fintype I] in
theorem basis_sum [Fintype (V →ₗ[K] K)] {a : I → V} {B : Finset I}
    (size : #B = finrank K V) (gen : Submodule.span K (a '' (B : Set I)) = ⊤)
    (u : ℝ) (t : ℕ) :
    (∑ f : V →ₗ[K] K, u ^ (t * act a B f)) =
      (1 + ((Fintype.card K : ℝ)-1) * u^t) ^ finrank K V := by
  classical
  let m (f : V →ₗ[K] K) (i : B) := f (a i)
  have bij : Function.Bijective m := by
    apply (Fintype.bijective_iff_injective_and_card m).mpr
    refine ⟨fun f g h => LinearMap.ext_on gen ?_,?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact congrFun h ⟨i,hi⟩
    rw [dualSize,Fintype.card_fun,Fintype.card_coe,size]
  let q (x : K) := if x ≠ 0 then u^t else 1
  have norm : ∑ x, q x = 1 + ((Fintype.card K : ℝ)-1) * u^t := by
    have e (x) : q x = u^t + if x = 0 then 1-u^t else 0 := by
      by_cases h : x = 0 <;> simp [q,h]
    simp_rw [e,sum_add_distrib]
    simp
    ring
  calc
    _ = ∑ z : B → K, ∏ i, q (z i) := by
      apply Fintype.sum_bijective m bij
      intro f
      change _ = ∏ i ∈ B.attach, q (f (a i.val))
      rw [prod_attach B (fun i => q (f (a i)))]
      unfold q
      rw [← prod_filter,prod_const,pow_mul]
      rfl
    _ = ∏ _i : B, ∑ x : K, q x := (Fintype.prod_sum (fun _ : B => q)).symm
    _ = _ := by simp [norm,size]

theorem Dense.moment [Fintype (V →ₗ[K] K)] {a : I → V} (hi : Dense K a allow t)
    (N : (V →ₗ[K] K) → ℕ) (charge : ∀ S, allow S → ∀ f, act a S f ≤ N f)
    (pt : 0 < t) (pos : 0 < u) (small : u ≤ 1) :
    (∑ f : V →ₗ[K] K, u ^ N f) ≤
      (1 + ((Fintype.card K : ℝ)-1) * u^t) ^ finrank K V := by
  obtain ⟨B,hB,gen,limit⟩ := hi.tilted N charge pt pos small
  exact limit.trans_eq (basis_sum hB gen u t)

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
