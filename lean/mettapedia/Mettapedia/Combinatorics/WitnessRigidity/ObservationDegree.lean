import Mathlib.LinearAlgebra.Dual.Lemmas
import Mettapedia.Combinatorics.WitnessRigidity.BasisTest

/-!
# Polynomial degree relative to a family of observations

The degree filtration is the least linear multiplicative filtration
containing the constants at level zero and the given observations at
level one. No independence or linear closure is required of the
observation family. This also works for redundant or partial readings
by taking the set of possible states as the domain.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X Y K : Type*} [Field K] {V : Set (X → K)} {W : Set (Y → K)}
  {f g : X → K} {d e k : ℕ}

def products (V : Set (X → K)) (d : ℕ) : Set (X → K) :=
  {h | ∃ n ≤ d, ∃ u : Fin n → X → K, (∀ i, u i ∈ V) ∧ h = fun x => ∏ i, u i x}

def power (V : Set (X → K)) (d : ℕ) : Submodule K (X → K) :=
  Submodule.span K (products V d)

theorem power_mono (h : d ≤ e) : power V d ≤ power V e := by
  apply Submodule.span_mono
  rintro _ ⟨n,hn,u,hu,rfl⟩
  exact ⟨n,hn.trans h,u,hu,rfl⟩

theorem power_induction {P : (X → K) → Prop} (hp : LinearLaw P)
    (gens : ∀ n ≤ d, ∀ u : Fin n → X → K, (∀ i, u i ∈ V) → P (fun x => ∏ i, u i x))
    (hf : f ∈ power V d) : P f := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨n,hn,u,hu,rfl⟩ := h; exact gens n hn u hu
  | zero => exact hp.zero
  | add _ _ _ _ a b => exact hp.add a b
  | smul a _ _ h => exact hp.scale a h

theorem finite_product {n : ℕ} (u : Fin n → X → K) (h : ∀ i, u i ∈ V) (hn : n ≤ d) :
    (fun x => ∏ i, u i x) ∈ power V d :=
  Submodule.subset_span (show _ ∈ products V d from ⟨n,hn,u,h,rfl⟩)

theorem constant (c : K) : (fun _ : X => c) ∈ power V d := by
  have one : (fun _ : X => (1:K)) ∈ power V d := by
    simpa using finite_product (fun _ : Fin 0 => (1 : X → K)) (V := V)
      (fun i => Fin.elim0 i) (Nat.zero_le d)
  have h := (power V d).smul_mem c one
  change (fun _ : X => c*1) ∈ power V d at h
  simpa using h

theorem observe (h : f ∈ V) : f ∈ power V 1 := by
  simpa using finite_product (fun _ : Fin 1 => f) (fun _ => h) le_rfl

theorem multiply (hf : f ∈ power V d) (hg : g ∈ power V e) :
    (fun x => f x * g x) ∈ power V (d+e) := by
  change f*g ∈ power V (d+e)
  induction hf,hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨n,hn,u,hu,rfl⟩ := hf
    obtain ⟨m,hm,v,hv,rfl⟩ := hg
    have a (i : Fin (n+m)) : Fin.append u v i ∈ V := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact hu j
      · rw [Fin.append_right]
        exact hv j
    have b := finite_product (Fin.append u v) a (Nat.add_le_add hn hm)
    simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right] at b
    exact b
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul_left _ _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | smul_right _ _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

theorem product {J : Type*} (S : Finset J) (u : J → X → K) (k : J → ℕ)
    (h : ∀ j ∈ S, u j ∈ power V (k j)) : (fun x => ∏ j ∈ S, u j x) ∈ power V (∑ j ∈ S, k j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using constant (X := X) (V := V) (d := 0) 1
  | @insert j S hj ih =>
    simp_rw [sum_insert hj,prod_insert hj]
    exact multiply (h j (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pullback (r : Y → X) (h : ∀ g ∈ V, (fun y => g (r y)) ∈ power W e)
    (hf : f ∈ power V d) : (fun y => f (r y)) ∈ power W (d*e) := by
  apply power_induction (P := fun g => (fun y => g (r y)) ∈ power W (d*e)) _ _ hf
  · exact ⟨Submodule.zero_mem _,fun a b => Submodule.add_mem _ a b,fun c {_} a => Submodule.smul_mem _ c a⟩
  intro n hn u hu
  have p := product univ (fun j y => u j (r y)) (fun _ => e)
    (fun j _ => h _ (hu j))
  simp only [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_fin] at p
  exact power_mono (Nat.mul_le_mul_right e hn) p

/-- Minimality among linear filtrations closed under products. -/
theorem least {U : ℕ → Submodule K (X → K)}
    (mono : Monotone U) (unit : (1 : X → K) ∈ U 0) (read : V ⊆ U 1)
    (mul : ∀ i j, ∀ a ∈ U i, ∀ b ∈ U j, a*b ∈ U (i+j)) : power V d ≤ U d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,hn,u,hu,rfl⟩
  apply mono hn
  clear hn
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact unit
  | succ n ih =>
    simp_rw [Fin.prod_univ_succ]
    apply mono (Nat.add_comm 1 n).le
    exact mul _ _ _ (read (hu 0)) _ (ih (fun i => u i.succ) (fun i => hu i.succ))

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
