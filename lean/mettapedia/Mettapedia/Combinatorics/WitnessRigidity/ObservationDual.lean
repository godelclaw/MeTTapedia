import Mettapedia.Combinatorics.WitnessRigidity.ObservationDegree

/-!
# Dual certificates for exact observation degree

On a finite domain, every failure of interpolation has a signed
certificate on the domain itself. The certificate annihilates
all cheaper products but detects the requested function.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X Y K : Type*} [Field K] {V : Set (X → K)} {W : Set (Y → K)}
  {f g : X → K} {d e k : ℕ}
variable [Fintype X] {μ : X → K}

def pair (μ f : X → K) := ∑ x, μ x * f x

def Order (V : Set (X → K)) (μ : X → K) (d : ℕ) :=
  ∀ n < d, ∀ u : Fin n → X → K, (∀ i, u i ∈ V) → pair μ (fun x => ∏ i, u i x) = 0

def Detects (V : Set (X → K)) (f : X → K) (d : ℕ) :=
  ∃ μ, Order V μ d ∧ pair μ f ≠ 0

def Exact (V : Set (X → K)) (f : X → K) (d : ℕ) :=
  f ≠ 0 ∧ f ∈ power V d ∧ ∀ k < d, f ∉ power V k

theorem pair_law (μ : X → K) : LinearLaw (fun f => pair μ f = 0) := by
  constructor
  · simp [pair]
  · intro u v h k
    unfold pair at *
    simp only [mul_add,sum_add_distrib,h,k,zero_add]
  intro c g h
  unfold pair at *
  simp_rw [mul_left_comm _ c,← mul_sum,h,mul_zero]

theorem Order.vanish (h : Order V μ d) (hk : k < d) (hf : f ∈ power V k) :
    pair μ f = 0 :=
  power_induction (pair_law μ) (fun n hn => h n (hn.trans_lt hk)) hf

theorem Order.on_finset {I : Type*} (h : Order V μ d) (S : Finset I)
    (u : I → X → K) (hu : ∀ i ∈ S, u i ∈ V) (hs : S.card < d) :
    pair μ (fun x => ∏ i ∈ S, u i x) = 0 := by
  let e := (Fintype.equivFin S).symm
  have h₁ := h _ (show Fintype.card S < d by simpa using hs)
    (fun j => u (e j)) (fun j => hu _ (e j).property)
  have he (x) : ∏ i ∈ S, u i x = ∏ j, u (e j) x := by
    rw [e.prod_comp (fun i : S => u i x)]
    exact (prod_attach S (fun i => u i x)).symm
  rwa [funext he]

theorem separate (h : f ∉ power V k) : Detects V f (k+1) := by
  classical
  obtain ⟨L,ne,z⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  let μ : X → K := fun x => L (Pi.single x 1)
  have eq (g : X → K) : pair μ g = L g := by
    have e : (∑ x, g x • (Pi.single x 1 : X → K)) = g := by
      ext y
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    calc
      _ = ∑ x, L (g x • (Pi.single x 1 : X → K)) := by
        apply sum_congr rfl
        intro x _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum,e]
  refine ⟨μ,?_,by rwa [eq]⟩
  intro n hn u hu
  rw [eq]
  have b := Submodule.mem_map_of_mem (f := L) (finite_product u hu (Nat.le_of_lt_succ hn))
  rwa [z,Submodule.mem_bot] at b

theorem Detects.lower (h : Detects V f d) (hf : f ∈ power V e) : d ≤ e := by
  obtain ⟨μ,hm,hf'⟩ := h
  exact le_of_not_gt fun a => hf' (hm.vanish a hf)

theorem exact_iff : Exact V f d ↔ f ∈ power V d ∧ Detects V f d := by
  classical
  constructor
  · rintro ⟨nz,h,lo⟩
    refine ⟨h,?_⟩
    cases d with
    | zero =>
      obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
      exact ⟨Pi.single x 1,fun _ hn => (Nat.not_lt_zero _ hn).elim,
        by simpa [pair,Pi.single_apply,ite_mul] using hx⟩
    | succ k => exact separate (lo k (Nat.lt_succ_self _))
  rintro ⟨h,det⟩
  refine ⟨?_,h,fun k lt mem => lt.not_ge (det.lower mem)⟩
  rintro rfl
  obtain ⟨μ,_,ne⟩ := det
  exact ne (by simp [pair])

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
