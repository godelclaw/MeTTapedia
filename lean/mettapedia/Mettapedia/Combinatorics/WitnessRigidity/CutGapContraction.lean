import Mettapedia.Combinatorics.WitnessRigidity.BezoutWidthExact

/-!
# A test for the compatibility of three successive blocks

Take a scalar reading of each entry. If the dimension of a family
exceeds the number of entries, some nonzero linear combination kills
all scalar readings at once. Three such combinations can be tested
on the output by an observer that vanishes on triple products from
the kernel.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

variable [Fintype U] [Fintype V] [Fintype W]

theorem annihilate (π : R →ₗ[K] K) (f : U → V → R)
    (lt : Fintype.card V < Fintype.card U) :
    ∃ a : U → K, (∃ i, a i ≠ 0) ∧ ∀ j, π (∑ i, a i • f i j) = 0 := by
  let g : U → V → K := fun i j => π (f i j)
  have no : ¬ LinearIndependent K g := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at le
    exact lt.not_ge le
  rw [Fintype.linearIndependent_iff] at no
  push Not at no
  obtain ⟨a,ha,ne⟩ := no
  refine ⟨a,ne,fun j => ?_⟩
  simpa [g] using congrFun ha j

def Cubic (π : R →ₗ[K] K) (τ : R →ₗ[K] A) :=
  ∀ a b c, π a = 0 → π b = 0 → π c = 0 → τ (a*b*c) = 0

def contract (a : U → K) (b : V → K) (c : W → K) (f : U → V → W → R) : R :=
  ∑ i, ∑ j, ∑ k, (a i * b j * c k) • f i j k

theorem contract_product (a : U → K) (b : V → K) (c : W → K)
    (l : U → R) (m : V → R) (r : W → R) :
    contract a b c (fun i j k => l i * m j * r k) =
      (∑ i, a i • l i) * (∑ j, b j • m j) * (∑ k, c k • r k) := by
  unfold contract
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Algebra.smul_def,map_mul]
  ring

theorem contract_sum {I : Type*} [Fintype I] (a : U → K) (b : V → K) (c : W → K)
    (f : I → U → V → W → R) :
    contract a b c (fun i j k => ∑ s, f s i j k) = ∑ s, contract a b c (f s) := by
  unfold contract
  simp only [Finset.smul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm

theorem detects (τ : R →ₗ[K] A) (f : U → V → W → R)
    (ind : LinearIndependent K (fun t : U × V × W => τ (f t.1 t.2.1 t.2.2)))
    {a : U → K} {b : V → K} {c : W → K}
    (ha : ∃ i, a i ≠ 0) (hb : ∃ j, b j ≠ 0) (hc : ∃ k, c k ≠ 0) :
    τ (contract a b c f) ≠ 0 := by
  rintro h
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  apply mul_ne_zero (mul_ne_zero hi hj) hk
  apply Fintype.linearIndependent_iff.mp ind
    (fun t => a t.1 * b t.2.1 * c t.2.2) _ (i,j,k)
  simpa [contract,Fintype.sum_prod_type] using h

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
