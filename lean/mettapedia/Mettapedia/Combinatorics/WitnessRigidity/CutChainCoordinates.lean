import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dimension transfer by locally nonvanishing diagonal maps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K T : Type*} [Field K] [Fintype T]

noncomputable section

abbrev Space (K T : Type*) [Field K] := Submodule K (T → K)

theorem split {V : Type*} [AddCommGroup V] [Module K V]
    (p : (T → K) →ₗ[K] V) (A : Space K T) :
    finrank K (A.map p) + finrank K (A ⊓ LinearMap.ker p : Space K T) = finrank K A := by
  have a := (p.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq A,map_comap_subtype] at a
  exact a

def zeros (A : Space K T) (t : T) : Space K T :=
  A ⊓ LinearMap.ker (LinearMap.proj t : (T → K) →ₗ[K] K)

omit [Fintype T] in
theorem mem_zeros (A : Space K T) (t : T) (x : T → K) :
    x ∈ zeros A t ↔ x ∈ A ∧ x t = 0 := Iff.rfl

theorem drop {A : Space K T} {x : T → K} {t : T} (a : x ∈ A) (b : x t ≠ 0) :
    1 + finrank K (zeros A t) = finrank K A := by
  let p : (T → K) →ₗ[K] K := LinearMap.proj t
  have u := (A.map p).finrank_le
  rw [finrank_self] at u
  have e : finrank K (A.map p) ≠ 0 := by
    intro g
    have d : x t ∈ A.map p := ⟨x,a,rfl⟩
    rw [Submodule.finrank_eq_zero.mp g,mem_bot] at d
    exact b d
  have r := split p A
  rw [show finrank K (A.map p) = 1 by omega] at r
  exact r

/-- Different coordinates may require different multipliers. -/
def Local (A B : Space K T) := ∀ t, (∃ x ∈ A, x t ≠ 0) →
  ∃ d : T → K, d t ≠ 0 ∧ ∀ x ∈ A, d * x ∈ B

theorem transfer {A B : Space K T} (h : Local A B) : finrank K A ≤ finrank K B := by
  induction e : finrank K A generalizing A B with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have u : A ≠ ⊥ := fun z => by rw [z,finrank_bot] at e; omega
    obtain ⟨x,a,b⟩ := A.ne_bot_iff.mp u
    obtain ⟨t,c⟩ := Function.ne_iff.mp b
    change x t ≠ 0 at c
    obtain ⟨d,v,w⟩ := h t ⟨x,a,c⟩
    have j := drop a c
    have k := drop (w x a) (show (d*x) t ≠ 0 from mul_ne_zero v c)
    have m : Local (zeros A t) (zeros B t) := by
      rintro s ⟨y,g,i⟩
      obtain ⟨q,f,r⟩ := h s ⟨y,g.1,i⟩
      refine ⟨q,f,fun z hz => (mem_zeros ..).mpr ⟨r z hz.1,?_⟩⟩
      rw [Pi.mul_apply,((mem_zeros ..).mp hz).2,mul_zero]
    have p := ih m (by omega)
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
