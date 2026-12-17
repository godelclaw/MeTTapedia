import Mettapedia.Combinatorics.WitnessRigidity.MomentScale

/-!
# Reading affine equations and signed values below twice minimum

Query top-degree exchanges up to a radius set by the support bound.
The radius needed on the lower layer stays at two when recovering
the affine equations.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}

structure Sparse (D : Finset ι) (r : ℕ) (f : Finset ι → F) : Prop where
  degree : DegreeLE f D.card
  leading : coefficient f D ≠ 0
  small : Below (weight f) Dᶜ.card r

theorem Sparse.pivot (p : Sparse D r f) : Pivot (twist f) Dᶜ := by
  have v : DegreeLE f Dᶜᶜ.card := by simpa using p.degree
  have t : coefficient f Dᶜᶜ ≠ 0 := by simpa using p.leading
  rw [coefficient_eq] at t
  exact ⟨v.on_complement,right_ne_zero_of_mul t⟩

theorem Sparse.bound (p : Sparse D r f) : Below (weight (twist f)) Dᶜ.card r := by
  rw [weight_twist]
  exact p.small

def layers (D : Finset ι) (r k : ℕ) : Finset (Finset ι) :=
  univ.filter fun T => T ≠ D ∧ (D \ T).card ≤ r ∧ T.card ≤ D.card ∧ D.card ≤ T.card + k

def affine_probes (D : Finset ι) (r : ℕ) := layers D r 0 ∪ requested D

@[simp] theorem layers_mem : T ∈ layers D r k ↔
    T ≠ D ∧ (D \ T).card ≤ r ∧ T.card ≤ D.card ∧ D.card ≤ T.card + k := by
  simp [layers]

theorem layers_two (D : Finset ι) : layers D 2 1 = requested D := by
  ext
  rw [layers_mem,requested_iff]

theorem local_data (p : Pivot (twist f) Dᶜ) (q : Pivot (twist g) Dᶜ)
    (lead : coefficient f D = coefficient g D)
    (read : ∀ T ∈ layers D r k, coefficient f T = coefficient g T) :
    Window Dᶜ r (Dᶜ.card+k+1) (twist f) (twist g) := by
  intro T near low
  by_cases lt : T.card < Dᶜ.card
  · rw [p.lower T lt,q.lower T lt]
  have h : coefficient f Tᶜ = coefficient g Tᶜ := by
    by_cases eq : Tᶜ = D
    · rwa [eq]
    apply read
    apply layers_mem.mpr
    have e : D \ Tᶜ = T \ Dᶜ := by ext; simp [and_comm]
    rw [e]
    have := card_le_univ D
    have := card_le_univ T
    rw [card_compl] at low lt ⊢
    exact ⟨eq,near,by omega,by omega⟩
  rw [coefficient_eq,coefficient_eq] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem affine_recovery (p : Sparse D r f) (q : Sparse D r g) (pos : 2 ≤ r)
    (lead : coefficient f D = coefficient g D)
    (read : ∀ T ∈ affine_probes D r, coefficient f T = coefficient g T) :
    Equations f g := by
  have data := local_data p.pivot q.pivot lead (r := 2) (k := 1)
    (by rw [layers_two]; exact fun T ht => read T (mem_union_right _ ht))
  have top := local_data p.pivot q.pivot lead (r := r) (k := 0)
    (fun T ht => read T (mem_union_left _ ht))
  intro h lin
  simpa only [twist_holds] using scale_equations p.pivot p.bound q.pivot q.bound pos data top h lin

theorem signed_recovery (p : Sparse D r f) (q : Sparse D r g) (pos : 2 ≤ r)
    (lead : coefficient f D = coefficient g D)
    (read : ∀ T ∈ layers D r 1, coefficient f T = coefficient g T) : f = g := by
  have data := local_data p.pivot q.pivot lead read
  have h := scale_equal p.pivot p.bound q.pivot q.bound pos data
  funext x
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (congrFun h x)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
