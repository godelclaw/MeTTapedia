import Mettapedia.Combinatorics.WitnessRigidity.QuantileImplication

/-!
# Reindexing requests and combining repeated outcomes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {s : Finset Ω} {w : Ω → M} {f : Ω → ∀ i, A i}
variable {μ : ∀ i, A i → M} {m : M}

omit [IsOrderedAddMonoid M] in
theorem Realizes.restrict (h : Realizes s w f μ m) {J : Type*} (ρ : J → I) :
    Realizes s w (fun z j => f z (ρ j)) (fun j => μ (ρ j)) m :=
  ⟨h.nn,h.total,fun j => h.marg (ρ j)⟩

theorem Realizes.push (h : Realizes s w f μ m) :
    Realizes (s.image f) (mass s w f) id μ m := by
  have he : ∀ z ∈ s, f z ∈ s.image f := fun _ hz => mem_image_of_mem f hz
  constructor
  · intro y _
    exact sum_nonneg (fun z hz => h.nn z (mem_filter.mp hz).1)
  · exact (sum_fiberwise_of_maps_to he w).trans h.total
  · intro i a
    exact (push_sum he w (fun y => y i = a)).trans (h.marg i a)

def Admits (R : (∀ i, A i) → Prop) (μ : ∀ i, A i → M) (m : M) : Prop :=
  ∃ s w, Realizes s w id μ m ∧ ∀ x ∈ s, R x

theorem Realizes.admits {R : (∀ i, A i) → Prop}
    (h : Realizes s w f μ m) (hr : ∀ z ∈ s, R (f z)) : Admits R μ m := by
  refine ⟨_,_,h.push,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact hr z hz

omit [IsOrderedAddMonoid M] in
theorem Admits.nonempty {R : (∀ i, A i) → Prop} (h : Admits R μ m)
    (hp : 0 < m) : ∃ y, R y := by
  obtain ⟨s,w,hs,hr⟩ := h
  rcases s.eq_empty_or_nonempty with he|⟨z,hz⟩
  · have hh := hs.total
    rw [he,sum_empty] at hh
    exact (hp.ne hh).elim
  · exact ⟨z,hr z hz⟩

theorem Admits.respects [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {R : (∀ i, A i) → Prop} (h : Admits R μ m) : Respects R μ := by
  obtain ⟨s,w,hs,hr⟩ := h
  exact hs.respects fun z hz _ => hr z hz

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
