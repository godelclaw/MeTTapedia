import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingStability
import Mathlib.Data.Fintype.Pi

/-!
# Finite laws with possibly different answer spaces at each request
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

/-- Weights may have common total other than one. -/
structure Rows [∀ i, Fintype (A i)] (μ : ∀ i, A i → M) (m : M) : Prop where
  nn : ∀ i a, 0 ≤ μ i a
  total : ∀ i, ∑ a, μ i a = m

def mass (s : Finset Ω) (w : Ω → M) (f : Ω → B) (a : B) :=
  ∑ z ∈ s with f z = a, w z

/-- A single law on an arbitrary finite sample with the required one-site marginals. -/
structure Realizes (s : Finset Ω) (w : Ω → M) (f : Ω → ∀ i, A i)
    (μ : ∀ i, A i → M) (m : M) : Prop where
  nn : ∀ z ∈ s, 0 ≤ w z
  total : ∑ z ∈ s, w z = m
  marg : ∀ i a, mass s w (fun z => f z i) a = μ i a

/-- Zero-weight points are excluded from the ordered support. -/
structure Sorted [∀ i, LinearOrder (A i)] (t : Finset (∀ i, A i)) (w : (∀ i, A i) → M)
    (μ : ∀ i, A i → M) (m : M) : Prop extends Realizes t w id μ m where
  pos : ∀ x ∈ t, 0 < w x
  chain : ∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem sum_mass [Fintype B] (s : Finset Ω) (w : Ω → M) (f : Ω → B) :
    ∑ a, mass s w f a = ∑ z ∈ s, w z :=
  sum_fiberwise s f w

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem push_sum {s : Finset Ω} {f : Ω → B} {r : Finset B} (h : ∀ z ∈ s, f z ∈ r) (w : Ω → M)
    (P : B → Prop) [DecidablePred P] :
    ∑ y ∈ r with P y, mass s w f y = ∑ z ∈ s with P (f z), w z := by
  let e := s.filter (fun z => P (f z))
  have he : ∀ z ∈ e, f z ∈ r.filter P := fun z hz =>
    mem_filter.mpr ⟨h z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  rw [← sum_fiberwise_of_maps_to he w]
  apply sum_congr rfl
  intro a ha
  unfold mass
  congr 1
  ext z
  simp only [e,mem_filter]
  exact ⟨fun hz => ⟨⟨hz.1,hz.2.symm ▸ (mem_filter.mp ha).2⟩,hz.2⟩,
    fun hz => ⟨hz.1.1,hz.2⟩⟩

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem sum_event [Fintype B] (s : Finset Ω) (w : Ω → M) (f : Ω → B)
    (P : B → Prop) [DecidablePred P] :
    ∑ a with P a, mass s w f a = ∑ z ∈ s with P (f z), w z :=
  push_sum (f := f) (s := s) (r := univ) (fun _ _ => mem_univ _) w P

variable {s : Finset Ω} {w : Ω → M} {f : Ω → ∀ i, A i}
variable {μ : ∀ i, A i → M} {m : M}

theorem Realizes.support (h : Realizes s w f μ m) {z : Ω} (hz : z ∈ s)
    (hp : 0 < w z) (i : I) : 0 < μ i (f z i) := by
  rw [← h.marg]
  exact hp.trans_le (single_le_sum (f := w) (fun k hk => h.nn k (mem_filter.mp hk).1)
    (mem_filter.mpr ⟨hz,rfl⟩))

omit [IsOrderedAddMonoid M] in
theorem Realizes.event (h : Realizes s w f μ m) (i : I) [Fintype (A i)]
    (P : A i → Prop) [DecidablePred P] :
    ∑ a with P a, μ i a = ∑ z ∈ s with P (f z i), w z := by
  simp_rw [← h.marg]
  exact sum_event s w (fun z => f z i) P

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
