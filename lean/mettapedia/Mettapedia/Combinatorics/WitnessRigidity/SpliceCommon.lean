import Mettapedia.Combinatorics.WitnessRigidity.SpliceSignedPool

/-!
# Splicing with arbitrary common totals over a commutative ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)]

variable {R : Type*} [CommSemiring R]

def marginal (P : ∀ i, (C → X i) → R) (i : I) (c : C) (y : X i) :=
  ∑ p, if p c = y then P i p else 0

theorem pool_sum (M : (∀ i, X i) → I → C) (P : ∀ i, (C → X i) → R) (x : ∀ i, X i) :
    (∑ p, if FitsMask M x p then ∏ i, P i (p i) else 0) = picked M (marginal P) x := by
  unfold picked marginal
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  split
  · next h => exact (prod_congr rfl fun i _ => by simp [h i]).symm
  · next h =>
      unfold FitsMask at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem Resolves.pool (h : Resolves M) (P : ∀ i, (C → X i) → R) :
    ∑ x, picked M (marginal P) x = ∏ i, ∑ p, P i p := by
  simp_rw [← pool_sum M P]
  rw [sum_comm,Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  obtain ⟨x,hx,hu⟩ := h p
  rw [sum_eq_single x]
  · simp [hx]
  · intro y _ hy
    exact ite_eq_right (fun hh => hy (hu y hh))
  simp

/-- Zero totals and negative weights are allowed. Each source at
a given site must have the same total at that site. -/
theorem Resolves.common {K : Type*} [CommRing K] [Nonempty C] (h : Resolves M)
    {w : ∀ i, C → X i → K} {t : I → K} (hw : ∀ i c, ∑ u, w i c u = t i) :
    ∑ x, picked M w x = ∏ i, t i := by
  by_cases hx : Nonempty (∀ i, X i)
  · obtain ⟨b⟩ := hx
    let P (i) := signedPool (b i) (t i) (w i)
    have hm : marginal P = w := by
      funext i c y
      exact signed_marginal (b i) c (hw i c) y
    have hh := h.pool P
    rw [hm] at hh
    simpa only [P,signed_mass] using hh
  have he : ∃ i, IsEmpty (X i) := by
    by_contra! hn
    exact hx ⟨fun i => Classical.choice (hn i)⟩
  obtain ⟨i,hi⟩ := he
  obtain ⟨c⟩ := ‹Nonempty C›
  have : IsEmpty (∀ i, X i) := not_nonempty_iff.mp hx
  rw [Fintype.sum_empty,prod_eq_zero (mem_univ i) (by rw [← hw i c,Fintype.sum_empty])]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
