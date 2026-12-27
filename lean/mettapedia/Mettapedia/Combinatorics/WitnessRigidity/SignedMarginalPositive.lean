import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalVariation

/-!
# When does the projection preserve positive measures?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

def negative (w : (V → A) → ℤ) := ∑ b, max (-w b) 0

theorem variation_eq (w : (V → A) → ℤ) :
    variation w = (∑ b, w b) + 2 * negative w := by
  unfold variation negative
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun b _ => by rw [abs_eq_max_neg]; omega

theorem mass (hf : Lower F) (h0 : F ∅) (d : V → A) (w : (V → A) → ℤ) :
    ∑ a, project d F w a = ∑ a, w a := by
  simpa only [observe_empty] using project_realizes hf d w ∅ h0 d

theorem exact_negative (h : ∀ i, a i ≠ d i) (hf : Lower F) (h0 : F ∅) :
    price F = 1 + 2 * negative (project d F (atom a)) := by
  rw [← sharp h,variation_eq,mass hf h0]
  simp [atom]

theorem price_one (h0 : F ∅) :
    price F = 1 ↔ ∀ s, 0 ≤ coefficient F s := by
  have he : ∑ s, coefficient F s = 1 := by rw [total,ite_eq_left h0]
  constructor
  · intro h s
    by_contra! hs
    have hh : (∑ t, coefficient F t) < ∑ t, |coefficient F t| := by
      exact sum_lt_sum (fun t _ => le_abs_self _) ⟨s,mem_univ _,hs.trans_le (abs_nonneg _)⟩
    exact (ne_of_lt hh) (he.trans h.symm)
  · intro h
    unfold price
    simp_rw [abs_of_nonneg (h _)]
    exact he

theorem principal_of_nonnegative (h0 : F ∅) (h : ∀ s, 0 ≤ coefficient F s) :
    ∃ s, F = principal s := by
  have he : ∑ s, coefficient F s = 1 := by rw [total,ite_eq_left h0]
  obtain ⟨s,hs⟩ : ∃ s, 0 < coefficient F s := by
    by_contra! hn
    have hl := sum_nonpos (s := univ) (fun s _ => hn s)
    omega
  have ht := sum_erase_add univ (coefficient F) (mem_univ s)
  have hz : ∀ t, t ≠ s → coefficient F t = 0 := by
    intro t hts
    have hg := single_le_sum (f := coefficient F) (fun u _ => h u)
      (mem_erase.mpr ⟨hts,mem_univ t⟩)
    have := h t
    omega
  have h1 : coefficient F s = 1 := by
    rw [sum_eq_single s] at he
    · exact he
    · exact fun t _ => hz t
    · simp
  refine ⟨s,?_⟩
  ext t
  have hh := upper_sum F t
  have heq : ∑ u ∈ supersets t, coefficient F u = if t ⊆ s then 1 else 0 := by
    have hr (u : Finset V) : coefficient F u = if u = s then 1 else 0 := by
      split
      · next eq => rwa [eq]
      · next ne => exact hz u ne
    simp_rw [hr]
    simp [supersets]
  rw [heq] at hh
  change F t ↔ t ⊆ s
  split_ifs at hh <;> first | contradiction | decide | tauto

theorem positive_iff (h : ∀ i, a i ≠ d i) (h0 : F ∅) :
    (∀ w : (V → A) → ℤ, (∀ b, 0 ≤ w b) → ∀ b, 0 ≤ project d F w b) ↔
      ∃ s, F = principal s := by
  constructor
  · intro hp
    apply principal_of_nonnegative h0
    intro s
    rw [← coefficient_at h F s]
    exact hp _ (fun b => by simp [atom]; split <;> simp) _
  · rintro ⟨s,rfl⟩ w hw b
    rw [← reset_eq]
    exact sum_nonneg (fun a _ => hw a)

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
