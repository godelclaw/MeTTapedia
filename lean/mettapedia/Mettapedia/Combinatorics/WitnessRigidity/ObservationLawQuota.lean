import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawMenus
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Sharp price for inspecting any r of k coordinates

A cyclic family of fixed inspections already forces the full lower
bound. A uniform mixture attains it even for adaptive inspections.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {I : Type*} [Fintype I] [Nonempty I] {u : I → ℝ} {r : ℕ} {δ b : ℝ}

theorem inspection_bound (hu : Law u) (hr : r ≤ Fintype.card I)
    (h : ∀ s : Finset I, s.card ≤ r → δ * weight u s ≤ b) :
    δ * r ≤ (Fintype.card I : ℝ) * b := by
  let k := Fintype.card I
  have : NeZero k := ⟨Fintype.card_pos.ne'⟩
  let e : Fin k ≃ I := (Fintype.equivFin I).symm
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show r ≤ (univ : Finset (Fin k)).card by simpa using hr)
  let t (a : Fin k) := s.image (fun i => e (i+a))
  have hi (a : Fin k) : Function.Injective (fun i => e (i+a)) := by
    exact e.injective.comp (Equiv.addRight a).injective
  have ha (a : Fin k) : δ * (∑ i ∈ s, u (e (i+a))) ≤ b := by
    have hh := h (t a) (by unfold t; rw [card_image_of_injective _ (hi a),hs])
    unfold weight t at hh
    rw [sum_image (hi a).injOn] at hh
    exact hh
  have he (i : Fin k) : ∑ a, u (e (i+a)) = 1 :=
    (Fintype.sum_equiv ((Equiv.addLeft i).trans e) _ u (fun _ => rfl)).trans hu.total
  have hh := sum_le_sum (s := univ) (fun a _ => ha a)
  rw [← mul_sum,sum_comm] at hh
  simpa only [he,sum_const,card_univ,hs,nsmul_eq_mul,Fintype.card_fin,mul_one] using hh

theorem quota_prices (hδ : 0 ≤ δ) (hr : r ≤ Fintype.card I) :
    Prices δ (fun (_ : Unit) (s : Finset I) => s.card ≤ r) (fun _ => b) ↔
      δ * r ≤ (Fintype.card I : ℝ) * b := by
  constructor
  · rintro ⟨v,hv,h⟩
    exact inspection_bound hv hr (h ())
  intro he
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => 1 / (Fintype.card I : ℝ), ⟨fun _ => by positivity, ?_⟩, ?_⟩
  · simp [hk.ne']
  intro _ s hs
  have hle : (s.card : ℝ) ≤ r := by exact_mod_cast hs
  have hh := (mul_le_mul_of_nonneg_left hle hδ).trans he
  simp only [weight,sum_const,nsmul_eq_mul,one_div,← div_eq_mul_inv]
  rw [← mul_div_assoc,div_le_iff₀ hk,mul_comm b]
  exact hh

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}

theorem quota (hp : Law p) (hq : Law q) (h : Deletions p q f g) (hr : r ≤ Fintype.card I) :
    (∃ π, Joint p q π ∧ ∀ Q : X → Finset I, (∀ x, (Q x).card ≤ r) →
      mean π (bit (caught f g Q)) ≤ b) ↔ gap p q f g * r ≤ (Fintype.card I : ℝ) * b := by
  rw [← quota_prices (gap_nn hp.nn q f g) hr, ← (menus hp hq h).2]
  exact exists_congr fun π => and_congr_right fun _ =>
    ⟨fun h _ => h,fun h => h ()⟩

omit [Nonempty I] in
/-- Independently chosen plans can match every proper subfamily. -/
theorem individual (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    {s : Finset I} (hs : s.card < Fintype.card I) :
    ∃ π, Joint p q π ∧ error f g π s = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h
    exact hs.not_ge (by simpa using card_le_card (show univ ⊆ s from fun i _ => h i))
  obtain ⟨π,hπ,he⟩ := single_exception hp hq h i
  exact ⟨π,hπ,by rw [error,he]; simp [mean,bit,hi]⟩

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
