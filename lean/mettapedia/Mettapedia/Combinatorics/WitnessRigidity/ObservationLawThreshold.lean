import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawParity

/-!
# Exact logarithmic test size for perfect agreement
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}

theorem perfect (hp : Law p) (hq : Law q) {r : ℕ}
    (hr : min (Fintype.card (Live p)) (Fintype.card (Live q)) < 2^r) :
    (∃ π, Joint p q π ∧ Agrees π f g) ↔
      ∀ s : Finset I, s.card ≤ r →
        ∃ π, Joint p q π ∧ ∀ x y, 0 < π (x,y) → ∀ i ∈ s, f x i = g y i := by
  constructor
  · rintro ⟨π,hπ,ha⟩ s _
    exact ⟨π,hπ,fun x y hxy i _ => congrFun (ha x y hxy) i⟩
  intro h
  apply (equal_iff hp.nn hq.nn).mp
  by_contra hn
  obtain ⟨s,_,hs,_,hc⟩ := small_core hp hq hn
  have he : s.card ≤ r := by
    by_contra! hgt
    exact (hc.trans_lt hr).not_ge (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : r ≤ s.card - 1))
  exact hs ((compatible_iff hp hq s).mpr (h s he))

namespace Parity

variable (I : Type*) [Fintype I]

theorem size : Fintype.card (Live (uniform I)) = 2^Fintype.card I := by
  have he (s : Finset I) : 0 < uniform I s := by
    have hx : 0 < (Fintype.card (Finset I) : ℝ) := by exact_mod_cast Fintype.card_pos
    unfold uniform
    positivity
  simp [Live,he]

theorem sharp :
    (∀ s : Finset (Option I), s.card ≤ Fintype.card I →
      ∃ π, Joint (uniform I) (uniform I) π ∧
        ∀ x y, 0 < π (x,y) → ∀ i ∈ s, output false x i = output true y i) ∧
    ¬ ∃ π, Joint (uniform I) (uniform I) π ∧ Agrees π (output false) (output true) := by
  constructor
  · intro s hs
    have ht : s.card < Fintype.card (Option I) := by simpa using hs
    obtain ⟨π,hπ,he⟩ := individual law law deleted ht
    refine ⟨π,hπ,?_⟩
    intro x y hxy i hi
    by_contra hn
    exact (event_zero hπ.nn _).mp he.le (x,y) hxy ⟨i,hi,hn⟩
  rintro ⟨π,hπ,ha⟩
  have hn := (gap_zero law law).mpr (agree_equal hπ ha)
  rw [full] at hn
  exact one_ne_zero hn

end Parity

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
