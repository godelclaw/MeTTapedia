import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawGap

/-!
# The unavoidable cost of comparing complete readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}

theorem gap_le (hp : Law p) (hq : Law q) (f : X → Z) (g : Y → Z) : gap p q f g ≤ 1 := by
  rw [← hp.total]
  exact sum_le_sum fun x _ => sub_le_self _ (shared_nn hp.nn hq.nn f g x)

theorem gap_symm (hp : Law p) (hq : Law q) (f : X → Z) (g : Y → Z) :
    gap p q f g = gap q p g f := by
  have he := cancel hp.nn hq.nn f g (fun _ => 1)
  simp [mean,hp.total,hq.total] at he
  exact sub_eq_zero.mp he.symm

theorem gap_zero (hp : Law p) (hq : Law q) :
    gap p q f g = 0 ↔ Equal p q f g := by
  constructor
  · intro he z
    have h₁ := event_le hp.nn hq.nn f g (· = z)
    have h₂ := event_le hq.nn hp.nn g f (· = z)
    rw [gap_symm hq hp,he] at h₂
    rw [he] at h₁
    rw [mass_event,mass_event]
    exact le_antisymm (sub_nonpos.mp h₁) (sub_nonpos.mp h₂)
  intro h
  rw [← gap_eq hp.nn hq.nn,equal_mean hp.nn hq.nn h,sub_self]

theorem gap_lower (h : Joint p q π) (f : X → Z) (g : Y → Z) :
    gap p q f g ≤ mean π (bit fun z => f z.1 ≠ g z.2) := by
  have hp (x : X) : 0 ≤ p x := (sum_nonneg fun _ _ => h.nn _).trans_eq (h.row x)
  have hq (y : Y) : 0 ≤ q y := (sum_nonneg fun _ _ => h.nn _).trans_eq (h.col y)
  rw [← gap_eq hp hq,← h.left,← h.right,← mean_sub]
  apply mean_mono h.nn
  rintro ⟨x,y⟩
  by_cases he : f x = g y
  · simp [bit,he]
  by_cases hl : surplus p q f g (f x) <;> by_cases hr : surplus p q f g (g y) <;>
    norm_num [bit,he,hl,hr]

theorem separated_gap (hp : Law p) (hq : Law q)
    (h : ∀ x y, 0 < p x → 0 < q y → f x ≠ g y) : gap p q f g = 1 := by
  have he : rest p q f g = p := by
    ext x
    rcases (hp.nn x).eq_or_lt with hz|hz
    · simp [rest,shared,← hz]
    have hm : mass q g (f x) = 0 := by
      exact sum_eq_zero fun y _ => by
        rcases (hq.nn y).eq_or_lt with hy|hy
        · simp [← hy]
        simp [Ne.symm (h x y hz hy)]
    simp [rest,shared,hm,min_eq_right (mass_nn hp.nn f _)]
  rw [gap,he,hp.total]

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
