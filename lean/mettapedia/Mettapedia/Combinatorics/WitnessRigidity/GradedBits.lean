import Mettapedia.Combinatorics.WitnessRigidity.GradedCutoff
import Mettapedia.Combinatorics.WitnessRigidity.AccessPhase

/-!
# Fractional bounds for a collection of Boolean views

The inputs are arbitrary distinct bit patterns. Each named subset of
bits carries a condition implying that products of t+1 readings from
this subset can be represented with t arbitrary readings. Its factor
in the bound is at most the volume of a radius-t ball on that subset.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

open Observation Access

variable {I X K B : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype X] [Fintype B]
  {p : X → Finset I} {r d : ℕ}

def view (p : X → Finset I) (A : Finset I) (x : X) := (p x).subtype (· ∈ A)

omit [Fintype X] [Fintype I] in
theorem view_bits (K : Type*) [Field K] (p : X → Finset I) (A : Finset I) :
    (fun i x => bit K i (p x)) '' (A : Set I) = bits K (view p A) := by
  ext f
  constructor
  · rintro ⟨i,m,rfl⟩
    exact ⟨⟨i,m⟩,funext fun x => by simp [view,bit]⟩
  rintro ⟨i,rfl⟩
  exact ⟨i.val,i.property,funext fun x => by simp [view,bit]⟩

omit [Fintype X] in
theorem view_sub (K : Type*) [Field K] (p : X → Finset I) (A : Finset I) (d : ℕ) :
    power (bits K (view p A)) d ≤ power (bits K p) d := by
  rw [← view_bits,← unit_space]
  exact (mono (subset_univ A) (le_refl d)).trans_eq (unit_all _ _)

omit [Fintype X] in
theorem enough (K : Type*) [Field K] (inj : Function.Injective p) :
    power (bits K p) (Fintype.card I) = ⊤ := by
  refine eq_top_iff.mpr (fun f _ => ?_)
  let g := Function.extend p f (fun _ => 0)
  have deg : DegreeLE g (Fintype.card I) := fun s h => False.elim ((card_le_univ s).not_gt h)
  convert read_polynomial p deg using 1
  exact funext fun x => (inj.extend_apply f _ x).symm

theorem binary_cover {A : B → Finset I}
    (inj : Function.Injective p) (t : B → ℕ)
    (pos : 0 < r) (many : ∀ i, ∃ U : Finset B, #U = r ∧ ∀ b ∈ U, i ∈ A b)
    (low : ∀ b, power (bits K (view p (A b))) (t b+1) ≤ power (bits K p) (t b)) :
    Fintype.card X ^ r ≤ ∏ b, volume (A b) (t b) := by
  have cap := cover_cutoff (fun i x => bit K i (p x)) (Fintype.card I) t pos many
    (by intro b; rw [view_bits]; exact low b)
  change finrank K (power (bits K p) _) ^ r ≤ _ at cap
  rw [enough K inj,finrank_top,finrank_pi] at cap
  refine cap.trans (prod_le_prod' ?_)
  intro b _
  rw [view_bits]
  have le := bit_rank K (view p (A b)) (t b)
  rw [Fintype.card_subtype] at le
  exact le

end Mettapedia.Combinatorics.WitnessRigidity.Graded
