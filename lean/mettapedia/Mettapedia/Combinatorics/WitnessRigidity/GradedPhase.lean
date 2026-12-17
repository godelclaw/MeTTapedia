import Mettapedia.Combinatorics.WitnessRigidity.GradedBits

/-!
# Fractional bounds for simultaneous multiplicative characters

Each region contributes the volume at half the sum of its length and
its allowed degree, rounded down. A differing degree, phase and set
of coordinates may be used for every region.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

open Observation Access

variable {I X K B : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype X] [Fintype B]
  {p : X → Finset I} {w : I → K} {A : Finset I} {r d t : ℕ}

omit [Fintype I] [Fintype X] in
theorem view_monomial (K : Type*) [Field K] (p : X → Finset I) (A : Finset I)
    (T : Finset A) :
    (fun x => monomial K T (view p A x)) =
      (fun x => monomial K (T.map (Function.Embedding.subtype (· ∈ A))) (p x)) := by
  ext x
  have eq : T ⊆ view p A x ↔ T.map (Function.Embedding.subtype (· ∈ A)) ⊆ p x := by
    constructor
    · intro sub i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_subtype.mp (sub hj)
    exact fun sub _ m => mem_subtype.mpr (sub (mem_map.mpr ⟨_,m,rfl⟩))
  simp [monomial,eq]

omit [Fintype I] [Fintype X] in
theorem phase_cut (ok : ∀ i ∈ A, w i ≠ 0 ∧ w i ≠ 1)
    (low : (fun x => phase w A (p x)) ∈ power (bits K p) d)
    (size : #A+d < 2*(t+1)) :
    power (bits K (view p A)) (t+1) ≤ power (bits K p) t := by
  intro f hf
  obtain ⟨g,deg,eq⟩ := power_bits.mp hf
  rw [funext eq]
  apply deg.degree.test _ (power_law _ _)
  intro U small
  rw [view_monomial]
  let S := U.map (Function.Embedding.subtype (· ∈ A))
  have sz : #S = #U := card_map _
  by_cases h : #S ≤ t
  · exact power_mono h (read_monomial K p S)
  have sub : S ⊆ A := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  obtain ⟨k,hk,u⟩ := phase_excess (S := S) ok low (by rw [inter_eq_left.mpr sub]; omega)
  exact power_mono (by omega) u

theorem phase_cover {A : B → Finset I} {d : B → ℕ} {w : B → I → K}
    (inj : Function.Injective p)
    (pos : 0 < r) (many : ∀ i, ∃ U : Finset B, #U = r ∧ ∀ b ∈ U, i ∈ A b)
    (ok : ∀ b i, i ∈ A b → w b i ≠ 0 ∧ w b i ≠ 1)
    (low : ∀ b, (fun x => phase (w b) (A b) (p x)) ∈ power (bits K p) (d b)) :
    Fintype.card X ^ r ≤ ∏ b, volume (A b) ((#(A b)+d b)/2) :=
  binary_cover inj _ pos many (fun b => phase_cut (ok b) (low b) (by omega))

end Mettapedia.Combinatorics.WitnessRigidity.Graded
