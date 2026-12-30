import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveBest

/-!
# Optimizing over all references in the stability theorem
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

open Filter
variable {a b : ℝ}


def least (S : Finset I) (F : Finset (Finset I)) (cost : Finset I → Finset (Finset I) → ℕ) :=
  S.powerset.inf' ⟨∅,mem_powerset.mpr (empty_subset _)⟩ fun Z => cost S (shift Z F)

theorem least_attained (S : Finset I) (F : Finset (Finset I))
    (cost : Finset I → Finset (Finset I) → ℕ) :
    ∃ Z ⊆ S, least S F cost = cost S (shift Z F) := by
  obtain ⟨Z,hz,he⟩ := exists_mem_eq_inf' (s := S.powerset)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩ (fun Z => cost S (shift Z F))
  exact ⟨Z,mem_powerset.mp hz,he⟩

theorem least_le (hz : Z ⊆ S) (F : Finset (Finset I))
    (cost : Finset I → Finset (Finset I) → ℕ) :
    least S F cost ≤ cost S (shift Z F) :=
  inf'_le _ (mem_powerset.mpr hz)

theorem least_compared (hf : F ⊆ S.powerset) :
    least S F excess ≤ least S F defect := by
  obtain ⟨Z,hz,he⟩ := least_attained S F defect
  rw [he]
  refine (least_le hz F excess).trans ?_
  have := top_slack (shift_sub hf hz)
  unfold excess
  omega

theorem Down.least_costs (h : Down S G) :
    least S (upper S G) excess = excess S (upper S G) ∧
    least S (upper S G) defect = excess S (upper S G) := by
  have hh := least_compared (upper_in S G)
  have he := least_le (empty_subset S) (upper S G) defect
  rw [shift_zero,h.attains] at he
  obtain ⟨Z,hz,hv⟩ := least_attained S (upper S G) excess
  have := (h.all_centers hz).1
  omega

theorem rebase_zero (hf : F ⊆ S.powerset) :
    least S F excess = 0 ↔ ∃ Z ⊆ S, ∃ R ⊆ S, F = face Z R := by
  constructor
  · intro hn
    obtain ⟨Z,hz,he⟩ := least_attained S F excess
    exact ⟨Z,hz,(shifted_equality hf hz).mp (he.symm.trans hn)⟩
  rintro ⟨Z,hz,hh⟩
  exact Nat.eq_zero_of_le_zero ((least_le hz F _).trans_eq ((shifted_equality hf hz).mpr hh))

theorem face_upper (ha : leading < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} (S : Finset I) (F : Finset (Finset I)),
      S.card = n → F ⊆ S.powerset →
      ∃ Z ⊆ S, ∃ R ⊆ S, (distance F (face Z R) : ℝ) ≤
        a * Real.sqrt n * least S F excess := by
  filter_upwards [uniform_upper ha] with n hh I S F he hf
  obtain ⟨Z,hz,hm⟩ := least_attained S F excess
  obtain ⟨R,hr,hd⟩ := hh S _ he (shift_sub hf hz)
  exact ⟨Z,hz,R,hr,by rwa [shift_distance,hm]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
