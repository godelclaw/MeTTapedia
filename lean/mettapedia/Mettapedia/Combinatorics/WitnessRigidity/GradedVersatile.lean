import Mettapedia.Combinatorics.WitnessRigidity.GradedBits

/-!
# Simultaneous interpolation through local tests

If allowing a target as a single extra factor reduces interpolation
to degree m on its own bits, a global degree-d realization bounds that
view by the volume at m+d. This includes the usual versatility
hypothesis for odd blocks, without requiring unique interpolation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

open Observation Access

variable {I X K B : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype X] [Fintype B]
  {p : X → Finset I} {r d m : ℕ}

def Splits (h : Finset I → K) (m : ℕ) :=
  ∀ f : Finset I → K, ∃ a b, DegreeLE a m ∧ DegreeLE b m ∧
    ∀ x, f x = a x + h x * b x

def majority (K : Type*) [Field K] (m : ℕ) (x : Finset I) : K :=
  if #x ≤ m then 0 else 1

theorem interpolate_small (f : Finset I → K) (m : ℕ) :
    ∃ a, DegreeLE a m ∧ ∀ x, #x ≤ m → f x = a x := by
  obtain ⟨a,deg,eq⟩ := power_bits.mp (ball_interpolation (fun x : Ball I m => f x.val))
  exact ⟨a,deg.degree,fun x h => eq ⟨x,h⟩⟩

theorem majority_splits (K : Type*) [Field K] (small : Fintype.card I ≤ 2*m+1) :
    Splits (majority (I := I) K m) m := by
  intro f
  obtain ⟨a,da,lo⟩ := interpolate_small f m
  obtain ⟨b,db,hi⟩ := interpolate_small (fun x => f xᶜ - a xᶜ) m
  have inv (i : I) : (fun x : Finset I => bit K i xᶜ) ∈ power (bits K id) 1 := by
    convert Submodule.sub_mem _ (constant 1) (read_bit K (id : Finset I → _) i) using 1
    ext x
    by_cases h : i ∈ x <;> simp [bit,h]
  refine ⟨a,fun x => b xᶜ,da,power_id.mp ?_,fun x => ?_⟩
  · have read := pullback (W := bits K id) (e := 1) (fun x : Finset I => xᶜ)
      (by rintro _ ⟨i,rfl⟩; exact inv i) (power_id.mpr db)
    rwa [mul_one] at read
  by_cases l : #x ≤ m
  · simpa [majority,l] using lo x l
  have e := hi xᶜ (by rw [card_compl]; omega)
  simp only [compl_compl] at e
  simp [majority,l,← e]

omit [Fintype X] in
theorem split_cut {A : Finset I} {h : Finset A → K}
    (split : Splits h m) (low : (fun x => h (view p A x)) ∈ power (bits K p) d) :
    power (bits K (view p A)) (d+m+1) ≤ power (bits K p) (d+m) := by
  intro f hf
  obtain ⟨g,_,eq⟩ := power_bits.mp hf
  obtain ⟨a,b,da,db,z⟩ := split g
  simp_rw [funext eq,z]
  exact Submodule.add_mem _ (power_mono (Nat.le_add_left _ d)
    (view_sub K p A _ (read_polynomial _ da)))
    (multiply low (view_sub K p A _ (read_polynomial _ db)))

theorem split_cover {A : B → Finset I} {h : ∀ b, Finset (A b) → K} {d m : B → ℕ}
    (inj : Function.Injective p)
    (pos : 0 < r) (many : ∀ i, ∃ U : Finset B, #U = r ∧ ∀ b ∈ U, i ∈ A b)
    (split : ∀ b, Splits (h b) (m b))
    (low : ∀ b, (fun x => h b (view p (A b) x)) ∈ power (bits K p) (d b)) :
    Fintype.card X ^ r ≤ ∏ b, volume (A b) (d b + m b) :=
  binary_cover inj _ pos many (fun b => split_cut (split b) (low b))

theorem majority_cover {A : B → Finset I} {d m : B → ℕ}
    (inj : Function.Injective p)
    (pos : 0 < r) (many : ∀ i, ∃ U : Finset B, #U = r ∧ ∀ b ∈ U, i ∈ A b)
    (size : ∀ b, #(A b) ≤ 2*m b+1)
    (low : ∀ b, (fun x => majority K (m b) (view p (A b) x)) ∈ power (bits K p) (d b)) :
    Fintype.card X ^ r ≤ ∏ b, volume (A b) (d b + m b) :=
  split_cover inj pos many (fun b => majority_splits K (by simpa using size b)) low

end Mettapedia.Combinatorics.WitnessRigidity.Graded
