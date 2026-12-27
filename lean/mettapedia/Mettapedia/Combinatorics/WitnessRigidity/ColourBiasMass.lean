import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasCompare

/-!
# Split a family of colourings by the colour at one vertex
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourBias
open Finset DynamicCover Profile
open scoped Classical

variable {V Ω : Type*}

abbrev Family (V : Type*) := (V → Colour) → Prop

def Free (P : Family V) (v : V) :=
  ∀ x y, (∀ w, w ≠ v → x w = y w) → P x → P y

variable [Fintype V] {P Q : Family V} {v u : V} {e : ℝ}

noncomputable def mass (P : Family V) : ℝ := hits P

noncomputable def pin (P : Family V) (v : V) (i : Colour) :=
  mass (fun x => P x ∧ x v = i)

noncomputable def avoid (P : Family V) (v : V) (i : Colour) :=
  mass (fun x => P x ∧ x v ≠ i)

theorem pos (P : Family V) : 0 ≤ mass P := by unfold mass; positivity

theorem equal (h : ∀ x, P x ↔ Q x) : mass P = mass Q := by
  rw [show P = Q from funext fun x => propext (h x)]

theorem partition (P : Family V) (v : V) : ∑ i, pin P v i = mass P := by
  suffices (∑ i : Colour, hits (fun x => P x ∧ x v = i)) = hits P by
    simpa [pin,mass] using congrArg (Nat.cast : ℕ → ℝ) this
  simp only [hits_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

theorem split (P : Family V) (v : V) (i : Colour) :
    pin P v i + avoid P v i = mass P := by
  suffices hits (fun x => P x ∧ x v = i) + hits (fun x => P x ∧ x v ≠ i) = hits P by
    simp [pin,avoid,mass,← Nat.cast_add,this]
  simp only [hits_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases p : P x <;> by_cases q : x v = i <;> simp [p,q]

theorem pair (P : Family V) (v : V) {i j : Colour} (ne : i ≠ j) :
    pin P v i + pin P v j ≤ mass P := by
  rw [← partition P v,← sum_pair ne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pos _)

theorem Free.uniform (h : Free P v) (i j : Colour) : pin P v i = pin P v j := by
  let f := fun (x : V → Colour) (w : V) => if w = v then Equiv.swap i j (x w) else x w
  have inv : Function.Involutive f := by
    intro x; funext w
    by_cases q : w = v <;> simp [f,q]
  have rev (x : V → Colour) : P (f x) ↔ P x := by
    exact ⟨h _ _ (by intro w ne; simp [f,ne]),h _ _ (by intro w ne; simp [f,ne])⟩
  let a := Equiv.ofBijective f inv.bijective
  unfold pin mass
  rw [← hits_perm (fun x => P x ∧ x v = j) a]
  congr 2
  funext x
  have s : f x v = j ↔ x v = i := by
    simpa [f] using (Equiv.swap i j).injective.eq_iff (a := x v) (b := i)
  exact propext (and_congr (rev x).symm s.symm)

theorem Free.three (h : Free P v) (i : Colour) : 3 * pin P v i = mass P := by
  rw [← partition P v]
  calc
    _ = ∑ _ : Colour, pin P v i := by simp
    _ = _ := sum_congr rfl fun j _ => h.uniform i j

end Mettapedia.Combinatorics.WitnessRigidity.ColourBias
