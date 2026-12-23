import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportEquality

/-!
# The extreme loss for any number of readings, with varying output types
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


open ObservationLaw

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {Z : I → Type*}

def errors (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (i : I) := miss (f i) (g i)

variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}

def UniqueHit (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (p : X → ℝ) (q : Y → ℝ) :=
  ∀ x y, 0 < p x → 0 < q y → ∀ i j, f i x = g i y → f j x = g j y → i = j

omit [Fintype X] [Fintype Y] in
theorem UniqueHit.lower (h : UniqueHit f g p q) (x : X) (y : Y) (hx : 0 < p x) (hy : 0 < q y) :
    (Fintype.card I : ℝ) - 1 ≤ price (errors f g) x y := by
  simp only [price,total,one_mul,errors]
  by_cases ha : ∃ i, f i x = g i y
  · obtain ⟨i,hi⟩ := ha
    rw [← sum_erase_add _ _ (mem_univ i),show miss (f i) (g i) x y = 0 by simp [miss,hi],add_zero]
    have hn := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    apply le_of_eq
    symm
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun j hj => show miss (f j) (g j) x y = 1 by
      exact ite_eq_right (fun hh => (mem_erase.mp hj).1 (h x y hx hy j i hh hi)))]
    simp [card_erase_of_mem,Nat.cast_sub (show 1 ≤ Fintype.card I from hn)]
  push Not at ha
  simp [miss,ha]

theorem full_saving (hp : Law p) (hq : Law q) (hk : 1 < Fintype.card I) :
    saving (errors f g) p q = (Fintype.card I : ℝ) - 1 ↔
      (∀ i, Equal p q (f i) (g i)) ∧ UniqueHit f g p q := by
  have hd (i) : UnitPrice (errors f g i) := unit_miss (f i) (g i)
  rw [maximum_iff hp hq hd hk]
  constructor
  · rintro ⟨hh,h⟩
    have hu (i) := (value_zero hp hq).mp (hh i)
    refine ⟨hu,?_⟩
    intro x y hx hy i j hi hj
    by_contra hne
    obtain ⟨π,hπ,he,hm⟩ := common_entry hp hq (hu i) hx hy hi
    have ht := cost_lt_one hp hπ (hd j) hm (by simp [errors,miss,hj])
    exact (second_hit hp hq hd hπ (i := i) (j := j) (Ne.symm hne) he ht).ne h
  rintro ⟨hu,h⟩
  have hh (i) : value p q (errors f g i) = 0 := (value_zero hp hq).mpr (hu i)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  obtain ⟨π,hπ,he⟩ := attained hp hq (price (errors f g))
  exact ⟨hh,le_antisymm (by simpa [hh] using choose_one hp hq hd i)
    (he ▸ cost_lower hp hπ h.lower)⟩

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
