import Mettapedia.Combinatorics.WitnessRigidity.SortedPriceCharges
import Mathlib.Tactic.Abel

/-!
# One incomparable pair pays for the deviation from a unary charge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {I K : Type*} {A : I → Type*} [∀ i, LinearOrder (A i)]
variable {R : (∀ i, A i) → Prop} {t : Finset (∀ i, A i)}

noncomputable section

variable {X : Type*} [Lattice X]

def exchange (a b z : X) :=
  if a ≤ z ⊓ b ∨ z ⊓ b ≤ a then [] else [(a,z ⊓ b)]

theorem exchange_legal (h : Stable R) {a b z : ∀ i, A i} (ha : R a) (hb : R b) (hz : R z) :
    Legal R (exchange a b z) := by
  intro d hd
  unfold exchange at hd
  split at hd
  · simp at hd
  · rename_i hn
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨ha,h.meet _ hz _ hb,fun he => hn (.inl he),fun he => hn (.inr he)⟩

theorem exchange_nil {a b z : X} (h : a ≤ b) (hz : z ≤ a ∨ b ≤ z) :
    exchange a b z = [] := by
  apply ite_eq_left
  exact hz.elim (fun h => .inr (inf_le_left.trans h))
    (fun g => .inl (le_inf (h.trans g) h))

variable [AddCommGroup K]

theorem exchange_total (p : X → K) (a b z : X) :
    total p (exchange a b z) = gap p a (z ⊓ b) := by
  unfold exchange
  split
  · rename_i h
    rcases h with h|h
    · simp [total,gap,inf_eq_left.mpr h,sup_eq_right.mpr h]
    · simp [total,gap,inf_eq_right.mpr h,sup_eq_left.mpr h,add_comm]
  · simp [total]

theorem exchange_identity (p : X → K) {a b : X} (h : a ≤ b) (z : X) :
    p (z ⊓ b) - p (z ⊓ a) - total p (exchange a b z) =
      p (a ⊔ (z ⊓ b)) - p a := by
  rw [exchange_total,gap,inf_left_comm a z,inf_eq_left.mpr h]
  abel

variable {a b : ∀ i, A i}

theorem Adjacent.changes (h : Adjacent R a b) : ∃ i, a i < b i := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, b i ≤ a i from h.1.not_ge)
  exact ⟨i,lt_of_not_ge hi⟩

/-- On a cover, one changed coordinate tells which endpoint the join reached. -/
theorem Adjacent.detect (h : Adjacent R a b) (hr : Stable R) {i : I} (hi : a i < b i)
    {z : ∀ i, A i} (hz : R z) :
    a ⊔ (z ⊓ b) = if b i ≤ z i then b else a := by
  have ha := h.2.1
  have hb := h.2.2.1
  have he := h.2.2.2 _ (hr.join _ ha _ (hr.meet _ hz _ hb))
    le_sup_left (sup_le h.1.le inf_le_right)
  split
  · rename_i hle
    apply he.resolve_left
    intro heq
    have hh := congrFun heq i
    rw [Pi.sup_apply,Pi.inf_apply,inf_eq_right.mpr hle,sup_eq_right.mpr hi.le] at hh
    exact hi.ne hh.symm
  · rename_i hn
    apply he.resolve_right
    intro heq
    have hh := congrFun heq i
    rw [Pi.sup_apply,Pi.inf_apply,inf_eq_left.mpr (le_of_not_ge hn)] at hh
    exact (max_lt hi (lt_of_not_ge hn)).ne hh

theorem Adjacent.charge [Fintype I] (h : Adjacent R a b) (hr : Stable R)
    (p : (∀ i, A i) → K) :
    Unary R (fun z => p (z ⊓ b) - p (z ⊓ a) - total p (exchange a b z)) := by
  obtain ⟨i,hi⟩ := h.changes
  refine (Unary.single R i (fun u => if b i ≤ u then p b - p a else 0)).congr ?_
  intro z hz
  rw [exchange_identity p h.1.le,h.detect hr hi hz]
  split <;> simp

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
