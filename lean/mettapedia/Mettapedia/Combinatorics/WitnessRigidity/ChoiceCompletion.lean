import Mathlib.Order.Preorder.Finite
import Mathlib.Order.CompleteLattice.Basic

/-!
# Which future identifications remain possible?

A downwards closed predicate on a join semilattice specifies which
collections of requirements can be imposed simultaneously. We keep the
maximal completions themselves. Their number alone does not determine
which further requirements they can accommodate.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice

variable {A : Type*} [SemilatticeSup A] {a b : A} {ok : A → Prop}

/-- Bennett-style completions, with maximality relative to the specification. -/
def extensions (ok : A → Prop) (a : A) : Set A :=
  {z | Maximal ok z ∧ a ≤ z}

theorem extend_sup (ok : A → Prop) (a b : A) :
    extensions ok (a ⊔ b) = extensions ok a ∩ extensions ok b := by
  ext
  simp only [extensions, Set.mem_ofPred_eq, Set.mem_inter_iff, sup_le_iff]
  tauto

theorem extend_anti (ok : A → Prop) : Antitone (extensions ok) :=
  fun _ _ le _ h => ⟨h.1, le.trans h.2⟩

/-- Every admissible element lies below a maximal one. -/
class HasExtensions (ok : A → Prop) : Prop where
  extend : ∀ {a}, ok a → (extensions ok a).Nonempty

export HasExtensions (extend)

instance (priority := low) finiteExtensions [Finite A] (ok : A → Prop) :
    HasExtensions ok := by
  constructor
  intro a h
  let S := {z | ok z ∧ a ≤ z}
  obtain ⟨z,⟨hz,az⟩,max⟩ := (Set.toFinite S).exists_maximal ⟨a,h,le_rfl⟩
  exact ⟨z,⟨hz,fun _ hy le => max ⟨hy,az.trans le⟩ le⟩,az⟩

variable [HasExtensions ok]

theorem extend_iff (down : ∀ ⦃x y⦄, x ≤ y → ok y → ok x) :
    (extensions ok a).Nonempty ↔ ok a := by
  constructor
  · rintro ⟨z,h,le⟩
    exact down le h.1
  · exact extend

/-- Inclusion of completion sets is exactly comparison in every future test. -/
theorem subset_iff (down : ∀ ⦃x y⦄, x ≤ y → ok y → ok x) :
    extensions ok a ⊆ extensions ok b ↔ ∀ c, ok (a ⊔ c) → ok (b ⊔ c) := by
  constructor
  · intro sub c h
    obtain ⟨z,m,le⟩ := extend h
    exact down (sup_le (sub (show z ∈ extensions ok a from
      ⟨m,le_sup_left.trans le⟩)).2 (le_sup_right.trans le)) m.1
  · rintro h z ⟨m,le⟩
    have e := h z (by rw [sup_eq_right.mpr le]; exact m.1)
    exact ⟨m,le_sup_left.trans (m.2 e le_sup_right)⟩

theorem equal_iff (down : ∀ ⦃x y⦄, x ≤ y → ok y → ok x) :
    extensions ok a = extensions ok b ↔ ∀ c, ok (a ⊔ c) ↔ ok (b ⊔ c) := by
  rw [Set.Subset.antisymm_iff, subset_iff down, subset_iff down]
  exact ⟨fun h c => ⟨h.1 c,h.2 c⟩,fun h => ⟨fun c => (h c).1,fun c => (h c).2⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Choice
