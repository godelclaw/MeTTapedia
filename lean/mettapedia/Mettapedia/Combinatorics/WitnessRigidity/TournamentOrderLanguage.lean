import Mettapedia.Combinatorics.WitnessRigidity.TournamentOrderLayout
import Mathlib.Data.Fintype.Powerset

/-!
# A binary witness for the consecutive ones property
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
open Finset
open scoped Classical

variable {A : Type*} {T : A → A → Prop} {s : Finset A} {B : A → Prop}
variable {f g : A → ℕ} {a b c p : A}

noncomputable section

variable {F : (A → Prop) → Prop}

/-- One order, chosen before the block. The family itself may have any size. -/
def Common (F : (A → Prop) → Prop) :=
  ∃ _ord : LinearOrder A, ∀ B, F B → Consecutive B

theorem uniform_lt [Fintype A] [LinearOrder A] (h : Consecutive B) :
    Uniform (· < ·) univ B := by
  intro x _ nx y _ hy z _ hz
  constructor
  · intro l
    exact lt_of_not_ge fun r => nx (h z x y r l.le hz hy)
  · intro l
    exact lt_of_not_ge fun r => nx (h y x z r l.le hy hz)

theorem common_iff [Fintype A] :
    Common F ↔ ∃ T, Tournament T ∧ ∀ B, F B → Uniform T univ B := by
  constructor
  · rintro ⟨ord,h⟩
    refine ⟨(· < ·),⟨lt_irrefl,?_⟩,fun B hb => uniform_lt (h B hb)⟩
    intro x y he
    exact ⟨fun h => h.not_gt,fun h => (le_of_not_gt h).lt_of_ne he⟩
  · rintro ⟨T,ht,h⟩
    obtain ⟨ord,ho⟩ := ht.order
    exact ⟨ord,fun B hb => ho B (h B hb)⟩

/-- A symmetric choice of one input. An outsider has the same choice
of side against every member of a given block. -/
structure Selector (F : (A → Prop) → Prop) (q : A → A → A) : Prop where
  picks : ∀ a b, q a b = a ∨ q a b = b
  comm : ∀ a b, q a b = q b a
  consistent : ∀ B, F B → ∀ x, ¬ B x → ∀ y, B y → ∀ z, B z →
    (q x y = x ↔ q x z = x)

theorem Selector.order [Fintype A] {q : A → A → A} (h : Selector F q) : Common F := by
  let T (a b : A) := a ≠ b ∧ q a b = a
  apply common_iff.mpr
  refine ⟨T,⟨fun _ h => h.1 rfl,?_⟩,?_⟩
  · intro x y ne
    constructor
    · intro a b
      exact ne (a.2.symm.trans ((h.comm x y).trans b.2))
    · intro no
      exact ⟨ne,(h.picks x y).resolve_right fun he =>
        no ⟨ne.symm,(h.comm y x).trans he⟩⟩
  · intro B hb x _ nx y _ by' z _ bz
    have xy : x ≠ y := fun he => nx (he.symm ▸ by')
    have xz : x ≠ z := fun he => nx (he.symm ▸ bz)
    have eq := h.consistent B hb x nx y by' z bz
    exact ⟨fun k => ⟨xz,eq.mp k.2⟩,fun k => ⟨xy,eq.mpr k.2⟩⟩

theorem common_iff_selector [Fintype A] : Common F ↔ ∃ q, Selector F q := by
  refine ⟨?_,fun ⟨_,h⟩ => h.order⟩
  rintro ⟨ord,h⟩
  refine ⟨min,⟨min_choice,min_comm,?_⟩⟩
  intro B hb x nx y hy z hz
  rw [min_eq_left_iff,min_eq_left_iff]
  exact ⟨fun l => le_of_not_gt fun r => nx (h B hb z x y r.le l hz hy),
    fun l => le_of_not_gt fun r => nx (h B hb y x z r.le l hy hz)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
