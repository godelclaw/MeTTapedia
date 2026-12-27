import Mettapedia.Computability.PNP.PNPv13JointConditional

/-!
# The least support correction is closed under adding a new gauge read
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Support

open Finset V13Joint Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {m t : ℕ}

variable {s : Mask} {j : Index t} {b : ℝ} {coherent : Prop}
variable {Γ : V13FiniteCoupling (Sample m t)}
variable {δ : V13M4ConcreteGaugeVector m}
variable {Y Z : V13M4ConcretePublic m t} {u v : Prefix m} {J : Finset (Site m)}
variable {γ : V13M4ConcreteGaugeAssignment J}

def note (u : Prefix m) (i : Site m) (b : Bool) : Prefix m :=
  { u with gaugeObservation := Function.update u.gaugeObservation i (some b) }

theorem note_rule {i : Site m} (hu : i ∉ closed u) (b : Bool) (x : Sample m t) :
    v13M4ConcretePrefixConsistent (note u i b) x ↔
      v13M4ConcretePrefixConsistent u x ∧ x.g i = b := by
  have hn : i ∉ raw u := fun h => hu (mem_union_right _ h)
  constructor
  · rintro ⟨hg,hz,hb⟩
    refine ⟨⟨?_,hz,hb⟩,hg i b (by simp [note])⟩
    intro k c h
    have hk : k ≠ i := by
      rintro rfl
      exact hn (by simp [raw,h])
    exact hg k c (by simpa [note,hk] using h)
  · rintro ⟨⟨hg,hz,hb⟩,he⟩
    refine ⟨?_,hz,hb⟩
    intro k c h
    by_cases hk : k = i
    · subst k
      simp [note] at h
      exact he.trans h
    exact hg k c (by simpa [note,hk] using h)

theorem note_support (u : Prefix m) (i : Site m) (b : Bool) :
    closed (note u i b) = insert i (closed u) := by
  unfold closed raw
  simp only [note,v13M4Concrete_observedSupport_update_some,reported,union_insert]

theorem reads (m t : ℕ) : ReadsBits (model closed) () m t := by
  intro u i h b
  refine ⟨note (m := m) u i b,?_,fun z => note_rule (u := u) (i := i) h b z⟩
  intro k hk
  have hh (u : Prefix m) (i k : Site m) (b : Bool) (hc : k ∈ closed (note u i b)) :
      k ∈ closed u ∨ k = i := by
    rw [note_support,mem_insert] at hc
    exact hc.symm
  exact hh u i k b hk

theorem single_tests (Γ : V13FiniteCoupling (Sample m t)) :
    Single (model closed) () m t Γ ↔ GaugeTests (model closed) () m t Γ :=
  single_iff (reads m t)

end Mettapedia.Computability.PNP.V13Support
