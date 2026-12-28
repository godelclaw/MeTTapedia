import Mettapedia.Combinatorics.WitnessRigidity.TripleWord

/-!
# A local observation written as a fixed width word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection
open scoped Classical

noncomputable section

variable {V I : Type*} {m : ℕ}

/-- Repeated positions are harmless, and absent positions are filled by
the true constant. Only which raw variables are visible matters. -/
def Observes (s : Slots I V m) (S : I → Finset V) :=
  ∀ i v, (∃ j, s i j = some v) ↔ v ∈ S i

theorem observe (S : I → Finset V) (h : ∀ i, (S i).card ≤ m) :
    ∃ s : Slots I V m, Observes s S := by
  have he (i) : Nonempty (↥(S i) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,Fintype.card_fin] using h i)
  let e (i) := (he i).some
  let s (i) := Function.extend (e i) (fun v => some v.val) (fun _ => none)
  have he' (i) (v : S i) : s i (e i v) = some v.val := (e i).injective.extend_apply _ _ _
  refine ⟨s,fun i v => ⟨?_,fun hv => ⟨_,he' i ⟨v,hv⟩⟩⟩⟩
  rintro ⟨j,hj⟩
  by_cases hu : ∃ t, e i t = j
  · obtain ⟨t,rfl⟩ := hu
    rw [he'] at hj
    exact Option.some.inj hj ▸ t.property
  · simp [s,hu] at hj

theorem Observes.eq_iff {s : Slots I V m} {S : I → Finset V} (h : Observes s S)
    (i : I) (y z : Bits V) : word s y i = word s z i ↔ ∀ v ∈ S i, y v = z v := by
  constructor
  · intro he v hv
    obtain ⟨a,ha⟩ := (h i v).mpr hv
    simpa [word,ha,sample] using congrFun he a
  · intro he
    funext a
    unfold word
    cases ha : s i a with
    | none => rfl
    | some v => exact he v ((h _ _).mp ⟨a,ha⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
