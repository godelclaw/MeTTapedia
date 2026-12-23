import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawThreshold

/-!
# What an adaptive inspection can distinguish on a single endpoint

Each value of a disjoint record may omit its own coordinate. Adaptive
leaves are a special case, as are any deterministic postprocessings.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {T U : Type*}

theorem per_record (hp : Law p) (hq : Law q) (h : Deletions p q f g) (a : X → T) (b : Y → T)
    (ht : ∀ t, ∃ i : I, ∀ x y, omitAt i (f x) = omitAt i (g y) → (a x = t ↔ b y = t)) :
    Equal p q a b := by
  intro t
  obtain ⟨i,hi⟩ := ht t
  obtain ⟨π,hπ,ha⟩ := (equal_iff hp.nn hq.nn).mp (h i)
  rw [joint_left_mass hπ,joint_right_mass hπ]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rcases (hπ.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  simp [hi x y (ha x y he)]

/-- A deterministic record has a set of consulted coordinates that
suffices to replay it against any other input. -/
def Replays (a : (∀ i, A i) → T) (Q : T → Finset I) : Prop :=
  ∀ t, ∀ x y : (∀ i, A i), a x = t → (∀ i ∈ Q t, x i = y i) → a y = t

variable [Fintype I]

theorem record_equal (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    {a : (∀ i, A i) → T} {Q : T → Finset I} (ha : Replays a Q)
    (hs : ∀ t, (Q t).card < Fintype.card I) (post : T → U) :
    Equal p q (post ∘ a ∘ f) (post ∘ a ∘ g) := by
  have he : Equal p q (a ∘ f) (a ∘ g) := by
    apply per_record hp hq h
    intro t
    obtain ⟨i,hi⟩ : ∃ i, i ∉ Q t := by
      by_contra! h
      exact (hs t).not_ge (by simpa using card_le_card (show univ ⊆ Q t from fun i _ => h i))
    refine ⟨i,fun x y hxy => ?_⟩
    have hg (j : I) (hj : j ∈ Q t) : f x j = g y j :=
      congrFun hxy ⟨j,fun he => hi (he ▸ hj)⟩
    exact ⟨fun h₀ => ha t _ _ h₀ hg,fun h₁ => ha t _ _ h₁ (fun j hj => (hg j hj).symm)⟩
  obtain ⟨π,hπ,hc⟩ := (equal_iff hp.nn hq.nn).mp he
  exact agree_equal hπ (hc.map post)

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
