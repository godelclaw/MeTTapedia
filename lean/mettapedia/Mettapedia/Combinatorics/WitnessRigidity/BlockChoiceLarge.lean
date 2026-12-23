import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceSmall

/-!
# A long list can reserve one slot per block
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {x : Data J B} {l : Finset (J × B)} {k : ℕ}
omit [DecidableEq J] [DecidableEq B] in
theorem representatives [Nonempty B] (s : Finset (Site J B)) (h : Fintype.card J ≤ k) :
    ∃ a : Finset (J × B), a.card ≤ k ∧ Spans s a ∧ ∀ j, ∃ b, (j,b) ∈ a := by
  obtain ⟨b⟩ := ‹Nonempty B›
  let e : J ↪ J × B := ⟨fun j => (j,b),fun _ _ h => congrArg Prod.fst h⟩
  have he (j) : ∃ t, (j,t) ∈ univ.map e := ⟨b,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩
  exact ⟨univ.map e,by simpa using h,fun j _ => he j,he⟩

omit [DecidableEq J] [DecidableEq B] in
theorem large [Nonempty B] (hu : Fintype.card J ≤ k)
    (hl : l.card ≤ k) (h : Forces s (fun _ => true) l) : Enough s k := by
  obtain ⟨a,hs,hh,he⟩ := representatives s hu
  have hb := forced_backup h (fun _ => rfl) (fun _ hn => (hn (fun _ => rfl)).elim)
  by_cases hc : .inl () ∈ s
  · exact ⟨⟨a,hs,hh,.inl hc⟩,fun _ => ⟨l,hl,hb⟩⟩
  by_cases hp : ∃ j, Complete s j
  · obtain ⟨j,hj⟩ := hp
    exact both hs hh ⟨j,he j,fun b hu => (hu (hj b)).elim⟩
  push Not at hp
  have ha : OpenRows s (fun _ => true) :=
    fun j => ⟨fun _ => hp j,fun _ _ => rfl⟩
  exact both hl (forced_span h (fun he => (hc he).elim) ha) hb

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
