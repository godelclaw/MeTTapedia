import Mettapedia.Combinatorics.WitnessRigidity.TriggerClosure

/-!
# Exactly one independent choice per component of minimal forbidden sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

abbrev Node (S : Finset I) (Γ : Finset I → Prop) :=
  {T : Finset I // T ⊆ S ∧ Edge Γ T}

def touches (E F : Node S Γ) := ∃ i ∈ E.val, i ∈ F.val

abbrev Component (S : Finset I) (Γ : Finset I → Prop) := Quot (touches (S := S) (Γ := Γ))

def signs (f : Component S Γ → Bool) (T : Finset I) :=
  if h : T ⊆ S ∧ Edge Γ T then f (Quot.mk _ ⟨T,h⟩) else false

omit [Fintype I] in
theorem consistent (f : Component S Γ → Bool) : Consistent S Γ (signs f) := by
  intro E he he' F hf hf' i hi hj
  simp only [signs,dite_eq_left (And.intro he he'),dite_eq_left (And.intro hf hf')]
  exact congrArg f (Quot.sound ⟨i,hi,hj⟩)

omit [Fintype I] in
theorem Consistent.descend (h : Consistent S Γ σ) :
    ∃ f : Component S Γ → Bool, ∀ T ⊆ S, Edge Γ T → σ T = signs f T := by
  have he (E F : Node S Γ) (he : touches E F) : σ E.val = σ F.val := by
    obtain ⟨i,hi,hj⟩ := he
    exact h _ E.property.1 E.property.2 _ F.property.1 F.property.2 i hi hj
  refine ⟨Quot.lift (fun E : Node S Γ => σ E.val) he,?_⟩
  intro T ht he'
  simp [signs,ht,he']

def family (f : Component S Γ → Bool) : {X : Finset (Pair I) // Sharp S Γ X} :=
  ⟨_,(consistent f).sharp⟩

theorem bijective (S : Finset I) (hn : ¬ Γ ∅) :
    Function.Bijective (family (S := S) (Γ := Γ)) := by
  constructor
  · intro f g h
    have hh := (oriented_iff hn).mp (congrArg Subtype.val h :
      oriented S Γ (signs f) = oriented S Γ (signs g))
    funext c
    induction c using Quot.ind with
    | _ T => simpa [signs,T.property.1,T.property.2] using hh T.val T.property.1 T.property.2
  rintro ⟨X,hx⟩
  obtain ⟨σ,hs,rfl⟩ := (classify hn).mp hx
  obtain ⟨f,hf⟩ := hs.descend
  exact ⟨f,Subtype.ext ((oriented_iff hn).mpr hf).symm⟩

theorem number (S : Finset I) (hn : ¬ Γ ∅) :
    Nat.card {X : Finset (Pair I) // Sharp S Γ X} = 2^Nat.card (Component S Γ) := by
  let _ := Fintype.ofFinite (Component S Γ)
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective S hn))]
  simp [Nat.card_eq_fintype_card]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
