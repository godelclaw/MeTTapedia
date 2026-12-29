import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutAssembly

/-!
# A shared message paid once and one local message per test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {x z : Bits I} {S : Finset Y} {a b : ℕ}

/-- The shared message may be computed jointly from the entire input.
Only the exchange implication limits what can be hidden behind a message. -/
def Shared (U : Finset I) (R : Bits I → Y → Prop) (a w : ℕ) :=
  ∃ (g : Bits I → Fin a) (f : Bits I → Y → Fin w), ∀ x z, g x = g z →
    ∀ y, f x y = f z y → (R (splice U x z) y ↔ R z y)

def Determines (R : Bits I → Y → Prop) (S : Finset Y) (P : Bits I → Prop) :=
  ∀ x z, (∀ y ∈ S, R x y ↔ R z y) → (P x ↔ P z)

theorem shared_of_finite {L : Type*} [Fintype L] [Fintype T]
    (g : Bits I → L) (f : Bits I → Y → T)
    (hg : Fintype.card L ≤ a) (hf : Fintype.card T ≤ w)
    (h : ∀ x z, g x = g z → ∀ y, f x y = f z y → (R (splice U x z) y ↔ R z y)) :
    Shared U R a w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card (Fin a) by simpa)
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin w) by simpa)
  exact ⟨e ∘ g,fun x => d ∘ f x,fun x z he y hy =>
    h x z (e.injective he) y (d.injective hy)⟩

theorem Shared.view (h : Shared U R a w) (hs : Determines R S P) :
    View U A P (a*w^S.card) := by
  obtain ⟨g,f,h⟩ := h
  let msg (x : Subtype A) := (g x.val,fun y : ↥S => f x.val y.val)
  apply view_of_finite msg
  · simp
  intro x z he
  apply hs
  intro y hy
  exact h _ _ (congrArg Prod.fst he) y (congrFun (congrArg Prod.snd he) ⟨y,hy⟩)

def Sufficient (R : Bits I → Y → Prop) (P : Bits I → Prop)
    (S : Finset Y) (x : Bits I) :=
  ∀ z, (∀ y ∈ S, R x y ↔ R z y) → P z

theorem sufficient_determined (R : Bits I → Y → Prop) (P : Bits I → Prop) (S : Finset Y) :
    Determines R S (Sufficient R P S) := by
  intro x z he
  exact ⟨fun h t ht => h t (fun y hy => (he y hy).trans (ht y hy)),
    fun h t ht => h t (fun y hy => (he y hy).symm.trans (ht y hy))⟩

theorem Shared.cover [Fintype K] (h : Shared U R a w)
    (hc : ∀ x, P x → ∃ k, Sufficient R P (F k) x) :
    View U P P (a * ∑ k, w^(F k).card) := by
  rw [mul_sum]
  apply view_union (B := fun k => Sufficient R P (F k))
  · exact fun _ => h.view (sufficient_determined _ _ _)
  exact fun x => ⟨hc x,fun ⟨_,hk⟩ => hk x (fun _ _ => Iff.rfl)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
