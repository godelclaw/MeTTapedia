import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor

/-!
# Certificates for preserving the answer after exchanging one side of a cut
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

def splice (U : Finset I) (x z : Bits I) : Bits I := fun i => if i ∈ U then x i else z i

/-- Within the family A, the label of the input suffices to permit exchanging
the coordinates in U between two runs with equal labels. The resulting input
need not belong to A. The predicate is observed on that input as well. -/
def View (U : Finset I) (A P : Bits I → Prop) (w : ℕ) :=
  ∃ msg : Subtype A → Fin w, ∀ x z, msg x = msg z →
    (P (splice U x.val z.val) ↔ P z.val)

theorem view_of_finite [Fintype T] (msg : Subtype A → T) (hc : Fintype.card T ≤ w)
    (h : ∀ x z, msg x = msg z → (P (splice U x.val z.val) ↔ P z.val)) :
    View U A P w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin w) by simpa)
  exact ⟨e ∘ msg,fun x z he => h x z (e.injective he)⟩

theorem View.restrict {B : Bits I → Prop} (h : View U A P w) (hb : ∀ x, B x → A x) :
    View U B P w := by
  obtain ⟨msg,hm⟩ := h
  exact ⟨fun x => msg ⟨x.val,hb _ x.property⟩,fun x z he => hm _ _ he⟩

theorem View.not (h : View U A P w) : View U A (fun x => ¬ P x) w := by
  obtain ⟨msg,hm⟩ := h
  exact ⟨msg,fun x z he => not_congr (hm x z he)⟩

theorem view_pi [Fintype J] {B : J → Bits I → Prop} {c : J → ℕ}
    (h : ∀ j, View U A (B j) (c j))
    (hf : ∀ x : Subtype A, ∀ z : Subtype A,
      (∀ j, B j (splice U x.val z.val) ↔ B j z.val) →
        (P (splice U x.val z.val) ↔ P z.val)) :
    View U A P (∏ j, c j) := by
  choose msg hm using h
  refine view_of_finite (fun x j => msg j x) ?_ (fun x z he => ?_)
  · simp [Fintype.card_pi]
  exact hf x z (fun j => hm j x z (congrFun he j))

structure Fooling (U : Finset I) (P : Bits I → Prop) (f : X → Bits I) : Prop where
  good : ∀ x, P (f x)
  separate : ∀ x z, P (splice U (f x) (f z)) → P (splice U (f z) (f x)) → x = z

theorem Fooling.bound [Fintype X] (h : Fooling U P f) (hv : View U P P w) :
    Fintype.card X ≤ w := by
  obtain ⟨msg,hm⟩ := hv
  let g (x : X) := msg ⟨f x,h.good x⟩
  have hi : Function.Injective g := fun x z he => h.separate x z
    ((hm _ _ he).mpr (h.good z)) ((hm _ _ he.symm).mpr (h.good x))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hi

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
