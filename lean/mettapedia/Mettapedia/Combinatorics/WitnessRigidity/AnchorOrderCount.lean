import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFlip
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPrice

/-!
# Minimum palette size and additive contextual costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}

def pricelist (R : X → X → Prop) (n : ℕ) :=
  ∃ f : X → Fin n, Proper R f

theorem finite [Fintype X] (R : X → X → Prop) : ∃ n, pricelist R n :=
  ⟨_,Fintype.equivFin X,fun _ _ _ he => (Fintype.equivFin X).injective he⟩

def number [Fintype X] (R : X → X → Prop) := Nat.find (finite R)

theorem realize [Fintype X] (R : X → X → Prop) : pricelist R (number R) :=
  Nat.find_spec (finite R)

theorem upper [Fintype X] [Fintype K] {f : X → K} (h : Proper R f) :
    number R ≤ Fintype.card K :=
  Nat.find_min' (finite _) ⟨Fintype.equivFin K ∘ f,fun _ _ hr he =>
    h _ _ hr ((Fintype.equivFin K).injective he)⟩

theorem lower [Fintype X] [Nonempty X] (R : X → X → Prop) : 0 < number R := by
  obtain ⟨f,_⟩ := realize R
  exact (f (Classical.arbitrary X)).pos

theorem below [Fintype X] (R : X → X → Prop) : number R ≤ Fintype.card X :=
  upper (f := id) (fun _ _ _ h => h)

theorem mono [Fintype X] {T : X → X → Prop} (ht : ∀ x y, R x y → T x y) :
    number R ≤ number T := by
  obtain ⟨f,h⟩ := realize T
  simpa only [Fintype.card_fin] using upper (R := R) (f := f)
    (fun x y hr => h _ _ (ht x y hr))

theorem menu [Fintype X] [Fintype K] {e : X → Y} (hr : ∀ x, R x x)
    (he : Function.Injective e) :
    (∃ F : K → Finset Y, Anchors R e F) ↔ number R ≤ Fintype.card K := by
  rw [colors_iff hr he]
  constructor
  · exact fun ⟨_,hf⟩ => upper hf
  intro hn
  obtain ⟨f,hf⟩ := realize R
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (number R)) ≤ Fintype.card K by simpa)
  exact ⟨j ∘ f,fun _ _ hr ha => hf _ _ hr (j.injective ha)⟩

def Normal (c : X → X → ℝ) := ∀ x, c x x = 0

def diff (p : X → X → ℝ) (x y : X) := p x y - p x x

theorem normalized (p : X → X → ℝ) : Normal (diff p) := fun _ => sub_self _

def bill (c : X → X → ℝ) {I : Type*} [Fintype I] (x y : I → X) := ∑ i, c (x i) (y i)

def Dangerous (R : X → X → Prop) (c : X → X → ℝ) (I : Type*) [Fintype I] (x y : I → X) :=
  Power I R x y ∧ bill c x y ≤ 0

theorem danger_eq (R : X → X → Prop) (p : X → X → ℝ) (I : Type*) [Fintype I] :
    Dangerous R (diff p) I = Competes (Power I R) (bill p) := by
  funext x y
  simp [Dangerous,diff,bill,Competes,sum_sub_distrib]

def cost [Fintype X] (R : X → X → Prop) (c : X → X → ℝ) (n : ℕ) :=
  number (Dangerous R c (Fin n))

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
