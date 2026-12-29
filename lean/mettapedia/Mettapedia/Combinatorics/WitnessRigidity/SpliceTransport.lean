import Mettapedia.Combinatorics.WitnessRigidity.SpliceCommon

/-!
# Adaptive products of doubly stochastic transports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


variable {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]
variable {T : Type*} [Fintype T]

/-- The row index is the output and the column index the input. -/
structure Transport (D : T → T → K) (u v : T → K) : Prop where
  nonneg : ∀ x y, 0 ≤ D x y
  row : ∀ x, ∑ y, D x y = 1
  column : ∀ y, ∑ x, D x y = 1
  apply : ∀ x, ∑ y, D x y * u y = v x

def Majorizes (u v : T → K) := ∃ D, Transport D u v

theorem Majorizes.refl (u : T → K) : Majorizes u u := by
  refine ⟨fun x y => if y = x then 1 else 0,?_,?_,?_,?_⟩
  · intro x y
    split <;> simp
  all_goals simp


variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)]

variable {B : Type*} [Fintype B] {N : (∀ i, X i) → I → B}
variable {u : ∀ i, C → X i → K} {v : ∀ i, B → X i → K}
variable {D : ∀ i, B → C → X i → X i → K}

def spliceKernel (M : (∀ i, X i) → I → C) (N : (∀ i, X i) → I → B)
    (D : ∀ i, B → C → X i → X i → K) (x y : ∀ i, X i) :=
  ∏ i, D i (N x i) (M y i) (x i) (y i)

theorem transport_splice [Nonempty C] (hm : Resolves M) (hn : Resolves N)
    (hd : ∀ i b c, Transport (D i b c) (u i c) (v i b)) :
    Transport (spliceKernel M N D) (picked M u) (picked N v) := by
  refine ⟨fun _ _ => prod_nonneg fun i _ => (hd i _ _).nonneg _ _,?_,?_,?_⟩
  · intro x
    exact hm.conserve (w := fun i c y => D i (N x i) c (x i) y)
      (fun i c => (hd i _ c).row _)
  · intro y
    exact hn.conserve (w := fun i b x => D i b (M y i) x (y i))
      (fun i b => (hd i b _).column _)
  intro x
  simp only [spliceKernel,picked,← prod_mul_distrib]
  exact hm.common (w := fun i c y => D i (N x i) c (x i) y * u i c y)
    (t := fun i => v i (N x i) (x i)) fun i c => (hd i _ c).apply _

theorem majorizes_splice [Nonempty C] (hm : Resolves M) (hn : Resolves N)
    (hd : ∀ i b c, Majorizes (u i c) (v i b)) :
    Majorizes (picked M u) (picked N v) := by
  unfold Majorizes at hd
  choose D hD using hd
  exact ⟨_,transport_splice hm hn hD⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
