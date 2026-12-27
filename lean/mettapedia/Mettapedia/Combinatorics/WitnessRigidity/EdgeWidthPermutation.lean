import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthExchange

/-!
# Every vertex at a minimum permutation layer needs one edge per unused letter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K D X Y U V : Type*} [Field K] [Fintype D] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {b : ℕ}

noncomputable section

open CutChain PermutationCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {F : (I → I) → K} {s : Finset I} {i : I}
variable {P : (I → I) → U → K} {A : U → V → I → K} {Q : V → (I → I) → K}
  {out : U → Finset V}

/-- Factor the coefficient function at the transition reading position i,
with positions in s read already. Letters outside this alphabet may be
dropped by restricting every label. -/
def Scan (F : (I → I) → K) (s : Finset I) (i : I) (P : (I → I) → U → K)
    (A : U → V → I → K) (Q : V → (I → I) → K) (out : U → Finset V) :=
  ∀ x j y, F (joinAt s x (Function.update y i j)) =
    ∑ u, P x u * ∑ v ∈ out u, A u v j * Q v y

omit [Fintype V] in
theorem extraction (p : Scan F s i P A Q out) (h : Supported F) (hi : i ∉ s) :
    ∃ (R : Choices s → U → K) (G : Choices s → I → (I → I) → K),
      Layer G R A Q out ∧ Distance G (Fintype.card I - s.card) := by
  choose r e using fun v : Choices s => realize (mem_powersetCard.mp v.property).2.symm
  exact ⟨fun v => P (r v),sample F s i r,fun v j y => p (r v) j y,(samples e h hi).distance⟩

omit [DecidableEq I] in
theorem choice_card (s : Finset I) :
    Fintype.card (Choices s) = (Fintype.card I).choose s.card := by
  unfold Choices
  rw [Fintype.card_coe,card_powersetCard,card_univ]

omit [Fintype V] in
theorem degree (p : Scan F s i P A Q out) (h : Supported F) (hi : i ∉ s)
    (eq : Fintype.card U = (Fintype.card I).choose s.card) (u : U) :
    Fintype.card I - s.card ≤ (out u).card := by
  obtain ⟨_,_,a,b⟩ := extraction p h hi
  exact minimal a b ((choice_card s).trans eq.symm) u

omit [Fintype V] in
theorem layer_cost (p : Scan F s i P A Q out) (h : Supported F) (hi : i ∉ s)
    (eq : Fintype.card U = (Fintype.card I).choose s.card) :
    (Fintype.card I).choose s.card * (Fintype.card I - s.card) ≤ ∑ u, (out u).card := by
  obtain ⟨_,_,a,b⟩ := extraction p h hi
  rw [← choice_card]
  exact total a b ((choice_card s).trans eq.symm)

omit [Fintype V] in
theorem extra (p : Scan F s i P A Q out) (h : Supported F) (hi : i ∉ s)
    {r : ℕ} (size : (Fintype.card I).choose s.card = r+1) :
    (Fintype.card I - s.card) +
      r * ((Fintype.card I - s.card - 1)/(Fintype.card U-r)+1) ≤ ∑ u, (out u).card := by
  obtain ⟨_,_,a,b⟩ := extraction p h hi
  apply tradeoff a b ((choice_card s).trans size)
  have e : 0 < (sᶜ : Finset I).card := card_pos.mpr ⟨i,mem_compl.mpr hi⟩
  rwa [card_compl] at e

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
