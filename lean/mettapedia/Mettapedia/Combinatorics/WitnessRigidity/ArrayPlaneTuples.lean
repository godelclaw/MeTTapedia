import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneTranslate

/-!
# Simultaneously balanced encodings with a prescribed number of columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

variable [NeZero s]


variable {I J : Type} [Fintype I] [Fintype J]


def Balanced (Z : I → J → Piece s d m) :=
  ∀ j : J, ∀ x : Pt s,
    s^2*(univ.filter (fun i => x ∈ (Z i j).val)).card ≤ (Fintype.card I + s^2)*m

omit [NeZero s] in
theorem different_decisions {P : I → Prop} {u v : DecidablePred P} :
    (@Finset.filter I P u univ).card ≤ (@Finset.filter I P v univ).card := by
  rw [Subsingleton.elim u v]

theorem tuples (hn : Fintype.card I ≤ (covers (trace (s := s) d) m).card^Fintype.card J) :
    ∃ Z : I → J → Piece s d m, Function.Injective Z ∧ Balanced Z := by
  have hc : Fintype.card I ≤ Fintype.card (J → Piece s d m) := by
    simpa only [Fintype.card_fun,Piece,Fintype.card_coe] using hn
  obtain ⟨P,hs,hh,hP⟩ := portion shift shift_add shift_zero hc
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_coe] using hh : Fintype.card I ≤ Fintype.card (↥P))
  refine ⟨fun i => (b i).val,fun _ _ h => b.injective (Subtype.ext h),?_⟩
  intro j x
  have he := hs.load shift_inj (fun A => (A j).val)
    (fun t A => move_mem t (A j)) (fun A => Piece.weight (A j)) b x
  rw [pt_card] at he hP
  apply le_trans _ (he.trans (Nat.mul_le_mul_right _ hP))
  apply Nat.mul_le_mul_left
  apply different_decisions

omit [Fintype I] [Fintype J] in
theorem directed {Z : I → J → Piece s d m} (hi : Function.Injective Z)
    {i j : I} (hne : i ≠ j) :
    ∃ u : J, ∃ x ∈ (Z i u).val, x ∉ (Z j u).val := by
  by_contra! h
  apply hne
  apply hi
  funext u
  apply Subtype.ext
  exact eq_of_subset_of_card_le (fun _ hx => h u _ hx)
    ((Piece.weight _).le.trans_eq (Piece.weight _).symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
