import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingRoute

/-!
# Balance the orientations to achieve the letter budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {H J E I L V : Type*}

theorem assemble {F : Type*}
    (g : I ≃ H ⊕ J) (h : L ≃ J ⊕ E) (k : L ≃ H ⊕ F)
    (s : Side H J E ≃ V) (t : Side J H F ≃ V)
    (x y : L) (ne : x ≠ y) : ∃ P : Layout I L V, ∀ i, P.Rect i := by
  let g' := g.trans (sumComm H J)
  refine ⟨⟨fun j => (route g h j).trans s,fun j => (route g' k j).trans t,x,y,ne⟩,?_⟩
  intro i
  cases e : g i with
  | inl a =>
    have e' : g' i = .inr a := by rw [show g' i = sumComm H J (g i) by rfl,e]; rfl
    refine ⟨fun b => s (.inl (a,b)),fun z => t (.inr (.inl (a,z))),.inl ?_⟩
    exact fun j b => ⟨congrArg s (route_left _ _ j e b),congrArg t (route_right _ _ j e' b)⟩
  | inr a =>
    have e' : g' i = .inl a := by rw [show g' i = sumComm H J (g i) by rfl,e]; rfl
    refine ⟨fun b => t (.inl (a,b)),fun z => s (.inr (.inl (a,z))),.inr ?_⟩
    exact fun j b => ⟨congrArg s (route_right _ _ j e b),congrArg t (route_left _ _ j e' b)⟩

def Fits (k n : ℕ) := ∃ P : Layout (Fin k) (Fin (n - 2*k)) (Fin n), ∀ i, P.Rect i

theorem construct {k n : ℕ} (two : 2*k+2 ≤ n) (count : 5*k ≤ 2*n) : Fits k n := by
  let a := k/2
  let b := k-a
  let l := n-2*k
  let e := l-b
  let f := l-a
  have bal : a + b = k := by unfold b a; omega
  have eb : b + e = l := by unfold e l b a; omega
  have fa : a + f = l := by unfold f l a; omega
  have total : 2*k+l = n := by unfold l; omega
  let x : Fin l := ⟨0,by unfold l; omega⟩
  let y : Fin l := ⟨1,by unfold l; omega⟩
  refine assemble (H := Fin a) (J := Fin b) (E := Fin e) (F := Fin f)
    (Fintype.equivOfCardEq ?_) (Fintype.equivOfCardEq ?_) (Fintype.equivOfCardEq ?_)
    (Fintype.equivOfCardEq ?_) (Fintype.equivOfCardEq ?_) x y (by simp [x,y])
  all_goals simp only [Side,Tri,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool]
  all_goals omega

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
