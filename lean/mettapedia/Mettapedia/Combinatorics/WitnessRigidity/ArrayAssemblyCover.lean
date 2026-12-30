import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyInternal

/-!
# Row count and joint correctness of the two kinds of tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}

variable [Fintype J] [NeZero s] {H : Schedule G J b r l}

variable (D : Data H n s m w) {g h : G} {j : J} {i a : Fin n} {x : Pt s}

variable [Fintype G] {U : Finset (Finset (Fin n))}


def Separates (V : Finset (Finset I)) :=
  ∀ i j : I, i ≠ j → ∃ A ∈ V, i ∈ A ∧ j ∉ A

theorem Data.separates (hd : D.Distinct) (hn : 2 ≤ n) (hu : CoverTwo U) :
    Separates (D.planes ∪ liftRows G U) := by
  rintro ⟨g,i⟩ ⟨h,a⟩ he
  by_cases hh : g = h
  · subst h
    obtain ⟨A,ha,hA⟩ := D.diff hd g (i := i) (a := a) (fun h => he (Prod.ext rfl h))
    exact ⟨_,mem_union_left _ ha,hA⟩
  obtain ⟨A,ha,hA⟩ := lift_tag hu hn hh i a
  exact ⟨_,mem_union_right _ ha,hA⟩

theorem Data.combine (hs : Good s b) (hc : Capacity b r n s m w u)
    (ht : 2 ≤ t) (hn : n ≤ t*(u/2)) :
    ∃ V : Finset (Finset (G × Fin n)),
      CoverTwo V ∧ (∀ A ∈ V, A.card ≤ u) ∧
      V.card ≤ Fintype.card J*s^2 + Fintype.card G*t.choose 2 ∧
      (D.Distinct → 2 ≤ n → Separates V) := by
  obtain ⟨U,hu,hh,hw⟩ := grouped ht (by omega : 2*(u/2) ≤ u)
    (show Fintype.card (Fin n) ≤ t*(u/2) by simpa using hn)
  refine ⟨_,D.pairs hs hu,?_,?_,fun hd he => D.separates hd he hu⟩
  · intro A ha
    exact (mem_union.mp ha).elim (D.bound hc A) (lift_cap G hw A)
  exact (card_union_le ..).trans (Nat.add_le_add D.count
    ((lift_card G U).trans (Nat.mul_le_mul_left _ hh)))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
