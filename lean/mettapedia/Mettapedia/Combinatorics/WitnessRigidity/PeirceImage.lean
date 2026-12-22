import Mettapedia.Combinatorics.WitnessRigidity.PeirceSplit
import Mettapedia.Combinatorics.WitnessRigidity.PeirceCount

/-!
# A sharp image bound over finite fields of odd characteristic
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} {S : Submodule K V} {x y e : V}

variable [Fintype V] {A B : Submodule K V}

theorem Split.dimension [Fintype K] (d : Split P S A B e) :
    finrank K S = finrank K A + finrank K B := by
  have t := d.count id (fun _ i => i) (fun _ i => i) (fun _ _ _ _ => rfl)
  simp only [image_id,size,← pow_add] at t
  exact Nat.pow_right_injective (Fintype.one_lt_card) t

theorem Split.image (d : Split P S A B e) (h : Laws P) :
    #((points S).image (value P)) =
    #((points A).image (value P)) * #((points B).image (value P)) := by
  apply d.count _ (fun x i => A.add_mem i (d.first i i))
    (fun y j => B.add_mem j (d.second j j))
  intro x i y j
  simp only [map_add,LinearMap.add_apply,h.swap y x,d.mixed h i j]
  abel

variable [Fintype K] [NeZero (2 : K)]

theorem odd_size (K : Type*) [Field K] [Fintype K] [NeZero (2 : K)] :
    3 ≤ Fintype.card K := by
  have a : (1:K) ≠ -1 := by
    intro q
    have r := add_eq_zero_iff_eq_neg.mpr q
    rw [one_add_one_eq_two] at r
    exact two_ne_zero r
  have t := card_le_univ ({(0:K),1,-1} : Finset K)
  rw [card_insert_of_notMem (by simp),card_insert_of_notMem (by simpa using a),
      card_singleton] at t
  exact t

theorem Laws.image (h : Laws P) (c : Closed P S) :
    ((Fintype.card K + 1)/2) ^ finrank K S ≤ #((points S).image (value P)) := by
  induction S using (measure (fun T : Submodule K V => finrank K T)).wf.induction with
  | h S ih =>
    by_cases w : Whole P S
    · exact h.unsplit c w (odd_size K) (by omega)
    obtain ⟨A,B,e,d⟩ := h.decompose c w
    rw [d.image h,d.dimension,pow_add]
    exact Nat.mul_le_mul (ih A (Submodule.finrank_lt_finrank_of_lt d.left) d.first)
      (ih B (Submodule.finrank_lt_finrank_of_lt d.right) d.second)

theorem Laws.full (h : Laws P) :
    ((Fintype.card K + 1)/2) ^ finrank K V ≤ #(univ.image (value P)) := by
  have t := h.image (S := ⊤) (fun _ _ _ _ => Submodule.mem_top)
  simpa [points] using t

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
