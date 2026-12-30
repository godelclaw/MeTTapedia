import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderExtremes

/-!
# A rank certificate on balanced transitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


open Matrix Priced

variable [Fintype X] {T : X → X → Prop}

theorem delete_column {A : Matrix X X ℚ} {w : X → ℚ} {z : X} (hz : w z = 1)
    (hw : ∀ i, ∑ j : X, A i j * w j = 0) :
    ∃ (U : Matrix X ↥(univ.erase z) ℚ) (V : Matrix ↥(univ.erase z) X ℚ), U * V = A := by
  let f (k j : X) : ℚ := if j = z then -w k else if k = j then 1 else 0
  let U : Matrix X ↥(univ.erase z) ℚ := Matrix.of fun i k => A i k.val
  let V : Matrix ↥(univ.erase z) X ℚ := Matrix.of fun k j => f k.val j
  refine ⟨U,V,?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change ∑ k : ↥(univ.erase z), A i k.val * f k.val j = A i j
  rw [← sum_subtype (univ.erase z) (p := (· ∈ univ.erase z)) (fun _ => Iff.rfl)
    (fun k => A i k * f k j)]
  by_cases hj : j = z
  · subst j
    simp only [f,ite_true,mul_neg,sum_neg_distrib]
    have h := hw i
    rw [← add_sum_erase _ _ (mem_univ z),hz,mul_one] at h
    linarith
  simp [f,hj,mul_ite]

theorem rank_pack {A : Matrix X X ℚ} {w : X → ℚ} {z : X} (hz : w z = 1)
    (hw : ∀ i, ∑ j : X, A i j * w j = 0) (hf : Fits T A)
    (ht : ∀ i, T i i) {S : Finset (Fin n → X)}
    (hs : ∀ x ∈ S, ∀ y ∈ S, Power (Fin n) T x y → x = y) :
    S.card ≤ (Fintype.card X - 1)^n := by
  obtain ⟨U,V,h⟩ := delete_column hz hw
  let f : Fin S.card → ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have ha : Function.Bijective f := Equiv.bijective _
  let g (i) := (f i).val
  have hi : Function.Injective g := fun _ _ he => ha.1 (Subtype.ext he)
  have he : Triangular (repeatTest T n) univ S.card :=
    ⟨g,g,hi,fun _ => mem_univ _,fun _ _ => ht _,fun i j _ h =>
      hi (hs _ (f i).property _ (f j).property h)⟩
  simpa [card_erase_of_mem (mem_univ z)] using power_upper hf U V h he

theorem rank_size {A : Matrix X X ℚ} {w : X → ℚ} {z : X} (hz : w z = 1)
    (hw : ∀ i, ∑ j : X, A i j * w j = 0) (hf : Fits T A)
    (ht : ∀ i, T i i) (h : Refines T (fun _ _ => 0) R c) (n : ℕ) :
    alpha R c n ≤ (n+1)^Fintype.card X * (Fintype.card X - 1)^n := by
  apply (h.size n).trans
  apply Nat.mul_le_mul_left
  obtain ⟨S,hs,es⟩ := maximal T (fun _ _ => 0) n
  rw [← es]
  exact rank_pack hz hw hf ht (fun x hx y hy hr => hs _ hx _ hy ⟨hr,by simp [bill]⟩)
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
