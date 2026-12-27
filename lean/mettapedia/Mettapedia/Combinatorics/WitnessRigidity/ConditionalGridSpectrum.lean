import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridBoundary

/-!
# Five possible sets of safe interior thresholds for a conditional event
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

variable {S C : X → Prop} {a b : ℝ}

theorem spectrum (ha : Interior a) :
    Test (cost S C a) ↔ Test (cost S C (1/2)) ∧
      (Switch S C 1 → 1 ≤ 2*a) ∧ (Switch S C (-1) → 2*a ≤ 1) := by
  refine ⟨fun h => ⟨half ha h,lower h,upper ha h⟩,?_⟩
  rintro ⟨h,hl,hu⟩
  apply transfer (same_signs middle ha _ _) _ h
  intro x y he
  rw [rises_iff] at he ⊢
  have hs : Small (change (bit C) x y) ∨ change (bit C) x y = -2 ∨ change (bit C) x y = 2 := by
    unfold Small
    have hh := five C x y
    unfold Five at hh
    tauto
  have hv := five (fun z => S z ∧ C z) x y
  rcases hs with hs|hs|hs
  · exact compare middle ha (five _ _ _) hv (.inl hs) he
  · rw [hs] at he ⊢
    rcases hv with hv|hv|hv|hv|hv <;> rw [hv] at he ⊢ <;>
      first | linarith [ha.2] | linarith [hu ⟨x,y,by linarith,hv⟩]
  · rw [hs] at he ⊢
    rcases hv with hv|hv|hv|hv|hv <;> rw [hv] at he ⊢ <;>
      first | linarith [ha.1] | linarith [hl ⟨x,y,by linarith,hv⟩]

theorem constant (hm : Mild C) (ha : Interior a) (hb : Interior b) :
    Test (cost S C a) ↔ Test (cost S C b) :=
  ⟨shift ha hb (.inl hm),shift hb ha (.inl hm)⟩

theorem automatic (S C : X → Prop) (ha : 1 ≤ a) : Test (cost S C a) := by
  have hn (x) : cost S C a x ≤ 0 := by
    by_cases hc : C x <;> by_cases he : S x <;> simp [cost,bit,hc,he] <;> linarith
  exact fun _ _ _ _ _ ht _ =>
    add_nonpos (add_nonpos (hn _) (hn _)) (mul_nonpos_of_nonneg_of_nonpos ht (hn _))

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
