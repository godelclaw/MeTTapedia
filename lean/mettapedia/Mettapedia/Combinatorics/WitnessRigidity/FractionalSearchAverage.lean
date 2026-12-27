import Mettapedia.Combinatorics.WitnessRigidity.FractionalSearchProfiles
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Any normalized signed score can be averaged without loss

A finite family of symmetries suffices. For each pair of cells in one
class it must admit a reindexing taking one list of images to the other.
No group structure on the index type is required.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
open Finset
open scoped Classical

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

noncomputable section

variable {B G : Type*} [Fintype B] [Fintype G]

def Normal (legal : Finset B → Prop) (s : B → ℝ) :=
  ∀ A, legal A → (∑ z ∈ A, s z) ≤ 1

structure Symmetry (legal : Finset B → Prop) (id : B → I) (move : G → Equiv.Perm B) : Prop where
  onto : Function.Surjective id
  respects : ∀ g A, legal A → legal (A.image (move g))
  same : ∀ x y, id x = id y → ∃ e : Equiv.Perm G, ∀ g, move g x = move (e g) y

variable {id : B → I} {legal : Finset B → Prop} {move : G → Equiv.Perm B}

omit [Fintype I] in
theorem average [Nonempty G] (a : Symmetry legal id move) {s : B → ℝ} (h : Normal legal s) :
    ∃ u : I → ℝ, Normal legal (fun x => u (id x)) ∧ ∑ x, u (id x) = ∑ x, s x := by
  choose pick hp using a.onto
  let m := (Fintype.card G : ℝ)
  have pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let u := fun i => (∑ g, s (move g (pick i))) / m
  have eq (x) : u (id x) = (∑ g, s (move g x)) / m := by
    obtain ⟨e,he⟩ := a.same (pick (id x)) x (hp _)
    unfold u
    simp_rw [he]
    rw [Equiv.sum_comp e (fun g => s (move g x))]
  have sum_div (f : B → ℝ) (A : Finset B) :
      (∑ x ∈ A, f x) / m = ∑ x ∈ A, f x / m := by simp only [div_eq_mul_inv,sum_mul]
  refine ⟨u,?_,?_⟩
  · intro A hA
    simp_rw [eq]
    rw [← sum_div,sum_comm,div_le_iff₀ pos,one_mul]
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
    · intro g _
      have e := h _ (a.respects g A hA)
      rw [sum_image (move g).injective.injOn] at e
      exact e
    · simp [m]
  · simp_rw [eq]
    rw [← sum_div,sum_comm]
    simp_rw [fun g => Equiv.sum_comp (move g) s]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ pos.ne']

end

end Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
