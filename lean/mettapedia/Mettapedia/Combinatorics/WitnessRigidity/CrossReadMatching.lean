import Mettapedia.Combinatorics.WitnessRigidity.CrossReadEdges

/-!
# The cost of crossing a matching despite adaptive skips
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}
variable [Fintype I] [Fintype A] [Fintype B] {C : ℝ}
variable {J : Type*} [Fintype J] {u v c : Bits I → J → I} {m : Bits I → ℝ} {q t : ℝ}

theorem Slice.matching (h : Slice edge L R E p s w)
    (hc : Costed p s w C) (hs : Separate L R E)
    (hm : Distribution m) (hw : ∀ x, w x ≤ m x)
    (ht : 0 ≤ t)
    (hmat : ∀ x, w x ≠ 0 → Matching edge L R (p x) (s x) (u x) (v x) ∧
      ∀ j, Chance m (u x j) (v x j) t ∧ Chance m (v x j) (u x j) t) :
    (∑ x, w x)^3 ≤ C ^ 2 * t ^ Fintype.card J := by
  apply h.density hc (pow_nonneg ht _)
  intro x hx
  obtain ⟨hg,hf⟩ := hmat x hx
  refine ⟨fun y => m y * ∏ j, test L R E p s w x (u x) (v x) j y,?_,?_,?_⟩
  · intro y
    exact mul_nonneg (hm.pos y) (prod_nonneg fun _ _ => zero_pos _ _ _ _)
  · intro y hy
    have hh : (∏ j, test L R E p s w x (u x) (v x) j y) = 1 :=
      prod_eq_one fun j _ => h.zero hs hy (hg.left j) (hg.right j) (hg.arcs j)
    dsimp only
    rw [hh,mul_one]
    exact hw y
  · exact (hg.cost hm ht E w hf univ).trans_eq (by rw [card_univ])

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
