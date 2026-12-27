import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeParent

/-!
# One context reads two imbalances and constrains two parallel edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

abbrev Half (i : I) := {y : Vec I // y i = false}
abbrev Window (I : Type*) := Σ x : Vertex I, Half (pick x)

def test (w : Table I) (z : Window I) : ℝ × ℝ :=
  (left w (pick z.1) z.1.val z.2.val, right w (pick z.1) z.1.val z.2.val)

omit [Fintype I] in
theorem two (w : Table I) (z : Window I) :
    test w z = 0 ↔
      w z.1.val z.2.val = w (parent z.1) (flip (pick z.1) z.2.val) ∧
      w z.1.val (flip (pick z.1) z.2.val) = w (parent z.1) z.2.val := by
  simp only [test,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,left,right,parent]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem enough : (∀ z, test w z = 0) ↔ Fair w := by
  refine ⟨fun h => spans_iff.mp ?_,fun h z => Prod.ext (h _ _ _).1 (h _ _ _).2⟩
  intro x y
  cases he : y (pick x) with
  | false => exact ((two w _).mp (h ⟨x,⟨y,he⟩⟩)).1
  | true =>
    have hu : flip (pick x) y (pick x) = false := by simp [flip_at,he]
    have hh := ((two w _).mp (h ⟨x,⟨flip (pick x) y,hu⟩⟩)).2
    simpa only [twice] using hh

def tests : Table I →ₗ[ℝ] (Window I → ℝ × ℝ) where
  toFun := test
  map_add' w u := by
    funext z
    apply Prod.ext <;> simp [test,left,right] <;> ring
  map_smul' c w := by
    funext z
    apply Prod.ext <;> simp [test,left,right] <;> ring

theorem tests_iff : tests w = 0 ↔ Fair w :=
  (funext_iff).trans enough

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
