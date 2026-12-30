import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryPull
import Mettapedia.Combinatorics.WitnessRigidity.LabelAffine

/-!
# A finite family of balanced tests for pairs of input words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {I J R L : Type*} [Fintype I] [Fintype R]
variable {m b k : ℕ} {x y z : Bits I}

abbrev Row (I : Type*) := LabelCover.Seed I (ZMod 2)

def out (w : Row I) (x : Bits I) := decide (LabelCover.label w x = 0)

def same (x y : Bits I) (w : Row I) := decide (out w x = out w y)

theorem same_iff (w : Row I) :
    same x y w = true ↔ LabelCover.label w x - LabelCover.label w y = 0 := by
  have hh (a b : ZMod 2) : decide (a = 0) = decide (b = 0) ↔ a = b := by decide +revert
  simp only [same,out,decide_eq_true_eq,sub_eq_zero,hh]

theorem half (h : x ≠ y) :
    2 * (∑ w, LabelCover.tick (same x y w = true)) = Fintype.card (Row I) := by
  let f (w : Row I) := LabelCover.label w x - LabelCover.label w y
  have ha (u v : Row I) : f (u+v) = f u + f v := by
    unfold f
    rw [LabelCover.label_add,LabelCover.label_add]
    abel
  have hb : Function.Surjective f := by
    intro a
    obtain ⟨w,hw,hy⟩ := LabelCover.label_pair h a 0
    exact ⟨w,by simp [f,hw,hy]⟩
  simp_rw [same_iff]
  simpa only [ZMod.card] using LabelCover.uniform f ha hb 0

def fee (x y : Bits I) (d : Bool) (w : Row I) : ℕ :=
  if same x y w = d then 6 else 4

theorem fair (h : x ≠ y) (d : Bool) : (∑ w, fee x y d w) = 5 * Fintype.card (Row I) := by
  have he (w : Row I) : fee x y true w = 4 + 2 * LabelCover.tick (same x y w = true) := by
    unfold fee
    cases same x y w <;> simp
  have ht : (∑ w, fee x y true w) = 5 * Fintype.card (Row I) := by
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,half h]
    simp
    omega
  cases d
  · have hh (w : Row I) : fee x y false w + fee x y true w = 10 := by
      unfold fee
      cases same x y w <;> decide
    have hu := sum_congr (s₁ := univ) rfl (fun w _ => hh w)
    rw [sum_add_distrib,ht] at hu
    simp only [sum_const,card_univ,smul_eq_mul] at hu
    omega
  · exact ht

theorem product (h : x ≠ y) (d : Bool) (R : Type*) [Fintype R] :
    (∑ u : R → Row I, ∏ r, fee x y d (u r)) =
      5^Fintype.card R * Fintype.card (R → Row I) := by
  rw [← Fintype.prod_sum (fun _ : R => fee x y d)]
  simp [fair h,mul_pow]

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
