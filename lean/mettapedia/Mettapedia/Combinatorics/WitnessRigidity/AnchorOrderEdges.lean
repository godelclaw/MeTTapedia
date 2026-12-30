import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderClique
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRectangle

/-!
# Ten pairs of letters suffice for every compatible column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open SpokeFit PatternRate
namespace Pentagon

def edge (x : Letter) := ({x,next x} : Finset Letter)

def neighbors (x y : Letter) : Bool := x.1 == y.1 && adj x.1 x.2 y.2

theorem test {x y : Letter} (h : layout.frame.good x y) : neighbors x y = true := by
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.1,h.2⟩

theorem triangle : ∀ x y z : Letter, neighbors x y = true → neighbors x z = true →
    neighbors y z = true → x = y ∨ x = z ∨ y = z := by
  decide +kernel

theorem together : ∀ x y : Letter, neighbors x y = true →
    ∃ z, inside z x = true ∧ inside z y = true := by
  decide +kernel

theorem cliques (S : Finset Letter) (hs : Clique layout.frame.good S) :
    ∃ U ∈ univ.image edge, S ⊆ U := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨_,mem_image_of_mem edge (mem_univ (false,0)),by simp [h]⟩
  by_cases hh : ∀ y ∈ S, x = y
  · refine ⟨_,mem_image_of_mem edge (mem_univ x),fun y hy => ?_⟩
    rw [← hh y hy]
    exact mem_insert_self _ _
  push Not at hh
  obtain ⟨y,hy,hne⟩ := hh
  obtain ⟨z,ha,hb⟩ := together _ _ (test (hs _ hx _ hy))
  refine ⟨_,mem_image_of_mem edge (mem_univ z),fun w hw => ?_⟩
  have he := triangle _ _ _ (test (hs _ hx _ hy)) (test (hs _ hx _ hw)) (test (hs _ hy _ hw))
  rcases he.resolve_left hne with rfl|rfl
  · simpa [inside,edge] using ha
  simpa [inside,edge] using hb

theorem letters : Fintype.card Letter = 10 := by simp [Letter,Point]

theorem large_columns {v : ℝ} (hv : Envelope (alpha (full Letter) large) v) :
    v^T ≤ 200 * 2^T := by
  have hh : Penalty large layout.frame.good T := layout.frame.penalty (by decide) rfl
  have he : (univ.image edge).card ≤ 10 :=
    card_image_le.trans (card_le_univ _ |>.trans_eq letters)
  have hl (S) (hs : S ∈ univ.image edge) : S.card ≤ 2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    simp [edge,different x]
  have hx := hh.cover (by decide) normal_large he (by decide) (by decide : 0 < 2) hl cliques hv
  rw [letters,Nat.cast_mul,Nat.cast_pow] at hx
  push_cast at hx
  exact hx.trans_eq (by rw [← mul_assoc];norm_num only [show (2 : ℝ)*10*10 = 200 by norm_num])

theorem small_colors {r : ℝ} (hr : Rate (cost (full Letter) small) r) :
    4*r^2 ≤ 98 := by
  let e := (finTwoArrowEquiv Letter).symm
  have ht (x y : Pair) : full Pair x y ↔ Power (Fin 2) (full Letter) (e x) (e y) :=
    ⟨fun _ _ => trivial,fun _ => trivial⟩
  have hp (x y : Pair) : pairPrice x y = bill small (e x) (e y) := by
    rw [bill,Fin.sum_univ_two]
    rfl
  have hh := cover.grouped (by decide) normal_small e ht hp hr
  rw [box_card] at hh
  exact_mod_cast hh

end Pentagon
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
