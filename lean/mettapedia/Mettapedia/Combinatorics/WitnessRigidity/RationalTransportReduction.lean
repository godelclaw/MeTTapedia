import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportConvex
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportPinned

/-!
# Any family of plans admits a rigid improvement using only the original edges
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
variable [Nonempty I]

theorem reduce (hu : Plans u w) (c : X → Y → ℝ) (d : I → X → Y → ℝ) :
    ∃ v z, Plans v z ∧ Uses u v ∧ Rigid src dst v left ∧ score c d u w ≤ score c d v z := by
  apply family_induction (fun x y =>
    ∃ v z, Plans v z ∧ Uses u v ∧ Rigid src dst v left ∧ score c d x y ≤ score c d v z)
    across hu
  · intro x y hx hs hk
    exact ⟨x,y,hx,hs,hk,le_rfl⟩
  rintro x y x' y' r s hr hs he hx hx' ⟨v,z,hp,huv,hv,hl⟩ ⟨v',z',hp',huv',hv',hl'⟩
  have hh := convex hx hx' hr hs he c d
  rcases le_total (score c d x y) (score c d x' y') with h|h
  · refine ⟨v',z',hp',huv',hv',hh.trans (le_trans ?_ hl')⟩
    exact (add_le_add_left (mul_le_mul_of_nonneg_left h hr.le) _).trans_eq
      (by rw [← add_mul,he,one_mul])
  refine ⟨v,z,hp,huv,hv,hh.trans (le_trans ?_ hl)⟩
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h hs.le) _).trans_eq
    (by rw [← add_mul,he,one_mul])

theorem gain_le (hu : Plans u w) (c : X → Y → ℝ) (d : I → X → Y → ℝ) :
    score c d u w ≤ gain c d (fst w) (snd w) := by
  obtain ⟨hp,hq⟩ := hu.laws
  exact sub_le_sub_left (sum_le_sum fun i _ => value_le hp hq (hu.joint i) (d i)) _

omit [Nonempty I] in
theorem realize (hp : Law p) (hq : Law q) (c : X → Y → ℝ) (d : I → X → Y → ℝ) :
    ∃ u, Plans u (pair p q) ∧ score c d u (pair p q) = gain c d p q := by
  choose π hj hb using fun i => attained hp hq (d i)
  let v : I × X × Y → ℝ := fun z => π z.1 z.2
  refine ⟨v,plans hp hj,?_⟩
  have hq' : snd (pair p q) = q := by funext y; simp [pair,snd]
  unfold score gain
  rw [hq',show fst (pair p q) = p from rfl]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => hb i)

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
