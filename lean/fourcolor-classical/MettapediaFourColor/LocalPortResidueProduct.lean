import MettapediaFourColor.LocalPortResidueMoment

/-!
# Comparing the pair and triple counts

The strict inequality reduces to positivity of a constant plus
54 times the product of the three class sizes diminished by one.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I X : Type*} {B : Finset X} {S : Finset I} {f : X → I → K}
  {j k : I}

theorem cube_sum (S : Finset I) (f : I → K) :
    triples S f = ∑ l : K, size S f l * (size S f l * size S f l) := by
  have count (j : I) : ∑ k ∈ S, tie (f j) (f k) = size S f (f j) := by
    simp only [size,tie,Finset.card_filter,eq_comm]
  unfold triples allThree
  simp_rw [← Finset.mul_sum,count,← Finset.sum_mul,count]
  rw [← Finset.sum_fiberwise S f (fun j => size S f (f j) * size S f (f j))]
  refine Finset.sum_congr rfl fun l _ => ?_
  have step j (e : j ∈ S.filter fun j => f j = l) :
      size S f (f j) * size S f (f j) = size S f l * size S f l := by
    rw [(Finset.mem_filter.mp e).2]
  rw [Finset.sum_congr rfl step,Finset.sum_const,smul_eq_mul]
  rfl

theorem positive_gap {l r u m : ℕ} (a : 0 < l) (b : 0 < r) (c : 0 < u)
    (e : m = l + r + u) (size : m = 6 ∨ m = 7) :
    (2*(m+4)+(7*m-17)) * (3*(l*l + r*r + u*u)) <
    18 * (l*(l*l) + r*(r*r) + u*(u*u)) + 12*m + (7*m-17) * (m*(m+2)) := by
  have pos : 0 ≤ ((l : ℤ)-1)*(r-1)*(u-1) := by
    have hl : 0 ≤ (l:ℤ)-1 := by omega
    have hr : 0 ≤ (r:ℤ)-1 := by omega
    have hu : 0 ≤ (u:ℤ)-1 := by omega
    positivity
  have bound : 17 ≤ 7*m := by omega
  zify [bound] at e ⊢
  have extra : 0 < -2*(m:ℤ)^3 + 24*(m:ℤ)^2 - 76*(m:ℤ) + 54 := by
    rcases size with h | h <;> rw [h] <;> norm_num
  rw [e] at extra ⊢
  linarith only [extra,pos]

theorem more {f : I → K} (h : FullRange S f) (small : S.card = 6 ∨ S.card = 7) :
    (2*(S.card+4)+(7*S.card-17)) * (3*mass S f) <
    18 * triples S f + 12*S.card + (7*S.card-17) * (S.card*(S.card+2)) := by
  have eq : S.card = ∑ k : K, size S f k :=
    Finset.card_eq_sum_card_fiberwise (s := S) (f := f) fun _ _ => Finset.mem_univ _
  have pos (k : K) : 0 < size S f k := by
    obtain ⟨j,m,e⟩ := h k
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨m,e⟩⟩
  rw [sum3] at eq
  rw [distribute,sum3,cube_sum,sum3]
  exact positive_gap (pos _) (pos _) (pos _) eq small

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
