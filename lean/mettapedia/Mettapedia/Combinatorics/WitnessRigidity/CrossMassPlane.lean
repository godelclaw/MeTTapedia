import Mettapedia.Combinatorics.WitnessRigidity.CrossMassHistory

/-!
# Incidences of affine functions nearly saturate the cubic exponent
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossMass
open Finset
open scoped Classical

variable {A B : Type*}

noncomputable section

namespace Plane
variable {K : Type*} [Field K]

def meets (l x : K × K) := l.1 * x.1 + l.2 = x.2

theorem thin {l m x y : K × K} (ha : meets l x) (hb : meets l y)
    (hc : meets m x) (hd : meets m y) : l = m ∨ x = y := by
  unfold meets at *
  have he : (l.1 - m.1) * (x.1 - y.1) = 0 := by
    linear_combination ha - hb - hc + hd
  rcases mul_eq_zero.mp he with he|he
  · have hh := sub_eq_zero.mp he
    rw [hh] at ha
    exact .inl (Prod.ext hh (add_left_cancel (ha.trans hc.symm)))
  · have hh := sub_eq_zero.mp he
    rw [hh] at ha
    exact .inr (Prod.ext hh (ha.symm.trans hb))

variable [Fintype K]

def freq (K : Type*) [Fintype K] := (Fintype.card K : ℝ)⁻¹
def prob (_x : K × K) := freq K ^ 2
def incidence (l x : K × K) := if meets l x then freq K ^ 4 else 0

theorem unit (K : Type*) [Field K] [Fintype K] :
    (Fintype.card K : ℝ) * freq K = 1 :=
  mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

theorem row (l : K × K) : ∑ x, incidence l x = freq K ^ 3 := by
  rw [Fintype.sum_prod_type]
  have h (a : K) : ∑ b, incidence l (a,b) = freq K ^ 4 := by
    have hh (b : K) : meets l (a,b) ↔ b = l.1 * a + l.2 := eq_comm
    simp [incidence,hh]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,show freq K ^ 4 = freq K * freq K ^ 3 by ring,
    ← mul_assoc,unit,one_mul]

theorem column (x : K × K) : ∑ l, incidence l x = freq K ^ 3 := by
  rw [Fintype.sum_prod_type]
  have h (a : K) : ∑ b, incidence (a,b) x = freq K ^ 4 := by
    have hh (b : K) : meets (a,b) x ↔ b = x.2 - a * x.1 := by
      unfold meets
      rw [eq_sub_iff_add_eq,add_comm b]
    simp [incidence,hh]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,show freq K ^ 4 = freq K * freq K ^ 3 by ring,
    ← mul_assoc,unit,one_mul]

theorem counts (K : Type*) [Field K] [Fintype K] :
    mass (incidence (K := K)) = freq K := by
  simp only [mass,row,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  calc
    _ = ((Fintype.card K : ℝ) * freq K)^2 * freq K := by ring
    _ = _ := by rw [unit,one_pow,one_mul]

theorem probability (K : Type*) [Field K] [Fintype K] :
    Distribution (prob (K := K)) := by
  refine ⟨fun _ => sq_nonneg _,?_⟩
  simp only [prob,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  rw [← sq,← mul_pow,unit,one_pow]

theorem relation (K : Type*) [Field K] [Fintype K] :
    Law meets (incidence (K := K)) ∧ ∀ l x : K × K, incidence l x ≤ prob l * prob x := by
  refine ⟨⟨fun l x => ?_,fun l x h => by by_contra hn; simp [incidence,hn] at h⟩,fun l x => ?_⟩
  · unfold incidence
    split <;> positivity
  · simp only [incidence,prob]
    split
    · exact le_of_eq (by ring)
    · positivity

end Plane

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossMass
