import Mettapedia.Combinatorics.WitnessRigidity.SkipLawPair

/-!
# Three-point marginals with arbitrary weights on the exterior
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}
variable {f : Bits I → ℝ}

def accepts (x : Bits I) (S : Finset I) (i : I) (b : Bool) : ℝ :=
  if i ∈ S → b = x i then 1 else 0

def pairPrice (x : Bits I) (S : Finset I) (i j : I) (a b : Bool) :=
  accepts x S i a * accepts x S j b

omit [Fintype I] in
theorem evaluate_local (x : Bits I) (S : Finset I) (i j : I) :
    localMass (1/300) x i j S =
      (299 * pairPrice x S i j false false + pairPrice x S i j true false +
        pairPrice x S i j false true) / 301 := by
  by_cases ha : i ∈ S <;> by_cases hb : j ∈ S <;> cases hx : x i <;> cases hy : x j <;>
    norm_num [localMass,pairPrice,accepts,marginal,ha,hb,hx,hy]

omit [Fintype I] in
theorem pair_test (x y : Bits I) (S : Finset I) (i j : I) (a : ℝ) :
    (if Agrees x y (S ∩ {i,j}) then a else 0) = pairPrice x S i j (y i) (y j) * a := by
  have hh : Agrees x y (S ∩ {i,j}) ↔ (i ∈ S → y i = x i) ∧ (j ∈ S → y j = x j) := by
    constructor
    · exact fun h => ⟨fun hi => h i (by simp [hi]),fun hj => h j (by simp [hj])⟩
    · intro h k hk
      obtain ⟨hs,he⟩ := mem_inter.mp hk
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact h.1 hs
      · exact h.2 hs
  rw [hh,pairPrice,accepts,accepts]
  split_ifs <;> simp_all

theorem Pins.evaluate (h : Pins G F z m) (he : G i j) (g : Bool → Bool → ℝ)
    (f : Bits I → ℝ) :
    (∑ y, g (y i) (y j) * (m y * f y)) =
      g false false * (∑ y, m y * (Quiet i y * (Quiet j y * f y))) +
      g true false * (∑ y, m y * (bit i y * f y)) +
      g false true * (∑ y, m y * (bit j y * f y)) := by
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : m y = 0
  · simp [hy]
  cases hi : y i <;> cases hj : y j <;> simp [hi,hj,Quiet,bit]
  exact ((h.support hy).1 he hi hj).elim

theorem Pins.isolated (h : Pins G F z m) (hi : i ∉ F) (hj : j ∉ F)
    (ho : Available m G i j) (ho' : Available m G j i) (he : G i j) :
    Isolated m i j (1/300) := by
  intro x S f hf
  simp_rw [pair_test]
  rw [h.evaluate he,h.pair_odds hi ho he hf,h.pair_mean hi hj ho ho' he hf,
    h.pair_mean hj hi ho' ho (h.sym _ _ he) (away_flip hf),evaluate_local]
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
