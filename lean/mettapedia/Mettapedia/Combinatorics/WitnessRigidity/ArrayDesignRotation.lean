import Mathlib.FieldTheory.Finite.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignEmbedding

/-!
# A cycle of nonzero scalars and its half turn
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {g w z : F}


structure Wheel (e l : ℕ) (g : F) : Prop where
  index : 0 < e
  half : 0 < l
  ne : g ≠ 0
  size : Fintype.card F = e*(2*l)+1
  period : orderOf g = e*(2*l)

theorem Wheel.turn (h : Wheel e l g) : (g^e)^(2*l) = 1 := by
  rw [← pow_mul,← h.period,pow_orderOf_eq_one]

theorem Wheel.distinct (h : Wheel e l g) :
    Set.InjOn (fun i : ℕ => (g^e)^i) ↑(range (2*l)) := by
  intro i hi j hj hh
  dsimp only at hh
  rw [← pow_mul,← pow_mul] at hh
  have ha : e*i < orderOf g := h.period.symm ▸ Nat.mul_lt_mul_of_pos_left
    (mem_range.mp hi) h.index
  have hb : e*j < orderOf g := h.period.symm ▸ Nat.mul_lt_mul_of_pos_left
    (mem_range.mp hj) h.index
  exact Nat.eq_of_mul_eq_mul_left h.index (pow_injOn_Iio_orderOf ha hb hh)

theorem Wheel.opposite (h : Wheel e l g) : (g^e)^l = -1 := by
  have he : ((g^e)^l)^2 = 1 := by rw [← pow_mul,mul_comm l,h.turn]
  refine (sq_eq_one_iff.mp he).resolve_left fun h' => ?_
  have := h.half
  have ht := h.distinct (x₁ := l) (x₂ := 0)
    (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by simp [h'])
  omega

def orbit (l : ℕ) (b w : F) := (range (2*l)).image (fun i => b^i*w)

theorem Wheel.orbit_card (h : Wheel e l g) (hw : w ≠ 0) :
    (orbit l (g^e) w).card = 2*l := by
  rw [orbit,card_image_of_injOn,card_range]
  intro i hi j hj hh
  exact h.distinct hi hj (mul_right_cancel₀ hw hh)

theorem Wheel.orbit_closed (h : Wheel e l g) (i : ℕ) (hz : z ∈ orbit l (g^e) w) :
    (g^e)^i * z ∈ orbit l (g^e) w := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have := h.half
  refine mem_image.mpr ⟨(i+j) % (2*l),mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  rw [← pow_eq_pow_mod _ h.turn, pow_add,mul_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
