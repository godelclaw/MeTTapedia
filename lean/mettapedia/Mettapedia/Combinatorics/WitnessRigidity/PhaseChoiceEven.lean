import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceOdd
import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceOpposite

/-!
# The quotient prescription works for exactly two even alphabet sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {n m : ℕ} {a : Fin n → ℂ} {q : Fin n → Fin n → ℂ} {i j k : Fin n}
  {α β γ z : ℂ}

theorem quartic : Universal 4 := by
  intro n a ha
  choose t pow good using fun i => orient (ha i)
  have nz (i) := fourth_nonzero (pow i)
  refine ⟨fun i j => -(t i / t j),?_,?_⟩
  · intro i j
    rw [Even.neg_pow (by decide : Even 4),div_pow,pow,pow,div_one]
  intro s ne f hp hsum
  let c (i) := a i * t i
  let g (i) := f i / t i
  have gp (i) (hi : i ∈ s) : g i ^ 4 = 1 := by simp [g,div_pow,hp i hi,pow]
  have zero : ∑ i ∈ s, c i * g i = 0 := by
    refine (sum_congr rfl ?_).trans hsum
    intro i _
    rw [show c i = a i * t i from rfl,show g i = f i / t i from rfl,
      mul_assoc,mul_div_cancel₀ _ (nz i)]
  obtain ⟨i,hi,j,hj,lt,e⟩ := opposite (fun i _ => good i) ne gp zero
  refine ⟨i,hi,j,hj,lt,?_⟩
  have p := (div_eq_iff (nz i)).mp e
  change f i = -(f j / t j) * t i at p
  rw [p,neg_mul,neg_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (f j)]

theorem Universal.down (h : Universal m) (d : n ∣ m) : Universal n := by
  intro k a ha
  obtain ⟨q,_,hit⟩ := h k a ha
  refine ⟨fun i j => if q i j ^ n = 1 then q i j else 1,?_,?_⟩
  · intro i j
    by_cases h : q i j ^ n = 1 <;> simp [h]
  intro s ne f hp zero
  obtain ⟨i,hi,j,hj,lt,e⟩ := hit s ne f (fun i hi => power_dvd (hp i hi) d) zero
  have ok : q i j ^ n = 1 := by
    simpa [e,mul_pow,hp j hj] using hp i hi
  exact ⟨i,hi,j,hj,lt,by simpa only [ite_eq_left ok] using e⟩

theorem even_iff (even : Even m) : Universal m ↔ m = 2 ∨ m = 4 := by
  refine ⟨necessary even,?_⟩
  rintro (rfl | rfl)
  · exact quartic.down (by decide)
  exact quartic

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
