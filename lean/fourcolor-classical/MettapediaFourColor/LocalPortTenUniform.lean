import MettapediaFourColor.LocalPortTenSigns

/-!
# Each ordinary pattern occurs on exactly a tenth of the fields

Nine two-term equations identify all ten ordinary counts. A single
positive term forces the middle exceptional count to vanish. The two
remaining equations dispose of the other exceptional counts.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hex
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {S : Finset (W → Ink)}

def counts (S : Finset (W → Ink)) (z : Fin 6 → W) (i : Fin 13) : ℤ :=
  ∑ p ∈ S, ticket (p ∘ z) i

theorem measure (i : Fin 13) : counts S z i =
    ((S.filter fun p => tag (p ∘ z) = i).card : ℤ) := by
  simp only [counts, ticket, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem whole : ∑ i, counts S z i = S.card := by
  unfold counts ticket
  rw [Finset.sum_comm]
  simp

theorem relation (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z))
    (miss : ∀ p ∈ S, uniqueAt (p ∘ z) 0 = 0) (i : Fin 12) :
    rows (counts S z) i = 0 := by
  have v : Valid [(1,cuts i)] := by
    intro t ht
    rw [List.mem_singleton] at ht
    rw [ht]
    exact cuts_valid i
  have eq := sum_zero disk v cl
  simp only [weight,one_mul,add_zero] at eq
  rw [Finset.sum_congr rfl fun p hp => signs (rim p hp) (all p hp) (miss p hp) i] at eq
  fin_cases i <;>
    simpa [rows, Finset.sum_sub_distrib, Finset.sum_add_distrib, counts] using eq

theorem solve {v : Fin 13 → ℤ} (h : ∀ i, rows v i = 0) (i : Fin 13) :
    v i = if i < 10 then v 0 else 0 := by
  have a : v 6 - v 0 = 0 := h 0
  have b : v 6 - v 2 = 0 := h 1
  have c : v 3 - v 2 = 0 := h 2
  have d : v 9 - v 2 = 0 := h 3
  have e : v 6 + v 11 - v 10 - v 7 = 0 := h 4
  have f : v 4 - v 8 = 0 := h 5
  have g : v 1 - v 7 = 0 := h 6
  have j : v 3 - v 7 = 0 := h 7
  have k : v 3 - v 8 = 0 := h 8
  have l : v 11 = 0 := h 9
  have m : v 11 + v 9 - v 8 - v 12 = 0 := h 10
  have n : v 9 - v 5 = 0 := h 11
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceLT, ite_true, ite_false] <;> omega

theorem uniform (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z))
    (miss : ∀ p ∈ S, uniqueAt (p ∘ z) 0 = 0) (i : Fin 13) :
    10 * (S.filter fun p => tag (p ∘ z) = i).card = if i < 10 then S.card else 0 := by
  have eq := solve (relation disk cl rim all miss)
  have size := whole (S := S) (z := z)
  rw [Finset.sum_congr rfl fun i _ => eq i] at size
  rw [← Finset.sum_filter, Finset.sum_const] at size
  have ten : (Finset.univ.filter (fun j : Fin 13 => j < 10)).card = 10 := by decide
  rw [ten,nsmul_eq_mul,Nat.cast_ofNat] at size
  have e := (measure (S := S) (z := z) i).symm.trans (eq i)
  split at e <;> split <;> omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Hex
