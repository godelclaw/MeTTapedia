import Mettapedia.Combinatorics.WitnessRigidity.PathRepairClock

/-!
# A bottleneck on the alternating target slice
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


def Near (n : ℕ) (x y : Clock) : Prop :=
  ∃ i ≤ n, (y i - x i).natAbs ≤ 1 ∧ ∀ j ≤ n, j ≠ i → x j = y j

theorem Near.symm (h : Near n x y) : Near n y x := by
  obtain ⟨i,hi,he,ha⟩ := h
  exact ⟨i,hi,by omega,fun j hj hji => (ha j hj hji).symm⟩

theorem congr_bill (h : ∀ j ≤ n, x j = y j) : bill n x = bill n y := by
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [drift,drift,h i (by omega),h (i+1) hi']

theorem saturated (h : x n = target n) (hb : bill n x ≤ radius n) :
    bill n x = radius n := by
  have he := distance n x
  rw [h,sub_self] at he
  simpa using le_antisymm hb (by simpa using he)

theorem parity (a x y z : ℤ) (he : (y-x).natAbs ≤ 1)
    (h : (x-2*a).natAbs + (z-2*x).natAbs = (y-2*a).natAbs + (z-2*y).natAbs) : x = y := by
  by_contra hx
  omega

theorem frozen (h : Near (n+2) x y)
    (ht : x (n+2) = y (n+2)) (hb : bill (n+2) x = bill (n+2) y) :
    x (n+1) = y (n+1) := by
  obtain ⟨i,hi,he,ha⟩ := h
  by_cases h : i = n+1
  · subst i
    have hc (j) (hj : j ≤ n) := ha j (by omega) (by omega)
    rw [bill_next,bill_next,bill_next (n+1) y,bill_next n y,congr_bill hc,hc n le_rfl,ht] at hb
    rw [add_assoc,add_assoc,Nat.add_left_cancel_iff] at hb
    exact parity _ _ _ _ he hb
  exact ha (n+1) (by omega) (Ne.symm h)

def Below (n : ℕ) (x : Clock) :=
  x (n+1) < target (n+1) ∨ (x (n+1) = target (n+1) ∧ 0 < drift x n)

theorem entry (h : Near (n+1) x y) (hx : x (n+1) < target (n+1))
    (ha : bill (n+1) x ≤ radius (n+1)) (hb : bill (n+1) y ≤ radius (n+1)) :
    Below n y := by
  unfold Below
  by_cases hu : y (n+1) < target (n+1)
  · exact Or.inl hu
  obtain ⟨i,hi,he,h⟩ := h
  have hi' : i = n+1 := by
    by_contra hn
    have hh := h (n+1) le_rfl (Ne.symm hn)
    omega
  subst i
  have hh : y (n+1) = target (n+1) := by omega
  have hs := saturated hh hb
  have hc (j) (hj : j ≤ n) := h j (by omega) (by omega)
  rw [bill_next,congr_bill hc,hc n le_rfl] at ha
  rw [bill_next] at hs
  right
  exact ⟨hh,by unfold drift; omega⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
