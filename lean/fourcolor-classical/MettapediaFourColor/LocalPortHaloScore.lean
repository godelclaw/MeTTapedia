import MettapediaFourColor.LocalPortHaloCharge

/-!
# Conservation of the two charges

Each half of the closed band has one rim of degree seven, two
rows of degree five, three rows of degree six and its own pole.
The choice X, R, pole has size 2n+1 and incidence 11n per half.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {w : Place I → ℕ}
variable [Fintype I]

def row (w : Place I → ℕ) (f : I → Place I) := ∑ i, w (f i)

def score (d : Bool) (w : Place I → ℕ) :=
  if d then 7 * row w u + 5 * (row w x + row w r) +
    6 * (row w y + row w q + row w c) + Fintype.card I * w pole
  else row w u + row w x + row w r + row w y + row w q + row w c + w pole

def tip (d : Bool) (w : Place I → ℕ) :=
  if d then 4 * (Fintype.card I * w pole) + 8 * row w c else 4 * w pole

def limit (d : Bool) (I : Type) [Fintype I] := if d then 4 * Fintype.card I else 4

def price (d : Bool) : ℕ := if d then 20 else 4

theorem standard_score (d : Bool) :
    score d (center : Place I → ℕ) = if d then 11 * Fintype.card I else 2 * Fintype.card I + 1 := by
  cases d <;> simp [score,row,center] <;> omega

theorem conservation (s : Equiv.Perm I) (w : Place I → ℕ) (d : Bool) :
    4 * score d w =
      (∑ i, faceCharge d s w i) + (∑ i, backCharge d s w i) + tip d w := by
  have shift (f : I → Place I) : (∑ i, w (f (s i))) = ∑ i, w (f i) :=
    Equiv.sum_comp s (fun j => w (f j))
  cases d <;>
    simp only [score, row, Bool.false_eq_true, ite_false, ite_true, tip,
      faceCharge, backCharge, Finset.sum_add_distrib, ← Finset.mul_sum, shift] <;> omega

theorem budget (d : Bool) :
    4 * score d (center : Place I → ℕ) =
      (∑ _ : I, price d) + (∑ _ : I, price d) + limit d I := by
  rw [standard_score]
  cases d <;> simp [price,limit] <;> omega

theorem Picks.cycle (h : Picks s w) : 2 * row w c ≤ Fintype.card I := by
  have b : (∑ i, (w (c i) + w (c (s i)))) ≤ ∑ _ : I, 1 :=
    Finset.sum_le_sum (fun i _ => h (.cc i))
  have eq : (∑ i, w (c (s i))) = row w c := Equiv.sum_comp s (fun j => w (c j))
  rw [Finset.sum_add_distrib,eq,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at b
  rw [two_mul]
  exact b

theorem Picks.end_bound [Nonempty I] (h : Picks s w) (d : Bool) : tip d w ≤ limit d I := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have e := h (.pc i)
  by_cases a : w pole = 0
  · have b := h.cycle
    cases d <;> simp [tip,limit,a]
    omega
  have b : w pole = 1 := by omega
  have z : row w c = 0 := Finset.sum_eq_zero (fun j _ => by have := h (.pc j); omega)
  cases d <;> simp [tip,limit,b,z]
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
