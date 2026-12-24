import MettapediaFourColor.LocalPortTileHeat

/-!
# Counting both incidences at an unpaid five

An unpaid five needs at least one adjacent six. If both neighbours
are sixes, count both. A six can meet at most one such demand
unless it has unpaid fives on both sides. Count the same incidences
in the two cyclic directions. No bound on the rim size is needed.
-/

namespace FourColor.Augment.Local.Port.Wheel.Tile
open Mettapedia.GraphTheory.FourColor EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {p t w : Index n → ℕ}

def unpaid (p w : Index n → ℕ) (i : Index n) : ℕ :=
  if p i = 5 ∧ w i = 0 then 1 else 0

def double (p w : Index n → ℕ) (i : Index n) : ℕ :=
  if unpaid p w i = 1 ∧ p (i-1) = 6 ∧ p (i+1) = 6 then 1 else 0

def gate (p w : Index n → ℕ) (i : Index n) : ℕ :=
  if p i = 6 ∧ unpaid p w (i-1) = 1 ∧ unpaid p w (i+1) = 1 then 1 else 0

theorem demand (b : Tiling p t w) (i : Index n) :
    1 + double p w i ≤ c p i + w i + unpaid p w i * (sixPlace p (i-1) + sixPlace p (i+1)) := by
  by_cases h : p i = 5 ∧ w i = 0
  · have l := b.low (i-1)
    have r := b.low (i+1)
    have a := b.all i
    have d := b.pays i
    have e := b.high i h.1
    have one : unpaid p w i = 1 := ite_eq_left h
    simp only [mult,c,h.1,↓reduceIte] at a
    simp only [double,one,one_mul,sixPlace]
    split_ifs at * <;> omega
  have none : unpaid p w i = 0 := ite_eq_right h
  by_cases f : p i = 5
  · have ne : w i ≠ 0 := fun eq => h ⟨f,eq⟩
    simp [double,none,c,f]
    omega
  simp [double,none,c,f]

theorem capacity (i : Index n) :
    sixPlace p i * (unpaid p w (i-1) + unpaid p w (i+1)) + hot p i ≤
      c p i + gate p w i := by
  by_cases h : p i = 6
  · have l : unpaid p w (i-1) ≤ 1 := by unfold unpaid; split <;> omega
    have r : unpaid p w (i+1) ≤ 1 := by unfold unpaid; split <;> omega
    by_cases a : unpaid p w (i-1) = 1 <;> by_cases b : unpaid p w (i+1) = 1 <;>
      simp [sixPlace,h,gate,c,hot,a,b] <;> omega
  simp only [sixPlace,ite_eq_right h,zero_mul,zero_add,hot,c]
  split_ifs <;> omega

theorem edges (a b : Index n → ℕ) :
    (∑ i, a i * (b (i-1) + b (i+1))) = ∑ i, b i * (a (i-1) + a (i+1)) := by
  have h (u v : Index n → ℕ) :
      (∑ i, u i * v (i-1)) = ∑ i, v i * u (i+1) := by
    simpa only [sub_add_cancel,mul_comm] using shift (fun i => v i * u (i+1))
  simp only [mul_add,Finset.sum_add_distrib,h a b,h b a]
  exact add_comm _ _

theorem openings (b : Tiling p t w) :
    n + 5 + (∑ i, hot p i) + (∑ i, double p w i) ≤
      2 * (∑ i, c p i) + (∑ i, w i) + (∑ i, gate p w i) := by
  have l := Finset.sum_le_sum (s := Finset.univ) fun i _ => demand b i
  have r := Finset.sum_le_sum (s := Finset.univ) fun i _ => capacity (p := p) (w := w) i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    show Fintype.card (Index n) = n+5 from Fintype.card_fin _,
    edges (unpaid p w) (sixPlace p)] at l r
  omega

end
end FourColor.Augment.Local.Port.Wheel.Tile
