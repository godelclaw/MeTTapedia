import MettapediaFourColor.LocalFourPort

/-!
# Charging a change to the ends of the edited edges

Attach a signed integer to each vertex. The two vertices of the mark
have the same positive height. Every other edge has endpoint sum
between −2 and 2. Interior losses of any one colour cancel.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y i j k l : V} {p q : Sym2 V → Ink} {a : Ink} {d : ℕ} {w : V → ℤ}

structure Gauge (G : SimpleGraph V) (x y : V) (d : ℕ) (w : V → ℤ) : Prop where
  left : w x = d
  right : w y = d
  slope : ∀ i j, G.Adj i j → s(i, j) ≠ s(x, y) →
    -2 ≤ w i + w j ∧ w i + w j ≤ 2

def count (a b : Ink) : ℤ := if b = a then 1 else 0
def difference (a : Ink) (p q : Sym2 V → Ink) (e : Sym2 V) : ℤ :=
  count a (p e) - count a (q e)

def changes (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Sym2 V → Ink) :=
  (G.edgeFinset.filter fun e => p e ≠ q e).card

def loss (G : SimpleGraph V) [DecidableRel G.Adj] (a : Ink)
    (p q : Sym2 V → Ink) (v : V) : ℤ :=
  ∑ e ∈ G.incidenceFinset v, difference a p q e

theorem weight (w : V → ℤ) (i j : V) (ne : i ≠ j) (z : ℤ) :
    (∑ v : V, if v ∈ s(i, j) then w v * z else 0) = (w i + w j) * z := by
  rw [← Finset.sum_filter,show Finset.univ.filter (fun v => v ∈ s(i, j)) =
      ({i,j} : Finset V) by ext; simp [Sym2.mem_iff],Finset.sum_pair ne,add_mul]

theorem total (w : V → ℤ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Ink) (p q : Sym2 V → Ink) :
    (∑ v, w v * loss G a p q v) =
    ∑ e ∈ G.edgeFinset, ∑ v, if v ∈ e then w v * difference a p q e else 0 := by
  simp only [loss,incidenceFinset_eq_filter,Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero]

theorem bound (h : Gauge G x y d w) (a : Ink) (same : p s(x, y) = q s(x, y)) :
    (∑ v, w v * loss G a p q v) ≤ 2 * (changes G p q : ℤ) := by
  simp only [total,changes]
  have two : 2 * ((G.edgeFinset.filter fun e => p e ≠ q e).card : ℤ) =
      ∑ e ∈ G.edgeFinset, if p e ≠ q e then (2 : ℤ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [two]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ hmem
  have e : G.Adj i j := mem_edgeFinset.mp hmem
  rw [weight _ _ _ e.ne]
  by_cases z : p s(i, j) = q s(i, j)
  · simp [difference,z]
  rw [ite_eq_left z]
  have s := h.slope _ _ e (fun b => z (b ▸ same))
  unfold difference count
  split_ifs <;> simp only [mul_zero,mul_neg,mul_one,sub_self,sub_zero,zero_sub] <;> omega

end
end FourColor.Augment.Local.Port.Height
