import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportCancel

/-!
# Disjoint witnesses for simultaneous tests with directed triangle prices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {X I : Type*} [Fintype X] [Fintype I] {p q : X → ℝ} {d : I → X → X → ℝ}

omit [Fintype X] in
theorem miss_triangle {Z : Type*} (f : X → Z) : Triangle (miss f f) := by
  refine ⟨fun x => by simp [miss],?_⟩
  intro x y z
  unfold miss
  split_ifs <;> norm_num1
  all_goals grind

omit [Fintype X] in
theorem price_triangle (hd : ∀ i, Triangle (d i)) : Triangle (price d) := by
  constructor
  · intro x
    exact sum_eq_zero fun i _ => by rw [(hd i).1,mul_zero]
  intro x y z
  simp only [price,total,one_mul,← sum_add_distrib]
  exact sum_le_sum fun i _ => (hd i).2 x y z

def Apart (p q : X → ℝ) : Prop := ∀ x, 0 < p x → 0 < q x → False

omit [Fintype X] in
theorem apart_rest (p q : X → ℝ) (t : ℝ) :
    Apart (rest p (p ⊓ q) t) (rest q (p ⊓ q) t) := by
  intro x
  rcases le_total (p x) (q x) with h|h
  · simp [rest,min_eq_left h]
  simp [rest,min_eq_right h]

theorem rest_live {t : ℝ} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (ht : 0 < t) :
    live (rest p w t) ⊆ live p := by
  intro x hx
  have hn := (mem_filter.mp hx).2
  change 0 < t⁻¹ * (p x - w x) at hn
  exact mem_filter.mpr ⟨mem_univ _,(hw x).trans_lt
    (sub_pos.mp (pos_of_mul_pos_right hn (by positivity)))⟩

theorem disjoint_witness (hp : Law p) (hq : Law q) (hd : ∀ i, Triangle (d i)) :
    saving d p q = 0 ∨
    ∃ r s, Law r ∧ Law s ∧ Apart r s ∧ live r ⊆ live p ∧ live s ⊆ live q ∧
      saving d p q ≤ saving d r s := by
  let w := p ⊓ q
  let t := 1 - ∑ x, w x
  have hw (x) : 0 ≤ w x := le_min (hp.nn x) (hq.nn x)
  by_cases ht : 0 < t
  · right
    let r := rest p w t
    let s := rest q w t
    have hr := rest_law hp (fun x => min_le_left (p x) (q x)) ht rfl
    have hs := rest_law hq (fun x => min_le_right (p x) (q x)) ht rfl
    refine ⟨r,s,hr,hs,apart_rest p q t,rest_live hw ht,rest_live hw ht,?_⟩
    have he (c : X → X → ℝ) (h : Triangle c) : value p q c = t * value r s c :=
      cancel_value hp hq hw (fun _ => le_rfl) ht rfl h
    have heq : saving d p q = t * saving d r s := by
      change value p q (price d) - _ = t * (value r s (price d) - _)
      rw [he _ (price_triangle hd),mul_sub,mul_sum]
      exact congrArg (_ - ·) (sum_congr rfl fun i _ => by rw [he _ (hd i),one_mul,one_mul])
    rw [heq]
    exact mul_le_of_le_one_left (gap_nn hr hs _ (fun _ _ => zero_le_one))
      (sub_le_self _ (sum_nonneg fun x _ => hw x))
  have hs : 1 ≤ ∑ x, w x := le_of_not_gt (fun h => ht (sub_pos.mpr h))
  have eq (a : X → ℝ) (ha : Law a) (hh : ∀ x, w x ≤ a x) : w = a := by
    funext x
    exact (hh x).eq_or_lt.resolve_right fun h => (sum_lt_sum (s := univ)
      (fun z _ => hh z) ⟨x,mem_univ _,h⟩).not_ge (ha.total ▸ hs)
  have he := (eq p hp (fun _ => min_le_left _ _)).symm.trans (eq q hq (fun _ => min_le_right _ _))
  left
  rw [he]
  have hi (i : I) := identical hq (hd i)
  unfold saving gap
  rw [identical hq (price_triangle hd)]
  simp [hi]

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
