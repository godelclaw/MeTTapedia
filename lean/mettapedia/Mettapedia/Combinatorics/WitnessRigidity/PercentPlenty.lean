import Mettapedia.Combinatorics.WitnessRigidity.PercentDeficit

/-!
# Positive mass of inputs with many live edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipSparse
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {x y z : Bits I}
variable {i j : I} {S T U : Finset I} {m : Bits I → ℝ}

variable {k : ℕ} {u v : I} {side : I → Bool}

theorem Law.live_mean (h : Law G ∅ z 179 m) (hg : Sparse G k) (hk : 0 < k)
    (hs : Across G side) :
    (both G).card * (438 / 1000 : ℝ) ≤ ∑ x, m x * (edges G x).card := by
  let f := fun (p : I × I) (x : Bits I) => Live G x p.1 ∧ Live G x p.2
  have he (x : Bits I) : m x * ((edges G x).card : ℝ) =
      ∑ e ∈ arcs G, keep m (f e) x := by
    rw [edges,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hh : Live G x e.1 ∧ Live G x e.2 <;> simp [keep,f,hh]
  simp_rw [he]
  rw [sum_comm]
  have hu : ∀ p ∈ both G, 438 / 1000 ≤ bulk m (f p) := by
    intro p hp
    obtain ⟨hl,hi,hj⟩ := mem_filter.mp hp
    exact h.live hg hk hs (mem_arcs.mp hl) hi hj
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => Full G p.1 ∧
    Full G p.2) (arcs G)) (fun p _ _ => bulk_pos h.pos (f p)))
  simpa only [sum_const,nsmul_eq_mul,bulk,both] using sum_le_sum hu

def Plenty (G : I → I → Prop) (x : Bits I) :=
  43 * Fintype.card I + 10 * ones x ≤ (edges G x).card

theorem Law.plenty_upper (h : Law G ∅ z 179 m) (hd : ∀ i, (nb G i).card ≤ 100) :
    (∑ x, m x * (edges G x).card) ≤
      43 * (Fintype.card I : ℝ) + 10 * (∑ x, m x * (SkipLaw.ones x : ℝ)) +
        100 * Fintype.card I * bulk m (Plenty G) := by
  have he : 43 * (Fintype.card I : ℝ) = ∑ x, 43 * Fintype.card I * m x := by rw [← mul_sum,h.total,mul_one]
  conv_rhs => lhs;lhs;rw [he]
  simp only [bulk,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hx := h.pos x
  by_cases ht : Plenty G x
  · have hh : (edges G x).card ≤ 100 * Fintype.card I :=
      (card_filter_le _ _).trans (arc_limit hd)
    have hu : ((edges G x).card : ℝ) ≤ 100 * Fintype.card I := by exact_mod_cast hh
    simp only [keep,ht,ite_true]
    nlinarith [mul_le_mul_of_nonneg_left hu hx, mul_nonneg hx (Nat.cast_nonneg (SkipLaw.ones x) (α := ℝ)),
      mul_nonneg hx (Nat.cast_nonneg (Fintype.card I) (α := ℝ))]
  · have hh := le_of_not_ge ht
    have hu : ((edges G x).card : ℝ) ≤ 43 * Fintype.card I + 10 * (SkipLaw.ones x : ℝ) := by
      exact_mod_cast hh
    simp only [keep,ht,ite_false]
    nlinarith [mul_le_mul_of_nonneg_left hu hx]

theorem plenty (hg : Sparse G k) (hk : 0 < k) (hs : Across G side) (hr : Rich G)
    (hn : 0 < Fintype.card I) : 1 / 200 ≤ bulk (source G) (Plenty G) := by
  have h := source_law hg.sym (fun i hi => hs i i hi rfl)
  have he : 9999 * (Fintype.card I : ℝ) ≤ 100 * (both G).card := by exact_mod_cast many hg hr
  have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hp
  linarith only [h.live_mean hg hk hs,h.plenty_upper hg.degree,h.ones,he,hp]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
