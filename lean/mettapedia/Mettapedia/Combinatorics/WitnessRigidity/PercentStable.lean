import Mettapedia.Combinatorics.WitnessRigidity.PercentLaw

/-!
# Pinning a stable transcript preserves the balance parameter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {F S U : Finset I}
variable {m : Bits I → ℝ} {a : ℝ} {x y z : Bits I} {i j : I}

def conditioned (m : Bits I → ℝ) (U : Finset I) (y x : Bits I) :=
  keep m (fun u => Agrees y u U) x / cyl m y U

theorem Law.pin_at (h : Law G F z a m) (hy : m y ≠ 0) (hu : F ⊆ U) :
    Law G U y a (PercentRead.conditioned m U y) := by
  have hp : 0 < cyl m y U := by
    refine sum_pos' (fun x _ => ?_) ⟨y,mem_univ _,?_⟩
    · split; exact h.pos _; exact le_rfl
    · rw [ite_eq_left (by simp [Agrees])]
      exact (h.pos y).lt_of_ne (Ne.symm hy)
  refine ⟨⟨fun x => div_nonneg (keep_pos h.pos _ _) hp.le,?_⟩,h.sym,h.loop,?_,?_⟩
  · simp only [PercentRead.conditioned,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  · intro x hx
    by_cases hw : m x = 0
    · simp [PercentRead.conditioned,keep,hw] at hx
    by_cases hg : Agrees y x U
    · exact ⟨(h.support hw).1,hg⟩
    · simp [PercentRead.conditioned,keep,hg] at hx
  · intro i hi x ho hx
    have hh := h.switch (fun hn => hi (hu hn)) ho hx
    simp only [PercentRead.conditioned,keep,agree_toggle hi,hh]
    split <;> ring

theorem Law.pin (h : Law G F z a m)
    {O : Bits I → Finset I} {P : Bits I → Prop}
    (ho : Stable O) (hu : ∀ x, F ⊆ O x) (hb : 0 < bulk m P) :
    ∃ y m', m y ≠ 0 ∧ P y ∧ Law G (O y) y a m' ∧ bulk m P ≤ bulk m' P := by
  obtain ⟨y,hy,hp,hc⟩ := avg_fiber (g := cylinderId O) h.pos hb
  simp_rw [ho.same] at hc
  rw [h.total,one_mul] at hc
  have hn : 0 < cyl m y (O y) := by
    refine sum_pos' (fun x _ => ?_) ⟨y,mem_univ _,?_⟩
    · split; exact h.pos _; exact le_rfl
    · rw [ite_eq_left (by simp [Agrees])]
      exact (h.pos y).lt_of_ne (Ne.symm hy)
  refine ⟨y,_,hy,hp,h.pin_at hy (hu y),?_⟩
  have he : bulk (conditioned m (O y) y) P =
      bulk m (fun x => P x ∧ Agrees y x (O y)) / cyl m y (O y) := by
    simp only [bulk,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases h₁ : P x <;> by_cases h₂ : Agrees y x (O y) <;>
      simp [keep,PercentRead.conditioned,h₁,h₂,div_eq_mul_inv]
  rw [he,le_div_iff₀ hn]
  exact hc

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
