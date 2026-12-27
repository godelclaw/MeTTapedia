import Mettapedia.Combinatorics.WitnessRigidity.ThreePointContrast

/-!
# Exact threshold observers automatically measure total mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}

theorem Reads.balance (hf : Reads A f) (h : Exact A) (hx : 0 < f x) (hy : f y < 0) :
    f x + f y = f (x ⊓ y) + f (x ⊔ y) := by
  have hn := opposed (hf.test h) hx hy
  have hg := (hf.mix hf (-1) 0).test h
  have hm := opposed hg (x := y) (y := x) (by simpa) (by simpa)
  simp only [Rises,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,zero_mul,add_zero,
    inf_comm y x,sup_comm y x] at hm hn
  linarith

theorem Reads.modular (hf : Reads A f) (h : Exact A) : Modular f := by
  intro x y
  by_cases hn : x = y
  · simp [hn]
  obtain ⟨g,hg,hx,hy⟩ := h.contrast hn
  let c := max (-f x / g x) (f y / -g y) + 1
  have hx' : -f x < c * g x := (div_lt_iff₀ hx).mp
    (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one)
  have hy' : f y < c * -g y := (div_lt_iff₀ (neg_pos.mpr hy)).mp
    (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)
  have he := (hf.mix hg 1 c).balance h (x := x) (y := y)
    (by change 0 < 1 * f x + c * g x; linarith)
    (by change 1 * f y + c * g y < 0; linarith)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] at he
  linear_combination he - c * hg.balance h hx hy

theorem Exact.modular (h : Exact A) (i : I) : Modular (A i) :=
  (read_row A i).modular h

theorem Exact.cancels (h : Exact A) : Cancels X := by
  intro a b c hl hu
  by_contra hn
  apply h.apart hn zero_le_one
  intro i
  have hh := h.modular i a c
  rw [hl,hu,← h.modular i b c] at hh
  rw [one_mul,add_right_cancel hh]

omit [Lattice X] in
theorem zero_law (hp : ∀ a, 0 ≤ p a) (hs : mean p 1 ≤ 0) : p = 0 := by
  simp [mean] at hs
  ext x
  exact le_antisymm ((single_le_sum (f := p) (fun i _ => hp i) (mem_univ x)).trans hs) (hp x)

theorem Exact.mass (h : Exact A) : MeasuresMass A := by
  intro p q hp hq he
  obtain ⟨r,hr,hs,ho⟩ := exists_sort hq
  have hg (i) := (read_row A i).modular h
  have h₀ : Recorded A p r := fun i => (he i).trans (hs _ (hg i)).symm
  by_cases hz : ∀ i, mean p (A i) = 0
  · have zero (w : X → ℝ) (hw : ∀ a, 0 ≤ w a)
        (hh : ∀ i, mean w (A i) = 0) : w = 0 := by
      obtain ⟨s,hs,hs',ho⟩ := exists_sort hw
      have ht : Recorded A 0 s := by
        intro i
        rw [hs' _ (hg i),hh i]
        simp [mean]
      have hu := (h 1).mpr (Modular.test fun _ _ => rfl)
        (fun _ => le_rfl) hs ho ht (by simp [mean])
      rw [hs' _ (fun _ _ => rfl)] at hu
      exact zero_law hw hu
    rw [zero p hp hz,zero q hq (fun i => (he i).symm.trans (hz i))]
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  have hw (c d : ℝ) (hh : c * mean p (A i) + d * mean p 1 ≤ 0) :
      c * mean p (A i) + d * mean q 1 ≤ 0 := by
    have hu := (h _).mpr ((hg i).center c d).test hp hr ho h₀
      (by rw [mean_center]; exact hh)
    rwa [hs _ ((hg i).center c d),mean_center,← he i] at hu
  have h₁ := hw (mean p 1) (-mean p (A i)) (by linarith)
  have h₂ := hw (-mean p 1) (mean p (A i)) (by linarith)
  exact mul_left_cancel₀ hi (show mean p (A i) * mean p 1 = mean p (A i) * mean q 1 by linarith)

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
