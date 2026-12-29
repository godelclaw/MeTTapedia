import Mettapedia.Combinatorics.WitnessRigidity.SkipLawExterior

/-!
# Local balance under stable observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {F S U : Finset I}
variable {m : Bits I → ℝ} {a : ℝ} {x y z : Bits I} {i j : I}

/-- The parameter is the ratio of empty to occupied weights.
Only the local balance equation is needed on unpinned positions. -/
structure Law (G : I → I → Prop) (F : Finset I) (z : Bits I)
    (a : ℝ) (m : Bits I → ℝ) : Prop extends Distribution m where
  sym : ∀ i j, G i j → G j i
  loop : ∀ i, ¬ G i i
  support : ∀ ⦃x⦄, m x ≠ 0 → Legal G x ∧ Agrees z x F
  switch : ∀ ⦃i⦄, i ∉ F → ∀ ⦃x⦄, x i = true → Legal G x → m (toggle i x) = a * m x

theorem Law.flip (h : Law G F z a m) (hi : i ∉ F) (ho : x i = true)
    (hc : m (toggle i x) ≠ 0 → Clear G (toggle i x) i) :
    m (toggle i x) = a * m x := by
  by_cases hh : Legal G x
  · exact h.switch hi ho hh
  have hz : m x = 0 := by by_contra hu;exact hh (h.support hu).1
  rw [hz,mul_zero]
  by_contra hg
  have hl := (h.support hg).1.turn h.sym h.loop (Or.inr (hc hg))
  rw [twice i x] at hl
  exact hh hl

def seed (G : I → I → Prop) (x : Bits I) : ℝ :=
  if Legal G x then ∏ i, if x i then (1:ℝ) else 179 else 0

def source (G : I → I → Prop) (x : Bits I) := seed G x / ∑ y, seed G y

theorem source_law (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) :
    Law G ∅ (fun _ => false) 179 (source G) := by
  have hn (x) : 0 ≤ seed G x := by
    unfold seed
    split
    · exact prod_nonneg fun _ _ => by split <;> norm_num
    · exact le_rfl
  have hp : 0 < ∑ y, seed G y := by
    have hu : Legal G (fun _ => false) := by simp [Legal]
    exact sum_pos' (fun y _ => hn y)
      ⟨fun _ => false,mem_univ _,by simp [seed,hu]⟩
  refine ⟨⟨fun x => div_nonneg (hn _) hp.le,?_⟩,hs,hl,?_,?_⟩
  · simp only [source,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  · intro x hx
    by_cases hg : Legal G x
    · exact ⟨hg,by simp [Agrees]⟩
    · simp [source,seed,hg] at hx
  · intro i _ x ho hx
    have hh := hx.turn hs hl (Or.inl ho)
    have he : (∏ j ∈ univ.erase i, if toggle i x j then (1:ℝ) else 179) =
        ∏ j ∈ univ.erase i, if x j then (1:ℝ) else 179 :=
      prod_congr rfl fun j hj => by rw [toggle_else (mem_erase.mp hj).1]
    simp only [source,seed,hh,hx,ite_true]
    rw [← prod_erase_mul _ _ (mem_univ i),
      ← prod_erase_mul _ (fun j => if x j then (1:ℝ) else 179) (mem_univ i),he]
    simp [ho]
    ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
