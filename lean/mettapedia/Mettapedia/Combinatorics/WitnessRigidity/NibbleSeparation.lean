import Mettapedia.Combinatorics.WitnessRigidity.NibbleContrast

/-!
# A constant singleton gap after one round with identical smaller tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] [Fintype X]


def timeScale (k : ℕ) := log 4 / (1/2:ℝ)^(k-1)

omit [Fintype E] [Fintype X] in
theorem time_pos (k : ℕ) : 0 < timeScale k :=
  div_pos (log_pos (by norm_num)) (by positivity)

omit [Fintype E] [Fintype X] in
theorem time_decay (k : ℕ) : decay k (timeScale k) (1/2) = 1/4 := by
  rw [decay,timeScale,div_mul_cancel₀ _ (by positivity),Real.exp_neg,
    Real.exp_log (by norm_num),one_div]

variable [Fintype V]

theorem Regular.free_bound (g : Regular H k D δ) (v : V) :
    survive (step E D (timeScale k) (marks V (1/2))) (advance H free) {v} ≤
      1/8 + timeScale k * loss k δ 0 := by
  have hh := ((free_accurate V k).advance g (time_pos k).le).err
    {v} (by rw [card_singleton]; exact le_max_left ..)
  rw [time_decay,card_singleton,pow_one,zero_add] at hh
  linarith [(abs_le.mp hh).2]

theorem Regular.gap (g : Regular H k D δ) (hg : Apart (links H v)) (hk : 2 ≤ k) :
    survive (step E D (timeScale k) (marks V (1/2))) (advance H free) {v} +
      (1/8 - timeScale k * loss k δ 0) ≤
    survive (step E D (timeScale k) (fair (Color (links H v)))) (advance H silent) {v} := by
  linarith [g.free_bound v,g.protected_lower hg hk (time_pos k).le]

omit [Fintype V] in
theorem apart_of_linear (H : E → Finset V)
    (hh : ∀ v u : V, v ≠ u → (star H v ∩ star H u).card ≤ 1) (v : V) :
    Apart (links H v) := by
  intro S hs T ht hst
  obtain ⟨e,he,rfl⟩ := links_mem.mp hs
  obtain ⟨f,hf,rfl⟩ := links_mem.mp ht
  apply disjoint_left.mpr
  intro u hu hu'
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  obtain ⟨_,hu'⟩ := mem_erase.mp hu'
  have heq : e = f := card_le_one.mp (hh v u hne.symm)
    e (mem_inter.mpr ⟨star_mem.mpr he,star_mem.mpr hu⟩)
    f (mem_inter.mpr ⟨star_mem.mpr hf,star_mem.mpr hu'⟩)
  exact hst (heq ▸ rfl)

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
