import Mettapedia.Combinatorics.WitnessRigidity.NibbleInvariant
import Mettapedia.Combinatorics.WitnessRigidity.NibbleProtected

/-!
# Two laws that agree on all tests below the union of two links
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable {G : Finset (Finset V)} {r : ℕ}


variable [Fintype V]

def free (u : V → Bool) := univ.filter (fun v => u v = true)

theorem free_survival (S : Finset V) :
    survive (marks V (1/2)) free S = (1/2)^S.card := by
  have he (u : V → Bool) : S ⊆ free u ↔ ∀ v ∈ S, u v = true := by
    simp [subset_iff,free]
  simp_rw [survive,he,fixed_bits]
  rfl

theorem free_accurate (V : Type) [Fintype V] (k : ℕ) :
    Accurate (marks V (1/2)) free k (1/2) 0 :=
  ⟨marks_law V (by norm_num) (by norm_num),by norm_num,by norm_num,le_rfl,
    fun S _ => by rw [free_survival,sub_self,abs_zero]⟩

variable [Fintype E]

theorem Regular.contrast (g : Regular H k D δ) (hg : Apart (links H v))
    (hs : S.card < 2*(k-1)) :
    survive (fair (Color (links H v))) silent S =
      survive (marks V (1/2)) free S := by
  rw [hg.marginal (g.link_width v) hs,free_survival]

theorem Regular.protected_lower (g : Regular H k D δ) (hg : Apart (links H v)) (hk : 2 ≤ k)
    (hp : 0 ≤ ε) :
    1/4 ≤ survive (step E D ε (fair (Color (links H v)))) (advance H silent) {v} := by
  rw [← hg.quarter (g.link_width v) (by omega) (links_avoid H v),survive,step,tensor_mean]
  apply mean_mono (fair_law _)
  intro x
  have hm := marks_law E (chance_nn g.pos hp) (chance_one _ _)
  apply le_trans (mean_const hm _).symm.le
  apply mean_mono hm
  intro u
  by_cases h : phase x ≠ 0 ∧ v ∈ silent x
  · rw [hit_true h]
    exact (hit_true (singleton_subset_iff.mpr (protected_center h.1 h.2 u))).ge
  rw [hit_false h]
  exact hit_nonneg _

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
