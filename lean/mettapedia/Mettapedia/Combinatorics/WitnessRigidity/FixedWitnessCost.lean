import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessIntersection

/-!
# The exact cost of selecting a single replacement when every entry is available
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}
variable [Fintype X] [Nonempty X]

/-- The order of the arguments is replacement, original. -/
noncomputable def excess (p : W → X → ℝ) (v w : W) :=
  univ.sup' univ_nonempty (gap p w v)

/-- How far x falls short of detecting the largest price difference. -/
noncomputable def loss (p : W → X → ℝ) (w v : W) (x : X) :=
  excess p v w - gap p w v x

noncomputable def penalty (p : W → X → ℝ) (w : W) {d : Finset W} (ne : d.Nonempty) :=
  univ.inf' univ_nonempty fun x => d.sup' ne (fun v => loss p w v x)

theorem gap_le (p : W → X → ℝ) (w v : W) (x : X) : gap p w v x ≤ excess p v w :=
  le_sup' _ (mem_univ _)

theorem excess_le : excess p v w ≤ ε ↔ ∀ x, gap p w v x ≤ ε := by
  simp [excess,sup'_le_iff]

theorem excess_at (p : W → X → ℝ) (w v : W) : ∃ x, excess p v w = gap p w v x := by
  obtain ⟨x,_,e⟩ := exists_mem_eq_sup' univ_nonempty (gap p w v)
  exact ⟨x,e⟩

theorem excess_self (p : W → X → ℝ) (w : W) : excess p w w = 0 := by
  obtain ⟨x,e⟩ := excess_at p w w
  simp [e,gap]

theorem triangle (p : W → X → ℝ) (a b c : W) :
    excess p a c ≤ excess p a b + excess p b c := by
  apply excess_le.mpr
  intro x
  have t := add_le_add (gap_le p b a x) (gap_le p c b x)
  unfold gap at *
  linarith

theorem penalty_le (ne : d.Nonempty) :
    penalty p w ne ≤ ε ↔ ∃ x, ∀ v ∈ d, loss p w v x ≤ ε := by
  simp [penalty,inf'_le_iff,sup'_le_iff]

theorem le_penalty (ne : d.Nonempty) :
    ε ≤ penalty p w ne ↔ ∀ x, ∃ v ∈ d, ε ≤ loss p w v x := by
  simp [penalty,le_inf'_iff,le_sup'_iff]

theorem nonneg (p : W → X → ℝ) (w : W) (ne : d.Nonempty) : 0 ≤ penalty p w ne := by
  obtain ⟨v,hv⟩ := ne
  exact (le_penalty _).mpr (fun x => ⟨v,hv,sub_nonneg.mpr (gap_le _ _ _ _)⟩)

theorem joint_iff (ne : d.Nonempty) :
    Joint (fun _ _ => True) p w d ε ↔ penalty p w ne ≤ ε := by
  rw [penalty_le]
  simp only [Joint,Tests,true_implies,true_and,loss,sub_le_iff_le_add',
    excess_le]

theorem penalty_iff (ne : d.Nonempty) (fresh : w ∉ d) :
    Uniform (fun _ _ => True) p w d ε ↔ penalty p w ne ≤ ε := by
  rw [uniform_iff (by exact ⟨Classical.arbitrary X,trivial⟩) fresh,joint_iff]

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
