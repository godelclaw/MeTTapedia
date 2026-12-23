import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportSavings

/-!
# For a directed triangle inequality we can match all common mass first
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {X : Type*} [Fintype X] {p q : X → ℝ} {d : X → X → ℝ}

def Triangle {T : Type*} (d : T → T → ℝ) :=
  (∀ x, d x x = 0) ∧ (∀ x y z, d x z ≤ d x y + d y z)

theorem refine_best (hp : Law p) (hq : Law q) (d c : X → X → ℝ) :
    ∃ π, Joint p q π ∧ cost π d = value p q d ∧
      ∀ ρ, Joint p q ρ → cost ρ d ≤ cost π d → cost π c ≤ cost ρ c := by
  obtain ⟨π,hπ,he⟩ := attained hp hq d
  let S := region p q 0 ∩ {ρ | cost ρ d ≤ value p q d}
  have hh (ρ : X × X → ℝ) : ρ ∈ S ↔ Joint p q ρ ∧ cost ρ d ≤ value p q d := by
    simp [S,region,mean]
  have hc (e : X → X → ℝ) : Continuous (fun ρ => cost ρ e) :=
    continuous_finsetSum _ fun z _ => (continuous_apply z).mul continuous_const
  have hk : IsCompact S := (compact_region _).inter_right
    (isClosed_le (hc _) continuous_const)
  obtain ⟨ρ,hρ,hm⟩ := hk.exists_isMinOn ⟨π,(hh π).mpr ⟨hπ,he.le⟩⟩ (hc c).continuousOn
  obtain ⟨hj,hl⟩ := (hh _).mp hρ
  exact ⟨ρ,hj,le_antisymm hl (value_le hp hq hj _),
    fun τ hτ ht => hm ((hh τ).mpr ⟨hτ,ht.trans hl⟩)⟩

theorem off_entry {a : X → ℝ} (x : X) (h : a x < ∑ y, a y) :
    ∃ y, x ≠ y ∧ 0 < a y := by
  by_contra! hn
  rw [← sum_erase_add _ _ (mem_univ x)] at h
  have hh := sum_nonpos (s := univ.erase x) (f := a)
    (fun y hy => hn y (mem_erase.mp hy).1.symm)
  linarith

theorem saturate (hp : Law p) (hq : Law q) (hd : Triangle d) :
    ∃ π, Joint p q π ∧ cost π d = value p q d ∧ ∀ x, π (x,x) = min (p x) (q x) := by
  obtain ⟨π,hπ,he,hm⟩ := refine_best hp hq d (miss id id)
  refine ⟨π,hπ,he,fun x => le_antisymm (le_min (hπ.le_row _ _) (hπ.le_col _ _)) ?_⟩
  by_contra! ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  rw [← hπ.row x] at h₁
  rw [← hπ.col x] at h₂
  obtain ⟨y,hxy,hy⟩ := off_entry (a := fun y => π (x,y)) x h₁
  obtain ⟨z,hxz,hz⟩ := off_entry (a := fun z => π (z,x)) x h₂
  let t := min (π (x,y)) (π (z,x))
  have hpos : 0 < t := lt_min hy hz
  have hj := swapped hπ hpos.le (min_le_left _ _) (min_le_right _ _) hxz
  apply (not_lt_of_ge (hm _ hj ?_))
  · simp only [swap,cost_add,cost_sub,atom_cost]
    have hu := mul_le_mul_of_nonneg_left ((unit_miss (id : X → X) id) z y).2 hpos.le
    simp [miss,hxy,hxz.symm] at *
    split_ifs at * <;> linarith
  simp only [swap,cost_add,cost_sub,atom_cost,hd.1]
  linarith [mul_le_mul_of_nonneg_left (hd.2 z x y) hpos.le]

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
