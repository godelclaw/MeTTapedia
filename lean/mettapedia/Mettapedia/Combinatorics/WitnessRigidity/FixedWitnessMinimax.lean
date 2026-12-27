import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessCost

/-!
# Exact value of delaying the replacement decision
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}
variable [Fintype X] [Nonempty X]

noncomputable def before (p : W → X → ℝ) (w : W) {d : Finset W} (ne : d.Nonempty)
    (u : W → ℝ) := d.inf' ne fun v => excess p v w + u v

noncomputable def afterCost (p : W → X → ℝ) (w : W) {d : Finset W} (ne : d.Nonempty)
    (u : W → ℝ) :=
  univ.sup' univ_nonempty fun x => d.inf' ne (fun v => gap p w v x + u v)

theorem after_le (p : W → X → ℝ) (w : W) (ne : d.Nonempty) (u : W → ℝ) :
    afterCost p w ne u ≤ before p w ne u := by
  apply sup'_le
  intro x _
  apply le_inf'
  intro v hv
  exact le_trans (inf'_le _ hv) (add_le_add_left (gap_le p w v x) _)

theorem saving_le (p : W → X → ℝ) (w : W) (ne : d.Nonempty) (u : W → ℝ) :
    before p w ne u - afterCost p w ne u ≤ penalty p w ne := by
  obtain ⟨x,hx⟩ := (penalty_le (p := p) (w := w) ne).mp le_rfl
  have b : d.inf' ne (fun v => gap p w v x + u v) ≤ afterCost p w ne u :=
    le_sup' (fun y => d.inf' ne (fun v => gap p w v y + u v)) (mem_univ x)
  obtain ⟨v,hv,e⟩ := exists_mem_eq_inf' ne (fun v => gap p w v x + u v)
  have a : before p w ne u ≤ excess p v w + u v := inf'_le _ hv
  have r := hx v hv
  unfold loss at r
  linarith

theorem attained (p : W → X → ℝ) (w : W) (ne : d.Nonempty) :
    IsGreatest (Set.range (fun u => before p w ne u - afterCost p w ne u)) (penalty p w ne) := by
  refine ⟨⟨fun v => -excess p v w,le_antisymm (saving_le _ _ _ _) ?_⟩,?_⟩
  · have a : 0 ≤ before p w ne (fun v => -excess p v w) := by
      apply le_inf'
      intro v _
      simp
    have b : afterCost p w ne (fun v => -excess p v w) ≤ -penalty p w ne := by
      apply sup'_le
      intro x _
      obtain ⟨v,hv,l⟩ := (le_penalty (p := p) (w := w) ne).mp le_rfl x
      refine le_trans (inf'_le _ hv) ?_
      unfold loss at l
      linarith
    linarith
  rintro _ ⟨u,rfl⟩
  exact saving_le _ _ _ _

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
