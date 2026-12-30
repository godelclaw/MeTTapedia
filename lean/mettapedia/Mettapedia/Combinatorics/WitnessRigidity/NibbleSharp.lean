import Mettapedia.Combinatorics.WitnessRigidity.NibbleLinear

/-!
# Sharp order of joint survival tests for arbitrary intermediate laws
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


open Filter Topology

theorem small_loss (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, timeScale k * loss k (1/d) 0 < c := by
  have hh : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hg : Continuous (fun x => timeScale k * loss k x 0) := by
    unfold loss
    fun_prop
  have hl := (hg.tendsto 0).comp hh
  simp only [Function.comp_def,show timeScale k * loss k 0 0 = 0 by simp [loss]] at hl
  exact hl.eventually (gt_mem_nhds hc)

def Separates [Fintype V] [Fintype E] (H : E → Finset V) (v : V)
    (k d : ℕ) (c : ℝ) :=
  Regular H k d (1/d) ∧ (∀ u w, u ≠ w → AtMostOne H u w) ∧
  (∀ S : Finset V, S.card < 2*(k-1) →
    survive (fair (Color (links H v))) silent S = survive (marks V (1/2)) free S) ∧
  survive (step E d (timeScale k) (marks V (1/2))) (advance H free) {v} + c <
    survive (step E d (timeScale k) (fair (Color (links H v)))) (advance H silent) {v}

theorem sharp (hk : 2 ≤ k) {c : ℝ} (hc : c < 1/8) :
    ∀ᶠ d : ℕ in atTop, ∃ (V E : Type) (_iv : Fintype V) (_ie : Fintype E)
      (H : E → Finset V) (v : V), Separates H v k d c := by
  filter_upwards [eventually_gt_atTop (0:ℕ),small_loss k (sub_pos.mpr hc)] with d hd hδ
  let _ : NeZero d := ⟨hd.ne'⟩
  let H : Grid.Word k d → Finset (Grid.Line k d) := Grid.axes
  let v : Grid.Line k d := Grid.project (fun _ => 0) ⟨0,by omega⟩
  have g : Regular H k d (1/d) := Grid.regular (by omega) d
  have hl : ∀ a b, a ≠ b → AtMostOne H a b := Grid.linear
  have hg := apart_of_linear H hl v
  refine ⟨_,_,inferInstance,inferInstance,H,v,g,hl,fun _ hs => g.contrast hg hs,?_⟩
  exact lt_of_lt_of_le (add_lt_add_right (by linarith) _) (g.gap hg hk)

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
