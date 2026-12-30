import Mettapedia.Combinatorics.WitnessRigidity.NibbleCounting

/-!
# A quantitative matching count at any fixed number of rounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] {w : E → Bool}
variable {R : Finset E}


variable [Fintype V] [Fintype X] {C : X → Finset E}


theorem Process.success (r : Process H k D δ ε t μ F C) (g : Regular H k D δ)
    (hn : 0 < Fintype.card V) (hp : 0 < η) (hm : miss k δ ε t ≤ η/2)
    (hl : (k:ℝ)*l ≤ (1-η)*Fintype.card V) :
    1/2 ≤ mean μ (fun i => hit (l ≤ (C i).card)) := by
  let N := (Fintype.card V:ℝ)
  have hn' : 0 < N := by unfold N; positivity
  have hh (i : X) : N*η * (1 - hit (l ≤ (C i).card)) ≤ N - k*((C i).card:ℝ) := by
    by_cases h : l ≤ (C i).card
    · have he : (k:ℝ)*(C i).card ≤ N := by
        unfold N
        exact_mod_cast g.ceiling (r.valid i).match_edges
      rw [hit_true h]
      linarith
    have hc : ((C i).card:ℝ) ≤ l := by exact_mod_cast le_of_not_ge h
    rw [hit_false h]
    unfold N
    linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (k:ℝ))]
  have he := (mean_mono r.live.dist hh).trans (r.uncovered.trans
    (mul_le_mul_of_nonneg_left hm hn'.le))
  rw [mean_smul,mean_sub,mean_const r.live.dist] at he
  apply le_of_mul_le_mul_left _ (mul_pos hn' hp)
  linarith

theorem Regular.count (g : Regular H k D δ) (hn : 0 < Fintype.card V)
    (hp : 0 < η) (he : 0 < ε) (ht : 0 < t) (hm : miss k δ ε t ≤ η/2)
    (hl : (k:ℝ)*l ≤ (1-η)*Fintype.card V) :
    (D/(t*ε))^l / 2 ≤ ((choices H l).card:ℝ) := by
  obtain ⟨X,i,μ,F,C,r⟩ := g.run he.le t
  have hh := (r.success g hn hp hm hl).trans (r.union_bound l)
  have hd := g.pos
  have hu : 0 < (t*(ε/D))^l := by positivity
  apply le_of_mul_le_mul_right _ hu
  apply le_trans _ hh
  rw [div_mul_eq_mul_div,← mul_pow]
  have hc : D / (t*ε) * (t*(ε/D)) = 1 := by field_simp
  rw [hc,one_pow]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
