import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveNearestGraph

/-!
# The sharp constant survives arbitrary changes of center and graph completions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

open Filter
variable {a b : ℝ}


theorem majority_graph (hn : 3 ≤ S.card) (h : Transversal S R G) :
    (leading * Real.sqrt S.card - 4) * excess S (majority S) ≤
      (distance (majority S) G : ℝ) := by
  let l := S.card - S.card/2 - 1
  have hh : S.card = S.card/2+l+1 := by unfold l; omega
  have ht : 2*l ≤ S.card := by omega
  have hd : (majority S).card ≤ distance (majority S) G + (2*l).choose l + 2 :=
    graph_lower hh ht h
  have hc := (Nat.choose_le_choose l ht).trans (Nat.choose_le_middle l S.card)
  have he := majority_size (S := S) (by omega)
  obtain ⟨_,_,hm⟩ := majority_shape (S := S) (by omega)
  let d := distance (majority S) G
  let e := excess S (majority S)
  have hl : 2^S.card ≤ 2*(d + 2*e) + S.card.choose (S.card/2) + 2 := by
    have := central_le S.card
    unfold d e
    omega
  have hy := scaled_lower (by omega) hm hl
  push_cast at hy
  unfold d e at hy
  linarith only [hy]

theorem graph_rate (ha : a < leading) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} (S : Finset I), S.card = n →
      ∃ F ⊆ S.powerset, least S F defect = least S F excess ∧ 0 < least S F excess ∧
        ∀ R G, Transversal S R G →
          a * Real.sqrt n * least S F excess < (distance F G : ℝ) := by
  filter_upwards [enough (sub_pos.mpr ha) 4,eventually_ge_atTop 3] with n hn hc I S he
  subst n
  obtain ⟨_,hp,_⟩ := majority_shape (S := S) (by omega)
  have hb : least S (majority S) excess = excess S (majority S) ∧
      least S (majority S) defect = excess S (majority S) :=
    (down_ball (show S.card/2 < S.card by omega)).least_costs
  refine ⟨_,majority_in S,hb.2.trans hb.1.symm,hb.1.symm ▸ hp,fun R G h => ?_⟩
  rw [hb.1]
  refine lt_of_lt_of_le ?_ (majority_graph hc h)
  exact mul_lt_mul_of_pos_right (by linarith only [hn]) (Nat.cast_pos.mpr hp)

theorem graph_upper (ha : leading < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} (S : Finset I) (F : Finset (Finset I)),
      S.card = n → F ⊆ S.powerset →
      ∃ R G, Transversal S R G ∧
        (distance F G : ℝ) ≤ a * Real.sqrt n * least S F excess := by
  filter_upwards [face_upper ha] with n hh I S F he hf
  obtain ⟨Z,hz,R,hr,hd⟩ := hh S F he hf
  exact ⟨R,_,face_graph hz hr,hd⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
