import Mettapedia.Combinatorics.WitnessRigidity.NibbleMatching

/-!
# Charging discarded offers to ordered pairs of marks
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


variable [Fintype V]

def clash (w : E → Bool) (e f : E) :=
  hit (e ≠ f ∧ w e = true ∧ w f = true)

def collisions (H : E → Finset V) (w : E → Bool) :=
  ∑ v, ∑ e ∈ star H v, ∑ f ∈ star H v, clash w e f

theorem clash_bound (he : e ∈ offered H L w \ wins H L w) :
    1 ≤ ∑ v : V, if e ∈ star H v then ∑ f ∈ star H v, clash w e f else 0 := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  rw [wins,mem_filter] at hn
  have hh := not_and.mp hn he
  push Not at hh
  obtain ⟨f,hf,hne,h⟩ := hh
  obtain ⟨v,hv,hu⟩ := not_disjoint_iff.mp h
  apply le_trans _ (single_le_sum (f := fun v => if e ∈ star H v then
      ∑ f ∈ star H v, clash w e f else 0) (fun v _ => by
        split
        · exact sum_nonneg fun _ _ => hit_nonneg _
        exact le_rfl) (mem_univ v))
  rw [ite_eq_left (star_mem.mpr hv)]
  apply le_trans _ (single_le_sum (f := clash w e) (fun _ _ => hit_nonneg _) (star_mem.mpr hu))
  exact (hit_true (show e ≠ f ∧ w e = true ∧ w f = true from
    ⟨hne,(offered_mem.mp he).2,(offered_mem.mp hf).2⟩)).ge

theorem discarded (H : E → Finset V) (L : Finset V) (w : E → Bool) :
    ((offered H L w).card : ℝ) ≤ (wins H L w).card + collisions H w := by
  let f (e : E) (v : V) := if e ∈ star H v then ∑ u ∈ star H v, clash w e u else 0
  have he : (((offered H L w \ wins H L w).card : ℕ) : ℝ) ≤ collisions H w := by
    calc
      _ = ∑ _e ∈ offered H L w \ wins H L w, (1:ℝ) := by simp
      _ ≤ ∑ e ∈ offered H L w \ wins H L w, ∑ v, f e v := sum_le_sum fun _ he => clash_bound he
      _ ≤ ∑ e, ∑ v, f e v := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
        intro e _ _
        exact sum_nonneg fun v _ => by
          unfold f
          split
          · exact sum_nonneg fun _ _ => hit_nonneg _
          exact le_rfl
      _ = collisions H w := by
        rw [sum_comm]
        unfold collisions
        exact sum_congr rfl fun v _ => by simp [f,← sum_filter]; rfl
  have hh := congrArg (fun a : ℕ => (a:ℝ))
    (card_sdiff_add_card_eq_card (wins_sub (H := H) (L := L) (w := w)))
  push_cast at hh
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
