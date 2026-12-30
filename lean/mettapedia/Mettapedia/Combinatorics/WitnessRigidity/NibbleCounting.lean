import Mettapedia.Combinatorics.WitnessRigidity.NibbleHistory

/-!
# From expected coverage and sparse output to many matchings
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


def choices (H : E → Finset V) (l : ℕ) :=
  univ.filter (fun R : Finset E => Matching H R ∧ R.card = l)

omit [Fintype V] in
@[simp] theorem choices_mem : R ∈ choices H l ↔ Matching H R ∧ R.card = l := by
  simp [choices]

omit [Fintype E] [Fintype V] in
theorem Matching.sub (h : Matching H R) (hA : A ⊆ R) :
    Matching H A := fun _ he _ hf => h _ (hA he) _ (hA hf)

theorem Regular.ceiling (g : Regular H k D δ) (h : Matching H R) :
    k*R.card ≤ Fintype.card V := by
  have hh : (R : Set E).PairwiseDisjoint H := fun _ he _ hf => h _ he _ hf
  have hu := card_le_univ (R.biUnion H)
  rw [card_biUnion hh] at hu
  simpa [g.width,mul_comm] using hu

omit [Fintype V] in
theorem Matching.contains (h : Matching H R) (l : ℕ) :
    hit (l ≤ R.card) ≤ ∑ A ∈ choices H l, hit (A ⊆ R) := by
  by_cases hh : l ≤ R.card
  · obtain ⟨A,hA,hc⟩ := exists_subset_card_eq hh
    apply le_trans _ (single_le_sum (f := fun A => hit (A ⊆ R)) (fun _ _ => hit_nonneg _)
      (choices_mem.mpr ⟨h.sub hA,hc⟩))
    rw [hit_true hh,hit_true hA]
  rw [hit_false hh]
  exact sum_nonneg fun _ _ => hit_nonneg _

theorem Process.union_bound (r : Process H k D δ ε t μ F C) (l : ℕ) :
    mean μ (fun i => hit (l ≤ (C i).card)) ≤ (choices H l).card * (t*(ε/D))^l := by
  apply (mean_mono r.live.dist (fun i => (r.valid i).match_edges.contains l)).trans
  rw [mean_sum]
  have hh (A : Finset E) (ha : A ∈ choices H l) :
      mean μ (fun i => hit (A ⊆ C i)) ≤ (t*(ε/D))^l :=
    (r.thin A).trans_eq (by rw [(choices_mem.mp ha).2])
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
