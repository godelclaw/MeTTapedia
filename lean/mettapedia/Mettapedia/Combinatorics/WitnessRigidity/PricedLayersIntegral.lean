import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersSchedule

/-!
# Integer ambiguity budgets split exactly into private layers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P : Type*} [Preorder P]
variable {R : W → X → Prop} {p : W → X → P} {S T : Finset W}

def expand (D : List (Batch W ℕ)) :=
  D.flatMap (fun d => List.replicate d.2 d.1)

theorem expand_time (D : List (Batch W ℕ)) : (expand D).length = time D := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    rw [show expand (d::D) = List.replicate d.2 d.1 ++ expand D by rfl,
      List.length_append,List.length_replicate,ih]
    rfl

def uses (L : List (Finset W)) (y : W) := (L.map (fun T => piece T (1:ℕ) y)).sum

theorem expand_uses (D : List (Batch W ℕ)) (y : W) :
    uses (expand D) y = contribution D y := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    rw [show expand (d::D) = List.replicate d.2 d.1 ++ expand D by rfl,uses,
      List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,← uses,ih]
    change d.2 • piece d.1 (1:ℕ) y + contribution D y = piece d.1 d.2 y + contribution D y
    by_cases h : y ∈ d.1 <;> simp [piece,h]

theorem expand_covers {D : List (Batch W ℕ)}
    (h : D.Pairwise (fun i j => Covers R p j.1 i.1)) :
    (expand D).Pairwise (fun i j => Covers R p j i) := by
  induction D with
  | nil => exact List.Pairwise.nil
  | cons d D ih =>
    obtain ⟨hd,hh⟩ := List.pairwise_cons.mp h
    rw [show expand (d::D) = List.replicate d.2 d.1 ++ expand D by rfl,List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (.inr (Covers.of_subset (Subset.refl _))),ih hh,?_⟩
    intro i hi j hj
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hj
    rw [(List.mem_replicate.mp hi).2,(List.mem_replicate.mp he).2]
    exact hd a ha

theorem integral {w : W → ℕ} {b : ℕ} (hw : Positive w S) (h : Light R p S w b) :
    ∃ L : List (Finset W), L.length ≤ b ∧ (∀ T ∈ L, T ⊆ S ∧ Private R p T) ∧
      L.Pairwise (fun i j => Covers R p j i) ∧ ∀ y, uses L y = piece S (w y) y := by
  obtain ⟨D,⟨hs,hp⟩,_,ht,he⟩ := schedule hw h (Nat.zero_le _)
  refine ⟨expand D,by rwa [expand_time],?_,expand_covers hp,
    fun y => (expand_uses D y).trans (he y)⟩
  intro T hT
  obtain ⟨d,hd,h'⟩ := List.mem_flatMap.mp hT
  rw [(List.mem_replicate.mp h').2]
  exact ⟨(hs d hd).1,(hs d hd).2.2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
