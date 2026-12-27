import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasEdge

/-!
# Counting edge removals by the sum of degrees
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TreeBias
open Finset DynamicCover Profile ColourBias ColourBias.Net
open scoped Classical

variable {V : Type*} {n k : ℕ}

variable [Fintype V] {G H : Net V} {u v : V}

noncomputable def incidences (G : Net V) := ∑ x, (G.adj x).card

theorem two_less (e : u ∈ H.adj v) :
    incidences H = incidences (remove H u v) + 2 := by
  have ne : u ≠ v := by rintro rfl; exact H.out _ e
  have size (a : V) : (H.adj a).card = ((remove H u v).adj a).card +
      (if a = u then 1 else 0) + (if a = v then 1 else 0) := by
    by_cases au : a = u
    · subst a
      have eq : (remove H u v).adj u = (H.adj u).erase v := by
        ext i; simp [remove,ne,and_comm]
      rw [eq]
      simpa [ne] using (card_erase_add_one (H.rev e)).symm
    by_cases av : a = v
    · subst a
      have eq : (remove H u v).adj v = (H.adj v).erase u := by
        ext i; simp [remove,ne.symm,and_comm]
      rw [eq]
      simpa [ne.symm] using (card_erase_add_one e).symm
    simp [remove,au,av]
  have sum := sum_congr (s₁ := univ) rfl (fun a _ => size a)
  simpa [incidences,sum_add_distrib,add_assoc] using sum

theorem no_edges (z : incidences H = 0) :
    mass (Colourings H) = 3 ^ Fintype.card V := by
  have empty (v : V) : H.adj v = ∅ := by
    apply card_eq_zero.mp
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z v (mem_univ v)
  have yes (x) : Colourings H x := ⟨trivial,by simp [empty]⟩
  simp [mass,hits,yes]

theorem some_edge (h : 0 < incidences H) : ∃ v u, u ∈ H.adj v := by
  by_contra! no
  have eq (v) : H.adj v = ∅ := eq_empty_iff_forall_notMem.mpr (no v)
  simp [incidences,eq] at h

end Mettapedia.Combinatorics.WitnessRigidity.TreeBias
