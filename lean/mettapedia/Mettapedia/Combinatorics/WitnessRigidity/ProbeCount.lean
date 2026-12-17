import Mettapedia.Combinatorics.WitnessRigidity.ProbeOptimal
import Mettapedia.Combinatorics.WitnessRigidity.StarBounds

/-!
# Query complexity changes at three halves

The input class consists of one known monomial and its double
exchanges. All have the same supplied leading coefficient and
a common satisfying assignment D. Even unrestricted adaptive
coefficient queries must search the double exchange grid to count.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}

def Star (D : Finset ι) (f : Finset ι → F) : Prop :=
  f = monomial F D ∨ ∃ T ∈ grid D 2 2, f = swapped D T

theorem swap_grid (h : T ∈ grid D 2 2) : T ∈ requested D :=
  mem_union_right _ (mem_union_right _ h)

theorem Star.promise (p : Star D f) : Restricted D f ∧ f D = 1 := by
  rcases p with rfl|⟨T,h,rfl⟩
  · exact ⟨minimum_restricted D,by simp [monomial]⟩
  have n := missing (grid_mem.mp h).2 (by decide)
  exact ⟨swap_restricted (swap_grid h) (double h).le,by simp [swapped,monomial,n]⟩

theorem separated (h : T ∈ grid D 2 2) : weight (monomial F D) ≠ weight (swapped D T) := by
  have := base_weight D
  have := double h
  omega

theorem recover_signed (D : Finset ι) (c : F)
    (bound : D.card*(Dᶜ.card+1) + D.card.choose 2*(Dᶜ.card+1).choose 2 ≤ k) :
    ∃ t : QueryTree (Finset ι) F (Finset ι → F) k,
      ∀ f, Instance D f ∧ coefficient f D = c → t.run (coefficient f) = f := by
  rw [← requested_card] at bound
  exact QueryTree.determine _ coefficient (requested D) bound
    (fun _ _ p r => interpolate p.1 r.1 (p.2.trans r.2.symm))

theorem count_trace (t : QueryTree (Finset ι) F ℕ k)
    (correct : ∀ f, Star D f → t.run (coefficient f) = weight f) :
    grid D 2 2 ⊆ t.trace (coefficient (monomial F D)) := by
  intro T ht
  by_contra n
  apply separated ht
  rw [← correct _ (.inl rfl),← correct _ (.inr ⟨T,ht,rfl⟩)]
  exact t.indistinguishable fun S hs => (invisible D (show T ≠ S from fun e => n (e.symm ▸ hs))).symm

theorem count_randomized {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (t : Ω → QueryTree (Finset ι) F ℕ k)
    (correct : ∀ f, Star D f → 2 * Fintype.card Ω ≤
      3 * (univ.filter fun s => (t s).run (coefficient f) = weight f).card) :
    D.card.choose 2 * Dᶜ.card.choose 2 ≤ 2*k := by
  rw [← grid_card]
  refine QueryTree.star_two_thirds t _ (coefficient (monomial F D))
    (fun T => coefficient (swapped D T)) ?_ _ (fun T => weight (swapped D T))
    (fun _ h => separated h) (correct _ (.inl rfl)) (fun T h => correct _ (.inr ⟨T,h,rfl⟩))
  intro S T U _ _ ht hu
  have a : T = S := Classical.byContradiction fun n => ht (invisible D n).symm
  have b : U = S := Classical.byContradiction fun n => hu (invisible D n).symm
  exact a.trans b.symm

def raised (D : Finset ι) := 3 * 2^Dᶜ.card / 2

theorem read_count (p : Star D f) :
    (if ∃ S ∈ grid D 2 2, coefficient f S ≠ 0 then raised D else 2^Dᶜ.card) = weight f := by
  rcases p with rfl|⟨T,h,rfl⟩
  · have no : ¬∃ S ∈ grid D 2 2, coefficient (monomial F D) S ≠ 0 := by
      rintro ⟨S,h,nz⟩
      exact nz (by simp [coefficient_monomial,Ne.symm (requested_iff.mp (swap_grid h)).1])
    rw [ite_eq_right no,monomial_weight]
  have yes : ∃ S ∈ grid D 2 2, coefficient (swapped D T) S ≠ 0 :=
    ⟨T,h,by simp [swapped,coefficient_sub,coefficient_monomial,
      Ne.symm (requested_iff.mp (swap_grid h)).1]⟩
  rw [ite_eq_left yes,raised]
  have := double h
  omega

theorem exact_count :
    (∃ t : QueryTree (Finset ι) F ℕ k, ∀ f, Star D f → t.run (coefficient f) = weight f) ↔
      D.card.choose 2 * Dᶜ.card.choose 2 ≤ k := by
  rw [← grid_card]
  constructor
  · rintro ⟨t,c⟩
    exact (card_le_card (count_trace t c)).trans (t.trace_bound _)
  intro h
  obtain ⟨t,e⟩ := QueryTree.search (V := F) _ (raised D) (2^Dᶜ.card) h
  exact ⟨t,fun _ p => (e _).trans (read_count p)⟩

theorem randomized_count :
    (∃ t : Option Bool → QueryTree (Finset ι) F ℕ k, ∀ f, Star D f →
      2 ≤ (univ.filter fun s => (t s).run (coefficient f) = weight f).card) ↔
      D.card.choose 2 * Dᶜ.card.choose 2 ≤ 2*k := by
  constructor
  · rintro ⟨t,c⟩
    apply count_randomized (D := D) t
    intro f p
    have := c f p
    rw [show Fintype.card (Option Bool) = 3 by decide]
    omega
  rw [← grid_card]
  intro h
  obtain ⟨t,e⟩ := QueryTree.half_search (V := F) _ (raised D) (2^Dᶜ.card) h
  refine ⟨t,fun f p => ?_⟩
  have u := e (coefficient f)
  simp_rw [read_count p] at u
  exact u

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
