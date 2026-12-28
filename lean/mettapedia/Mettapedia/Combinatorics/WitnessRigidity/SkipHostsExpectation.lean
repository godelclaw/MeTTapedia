import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsCollision

/-!
# A uniform bound on the expected number of repeated edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype V] {σ : Wiring V} {U : Finset (Vertex V)} {s k : ℕ}

abbrev Triple (V : Type*) := Slot V × Port

def event (t : Triple V) := hitsSame t.1 (t.1.1,t.2)

def collisions (σ : Wiring V) := univ.filter fun t => σ ∈ event t

theorem total_collisions (V : Type*) [Fintype V] (hp : 0 < Fintype.card V) :
    (∑ σ : Wiring V, (collisions σ).card) ≤ Fintype.card (Wiring V) * 20000 := by
  have he := double_count (event (V := V)) univ (fun _ => subset_univ _)
  rw [show (∑ σ : Wiring V, (collisions σ).card) = ∑ t : Triple V, (event t).card
      from he.symm]
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [sum_mul]
  have hh := sum_le_sum (s := (univ : Finset (Triple V)))
    (fun t _ => hit_count t.1 (t.1.1,t.2))
  refine hh.trans_eq ?_
  simp only [sum_const,card_univ,Triple,Slot,Port,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  ring

def thin (V : Type*) [Fintype V] :=
  univ.filter fun σ : Wiring V => Fintype.card V < 100 * (collisions σ).card

theorem thin_count (V : Type*) [Fintype V] (hm : 4000000 ≤ Fintype.card V) :
    2 * (thin V).card ≤ Fintype.card (Wiring V) := by
  have hh := sum_le_sum (s := thin V) (f := fun _ => Fintype.card V)
    (g := fun σ => 100 * (collisions σ).card) (fun _ h => (mem_filter.mp h).2.le)
  rw [sum_const,smul_eq_mul,← mul_sum] at hh
  have hv := (sum_le_sum_of_subset (subset_univ (thin V)) (f := fun σ => (collisions σ).card)).trans
    (total_collisions V (by omega))
  have hl := Nat.mul_le_mul_left (thin V).card hm
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
