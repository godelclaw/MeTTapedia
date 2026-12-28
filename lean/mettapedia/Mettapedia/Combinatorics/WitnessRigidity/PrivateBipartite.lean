import Mettapedia.Combinatorics.WitnessRigidity.PrivateDouble

/-!
# An alphabet of order the square root of the gap denominator suffices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {g : ℕ}
variable {L V K : Type*} [Fintype L]
variable {e : Labels G L → V} {F : K → Finset V}
variable {side : I → Bool} {E : ℕ}

def reverseArc (hs : ∀ i j, G i j → G j i) (a : arcs G) : ↥(arcs G) :=
  ⟨a.val.swap,mem_arcs.mpr (hs _ _ (mem_arcs.mp a.property))⟩

theorem reverse_twice (hs : ∀ i j, G i j → G j i) :
    Function.Involutive (reverseArc hs) := fun _ => rfl

theorem reverse_closed (hs : ∀ i j, G i j → G j i) :
    ∀ S ∈ directions G g, ∀ i ∈ S, reverseArc hs i ∈ S := by
  intro S hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.symm⟩

theorem count_direction [Nonempty L] (b : Labels G L)
    (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hn : (arcs G).card ≤ 100 * Fintype.card I) (he : 0 < E)
    (hq : 800*E ≤ Fintype.card L ^ 2)
    {k : ℕ} (hk : k ≤ 2^(Fintype.card I / E / 2)) :
    k * (basis (directions G (Fintype.card I/E)) b).card < Fintype.card (Labels G L) := by
  simp only [Labels,Fintype.card_fun]
  apply pair_alphabet b (reverse_twice hs) (p := fun i => side i.val.1)
    (fun i => ha _ _ (mem_arcs.mp i.property)) he (by rwa [Fintype.card_coe])
    (reverse_closed hs) _ hq hk
  intro S hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  rw [free_count]
  exact Nat.lt_of_not_ge (mem_filter.mp hx).2

def pairWidth (E : ℕ) := (Nat.clog 2 (800*E)+1)/2

theorem pair_bits (E : ℕ) : 800*E ≤ Fintype.card (Bits (Fin (pairWidth E))) ^ 2 := by
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
  exact (Nat.le_pow_clog (by decide : 1 < 2) (800*E)).trans
    (Nat.pow_le_pow_right (by decide) (by unfold pairWidth;omega))

theorem pair_patterns (he : 0 < E) :
    2^(200 * pairWidth E) ≤ (3200 * E)^100 := by
  have hh : 1 < 800*E := by omega
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hh
  have hk : 2^(2 * pairWidth E) ≤ 3200*E := by
    have hu : 2 * pairWidth E ≤ (Nat.clog 2 (800*E)).pred + 2 := by
      rw [Nat.pred_eq_sub_one,pairWidth]
      omega
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans ?_
    rw [pow_add]
    omega
  rw [show 200 * pairWidth E = 2 * pairWidth E * 100 by ring,pow_mul]
  exact Nat.pow_le_pow_left hk _

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
