import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns
import Mettapedia.Combinatorics.WitnessRigidity.PrivateBasis

/-!
# Exact ordered representative width of a family of coordinate faces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap Priced
open scoped Classical

noncomputable section

variable {A L R P : Type*} [Fintype L] [Fintype A] [AddCommGroup R] [LinearOrder P]
variable {H : Finset (Finset A)} {U : Finset (A → L)} {b : A → L} {p : (A → L) → P}

/-- The continuation (S,d) accepts all words agreeing with d off S. -/
def face (H : Finset (Finset A)) (y : A → L) (c : Finset A × (A → L)) :=
  c.1 ∈ H ∧ agrees (univ \ c.1) c.2 y

theorem private_injective (h : Private (face H) (fixed p) U) (b : A → L) :
    Function.Injective (summary H b (Subtype.val : ↥U → _) (R := R)) := by
  intro u v he
  by_contra hn
  let T := univ.filter (fun x : U => u x ≠ v x)
  obtain ⟨x,hx,hx'⟩ := exists_max_image T (fun x => p x) (by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  obtain ⟨⟨S,d⟩,⟨hs,hd⟩,hu⟩ := h x x.property
  have ha : Allowed H (univ \ S) := ⟨S,hs,disjoint_sdiff_self_right⟩
  have hm := summary_iff.mp he _ ha d
  unfold marginal at hm
  rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _
    (fun z => if agrees (univ \ S) d z.val then v z else 0) (mem_univ x)] at hm
  have hv (z : U) (hz : z ∈ univ.erase x) :
      (if agrees (univ \ S) d z.val then u z else 0) =
      (if agrees (univ \ S) d z.val then v z else 0) := by
    split
    · rename_i h'
      by_contra hne
      exact (mem_erase.mp hz).1 (Subtype.ext (hu z z.property ⟨hs,h'⟩
        (hx' z (mem_filter.mpr ⟨mem_univ _,hne⟩))))
    · rfl
  change agrees (univ \ S) d x.val at hd
  rw [sum_congr rfl hv,ite_eq_left hd,ite_eq_left hd] at hm
  exact (mem_filter.mp hx).2 (add_right_cancel hm)

theorem private_card (h : Private (face H) (fixed p) U) (b : A → L) :
    U.card ≤ (basis H b).card := by
  have he := Fintype.card_le_of_injective _ (private_injective (R := Fin 2) h b)
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

omit [Fintype L] in
theorem maximal_support {S : Finset A} {z y : A → L} (hy : agrees S b y)
    (hz : agrees (univ \ S) y z) (hc : (support b z).card ≤ (support b y).card) : z = y := by
  have hh : support b y ⊆ support b z := by
    intro i hi
    have hu := mem_support.mp hi
    exact mem_support.mpr ((hz i (mem_sdiff.mpr ⟨mem_univ _,fun h => hu (hy i h)⟩)).symm ▸ hu)
  have he := eq_of_subset_of_card_le hh hc
  funext i
  by_cases hi : i ∈ S
  · have hh' : i ∉ support b z := by rw [← he];simp [hy i hi]
    rw [hy i hi]
    simpa using hh'
  · exact hz i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

theorem basis_private (H : Finset (Finset A)) (b : A → L) :
    Private (face H) (fixed (fun y => (support b y).card)) (basis H b) := by
  intro y hy
  obtain ⟨S,hs,ha⟩ := basis_iff.mp hy
  exact ⟨(S,y),⟨hs,fun _ _ => rfl⟩,fun _ _ hz hc => maximal_support ha hz.2 hc⟩

theorem width_upper (H : Finset (Finset A)) (p : (A → L) → P) (b : A → L) :
    width (face H) (fixed p) univ ≤ (basis H b).card :=
  width_le_iff.mpr fun _ _ h => private_card h b

theorem width_eq (H : Finset (Finset A)) (b : A → L) :
    width (face H) (fixed (fun y => (support b y).card)) univ = (basis H b).card :=
  le_antisymm (width_upper _ _ _) (card_le_width (subset_univ _) (basis_private _ _))

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
