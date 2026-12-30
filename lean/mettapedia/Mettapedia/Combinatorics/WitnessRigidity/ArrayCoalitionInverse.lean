import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapEventual
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionMinimum

/-!
# An exact inverse in terms of ordinary pair covering numbers under an explicit estimate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


open ArrayCap

theorem restrict_pairs (hv : Recognizes V k) (hm : V.card ≤ m)
    (hn : n ≤ Fintype.card I) : pairMinimum (Fin n) k ≤ m := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card I by simpa)
  let g (T : Finset I) := univ.filter (fun i => f i ∈ T)
  have hc : CoverTwo (V.image g) := by
    intro i j _
    obtain ⟨T,ht,hi,hj⟩ := hv.meets (f i) (f j)
    exact ⟨_,mem_image_of_mem g ht,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hw : ∀ T ∈ V.image g, T.card ≤ k := by
    intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    exact (card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2) f.injective.injOn).trans
      (hv.small _ hs)
  apply le_trans _ (show (V.image g).card ≤ m from card_image_le.trans hm)
  unfold pairMinimum
  exact Nat.sInf_le ⟨_,hc,rfl,hw⟩

theorem ordinary (hk : 2 ≤ k)
    (h : ∃ a N, ∀ n ≥ N, pairMinimum (Fin n) k ≤ benchmark n k + a) :
    ∃ M, ∀ m ≥ M, ∀ n ≥ 2, n ≤ largest m k ↔ pairMinimum (Fin n) k ≤ m := by
  obtain ⟨N,hN⟩ := eventual_minima hk h
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp ((width_top hk).eventually_ge_atTop N)
  refine ⟨M,fun m hm n hn => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨J,_,U,he,hv,hc⟩ := maximal m k
    exact restrict_pairs hv hc (h.trans he.ge)
  by_contra! hh
  obtain ⟨V,hv,hc⟩ := ArrayUpgrade.attained (I := Fin n) (by simpa) hk
  rw [(hN n ((hM m hm).trans hh.le)).2] at hc
  have he := width_le hv (hc.le.trans h)
  rw [Fintype.card_fin] at he
  omega

theorem ordinary_inverse (hk : 2 ≤ k)
    (h : ∃ a N, ∀ n ≥ N, pairMinimum (Fin n) k ≤ benchmark n k + a) :
    ∃ M, ∀ m ≥ M, ∀ r ≥ 1,
      AllFit m (k+1) r ↔ m < pairMinimum (Fin (r*(k+1)+1)) k := by
  obtain ⟨M,hM⟩ := ordinary hk h
  obtain ⟨L,hL⟩ := eventual_inverse hk
  refine ⟨max M L,fun m hm r hr => ?_⟩
  have hn : 2 ≤ r*(k+1)+1 := by nlinarith
  rw [hL m (by omega),← not_le,← hM m (by omega) _ hn]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
