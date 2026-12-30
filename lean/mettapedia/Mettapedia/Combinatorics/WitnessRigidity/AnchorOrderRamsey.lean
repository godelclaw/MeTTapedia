import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPrescribed

/-!
# One choice of signs avoids all large cliques in all groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable [LinearOrder P] [Fintype P] {bin : H → H → P → K} {s : H → P → P → Prop}
  (d : Switches bin s) {k : ℕ}

omit [Fintype P] in
theorem projected (L : Layout H P) {S : Finset (H × P)}
    (hs : Clique L.frame.good S) (hne : S.Nonempty) :
    ∃ (i : H) (T : Finset P), T.card = S.card ∧ Clique (L.good i) T := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨x.1,S.image Prod.snd,card_image_iff.mpr ?_,?_⟩
  · intro y hy z hz he
    exact Prod.ext (hs _ hy _ hz).1 he
  intro p hp q hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  have he : x.1 = u.1 := (hs _ hx _ hu).1
  rw [he]
  exact (hs _ hu _ hv).2

variable [Fintype H]

theorem Switches.avoid (d : Switches bin s) (hk : 0 < k)
    (ht : Fintype.card H * (Fintype.card P).choose k < 2 ^ k.choose 2) :
    ∃ χ : P × P → Bool, ∀ S, Clique (d.layout χ).frame.good S → S.card < k := by
  let Y := H × ↥((univ : Finset P).powersetCard k)
  let B (y : Y) := (y.2.val ×ˢ y.2.val).filter fun z => z.1 < z.2
  have hb (y : Y) : (B y).card = k.choose 2 := by
    unfold B
    rw [card_product_filter_lt,(mem_powersetCard.mp y.2.property).2]
  have hy : Fintype.card Y < 2 ^ k.choose 2 := by
    simpa only [Y,Fintype.card_prod,Fintype.card_coe,card_powersetCard,card_univ] using ht
  obtain ⟨χ,hχ⟩ := Pairing.avoid B (fun y z => s y.1 z.1 z.2) hb hy
  refine ⟨χ,?_⟩
  intro S hs
  by_contra! hn
  obtain ⟨i,T,he,hg⟩ := projected _ hs (card_pos.mp (hk.trans_le hn))
  obtain ⟨U,hu,hk'⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
  apply hχ (i,⟨U,mem_powersetCard.mpr ⟨subset_univ _,hk'⟩⟩)
  rintro ⟨p,q⟩ hp
  have hl : p < q := (mem_filter.mp hp).2
  have hh : p ∈ U ∧ q ∈ U := mem_product.mp (mem_filter.mp hp).1
  have ha := (hg _ (hu hh.1) _ (hu hh.2)).resolve_left hl.ne
  simpa only [min_eq_left hl.le,max_eq_right hl.le] using ha

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
