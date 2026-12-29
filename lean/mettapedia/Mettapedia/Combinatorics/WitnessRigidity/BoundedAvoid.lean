import Mettapedia.Combinatorics.WitnessRigidity.IsolationSmallSets
import Mettapedia.Combinatorics.WitnessRigidity.BoundedMiss

/-!
# A single list of bounded sets isolates all small nonempty subsets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts Isolation
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}


variable [Fintype Y]

abbrev Draws (B m l : ℕ) := Fin l → Round B m

def lost (e : Y ↪ Seat B m) (l : ℕ) (S : Finset Y) :=
  Fintype.piFinset (fun _ : Fin l => miss e S)

def loss (e : Y ↪ Seat B m) (l s : ℕ) :=
  (univ.powersetCard s).biUnion (lost e l)

theorem loss_bound (e : Y ↪ Seat B m) (hb : 0 < B) (hm : 0 < m)
    (h : Enough (Fintype.card Y) B a d) (ha : a ≤ B) (hp : 0 < s) (hs : s ≤ a) :
    2^s * (loss e (d+2) s).card ≤ Fintype.card (Draws B m (d+2)) := by
  let X := (univ : Finset Y).powersetCard s
  by_cases hn : X.Nonempty
  · obtain ⟨S,hS,hmax⟩ := exists_max_image X (fun T => (lost e (d+2) T).card) hn
    have hh : (loss e (d+2) s).card ≤ X.card * (lost e (d+2) S).card := by
      exact card_biUnion_le.trans ((sum_le_sum hmax).trans_eq (by simp))
    apply (Nat.mul_le_mul_left _ hh).trans
    have he := (mem_powersetCard.mp hS).2
    have ht := one hm e S (he.le.trans (hs.trans ha))
    rw [he] at ht
    simpa only [X,card_powersetCard,card_univ,lost,Fintype.card_piFinset,prod_const,
      Fintype.card_fin,Draws,Fintype.card_fun] using h.total hb hp hs ht
  change 2^s * (X.biUnion _).card ≤ _
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem good_rounds (e : Y ↪ Seat B m) (hb : 0 < B) (hm : 0 < m)
    (h : Enough (Fintype.card Y) B a d) (ha : a ≤ B) :
    ∃ σ : Draws B m (d+2), IsolatesSmall
      (fun p : Fin (d+2) × Fin B => block e (σ p.1) p.2) a := by
  let bad := (range a).biUnion fun i => loss e (d+2) (i+1)
  have hc : bad.card < Fintype.card (Draws B m (d+2)) :=
    card_biUnion_le.trans_lt (dyadic a _ _ Fintype.card_pos
      (fun i hi => loss_bound e hb hm h ha (Nat.succ_pos i) hi))
  have hex : ∃ σ, σ ∉ bad := by
    by_contra! hh
    exact hc.not_ge (by simpa using card_le_card (show univ ⊆ bad from fun σ _ => hh σ))
  obtain ⟨σ,hσ⟩ := hex
  refine ⟨σ,?_⟩
  intro S hS hs
  have hp := card_pos.mpr hS
  by_contra! hmiss
  apply hσ
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp]
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    Fintype.mem_piFinset.mpr ?_⟩
  intro i
  exact missed e S (σ i) (by omega) (fun b => hmiss (i,b))

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
