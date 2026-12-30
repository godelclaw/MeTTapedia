import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeMinimal

/-!
# Raising the coverage of every edge by one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}


theorem Hits.trim (h : Hits H (k+b) S) (hc : S.card ≤ n+b) :
    ∃ R, Hits H k R ∧ R.card ≤ n := by
  obtain ⟨R,hr,he⟩ := exists_subset_card_eq (min_le_right n S.card)
  refine ⟨R,fun E hh => ?_,by omega⟩
  have hs : E ∩ S ⊆ (E ∩ R) ∪ (S \ R) := by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at hi ⊢
    tauto
  have ht := (h E hh).trans ((card_le_card hs).trans (card_union_le _ _))
  rw [card_sdiff_of_subset hr] at ht
  omega

theorem two_covers (hx : Hits H (a+1) X) (hy : Hits H (a+1) Y) (hc : (X ∩ Y).card ≤ a)
    (hs : X.card ≤ D+a) (ht : Y.card ≤ D+a) :
    ∃ R, Hits H (a+2) R ∧ R.card ≤ (D+2)^2/4 + a := by
  apply Hits.trim (S := X ∪ Y) (b := a-(X ∩ Y).card)
  · intro E he
    have hu := card_union_add_card_inter (E ∩ X) (E ∩ Y)
    rw [← inter_union_distrib_left] at hu
    have hh : (E ∩ X) ∩ (E ∩ Y) ⊆ X ∩ Y :=
      inter_subset_inter inter_subset_right inter_subset_right
    have := card_le_card hh
    have := hx E he
    have := hy E he
    omega
  have := card_union_add_card_inter X Y
  have := quadratic 2 D
  omega

theorem union_hits (hn : G.Nonempty) (hf : (common S G).card ≤ a)
    (hs : ∀ Z ∈ G, Z ⊆ S) (hh : ∀ Z ∈ G, Hits H (a+1) Z) :
    Hits H (a+2) (vertices G) := by
  intro E he
  by_contra! h
  have hsub (Z) (hz : Z ∈ G) : E ∩ vertices G = E ∩ Z := by
    symm
    exact eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) (edge_subset hz))
      ((Nat.le_of_lt_succ h).trans (hh _ hz _ he))
  obtain ⟨Z,hz⟩ := hn
  have hu : E ∩ vertices G ⊆ common S G := by
    intro i hi
    have hi' (Y) (hy : Y ∈ G) : i ∈ Y :=
      (mem_inter.mp (show i ∈ E ∩ Y from hsub Y hy ▸ hi)).2
    exact mem_common.mpr ⟨hs Z hz (hi' _ hz),hi'⟩
  rw [hsub _ hz] at hu
  have := (hh _ hz E he).trans ((card_le_card hu).trans hf)
  omega

theorem upgrade (hn : W.Nonempty) (hf : (common S W).card ≤ a)
    (hs : ∀ Z ∈ W, Z ⊆ S) (hh : ∀ Z ∈ W, Hits H (a+1) Z) (hd : ∀ Z ∈ W, Z.card ≤ D+a) :
    ∃ R, Hits H (a+2) R ∧ R.card ≤ (D+2)^2/4 + a := by
  rcases H.eq_empty_or_nonempty with h|⟨E,he⟩
  · exact ⟨∅,fun _ he => (by simp [h] at he),by simp⟩
  obtain ⟨G,hg,hm⟩ := minimal_subfamily hf
  have hl := hm.few
  have htwo : 2 ≤ G.card := by
    by_contra! hc
    rcases Nat.eq_zero_or_pos G.card with hz|hz
    · simp only [card_eq_zero.mp hz] at hl
      obtain ⟨Z,hz⟩ := hn
      have := (hh _ hz E he).trans (card_le_card (inter_subset_right.trans (hs _ hz)))
      simp [common] at hl
      omega
    obtain ⟨Z,hz⟩ := card_eq_one.mp (show G.card = 1 by omega)
    have hw := hg (show Z ∈ G by simp [hz])
    have hu : Z ⊆ common S G := fun i hi => mem_common.mpr
      ⟨hs _ hw hi, fun Y hy => (show Y = Z by simpa [hz] using hy).symm ▸ hi⟩
    have := (hh _ hw E he).trans (card_le_card (inter_subset_right.trans hu))
    omega
  rcases eq_or_lt_of_le htwo with hk|hk
  · obtain ⟨X,Y,_,hxy⟩ := card_eq_two.mp hk.symm
    have hx := hg (show X ∈ G by simp [hxy])
    have hy := hg (show Y ∈ G by simp [hxy])
    apply two_covers (hh _ hx) (hh _ hy) _ (hd _ hx) (hd _ hy)
    refine (card_le_card ?_).trans hl
    intro i hi
    obtain ⟨hx',hy'⟩ := mem_inter.mp hi
    exact mem_common.mpr ⟨hs _ hx hx',by simp [hxy,hx',hy']⟩
  exact ⟨vertices G,union_hits (card_pos.mp (by omega)) hl (fun _ hz => hs _ (hg hz))
    (fun _ hz => hh _ (hg hz)),hm.union_bound hk (fun _ hz => hd _ (hg hz))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
