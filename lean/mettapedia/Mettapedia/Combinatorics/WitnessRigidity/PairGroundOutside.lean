import Mettapedia.Combinatorics.WitnessRigidity.PairGroundDominant

/-!
# An outside site on a rich row forces quadratically many missing sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

theorem Rows.outside_gap (h : Rows G C t D) (ht : 2 ≤ t) (hr : t+2*b ≤ R.card)
    (ha : A ∈ G) (hx : x ∈ A) (hn : x ∉ R) (he : A ∉ bad G C b) :
    b.choose 2 ≤ (absent G C t R).card := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.erase x).card by
    rw [card_erase_of_mem hx,h.size _ ha]; omega)
  let X := ((A.erase x).erase z) ∩ R
  let Y := choices G C A z
  have hc : X.card ≤ t-2 := by
    apply (card_le_card inter_subset_left).trans
    rw [card_erase_of_mem hz,card_erase_of_mem hx,h.size _ ha]
    omega
  obtain ⟨hz',hz⟩ := mem_erase.mp hz
  have hh (i) (hi : i ∈ Y) (T) (hp : T ∈ R.powersetCard t)
      (hs : X ⊆ T) (hu : i ∈ R → i ∈ T) : T ∈ absent G C t R := by
    have hg := (mem_choices.mp hi).2
    have hx' : x ∈ replace A z i :=
      mem_insert_of_mem (mem_erase.mpr ⟨hz'.symm,hx⟩)
    obtain ⟨hp,hk⟩ := mem_powersetCard.mp hp
    apply h.outside hg hx' hn hp hk
    intro j hj
    obtain ⟨hj,hr'⟩ := mem_inter.mp hj
    rcases mem_insert.mp hj with hi|hj
    · subst j
      exact hu hr'
    obtain ⟨hj',hj⟩ := mem_erase.mp hj
    exact hs (mem_inter.mpr ⟨mem_erase.mpr ⟨hj',
      mem_erase.mpr ⟨fun h => hn (h ▸ hr'),hj⟩⟩,hr'⟩)
  by_cases hs : Y ⊆ R
  · have hd : Disjoint X Y := disjoint_left.mpr fun _ hj hy =>
      disjoint_left.mp (h.disj _ ha)
        (mem_erase.mp (mem_erase.mp (mem_inter.mp hj).1).2).2 (mem_choices.mp hy).1
    exact fill_two ht hr inter_subset_right hc hs hd (enough ha he hz)
      (fun i hi T hp hu hv => hh i hi T hp hu fun _ => hv)
  obtain ⟨i,hi,hu⟩ := not_subset.mp hs
  have hl : b ≤ (R \ X).card := by
    have := card_le_card_sdiff_add_card (s := R) (t := X)
    omega
  exact fill_two ht hr inter_subset_right hc sdiff_subset
    (disjoint_left.mpr fun _ hj hy => (mem_sdiff.mp hy).2 hj) hl
    (fun _ _ T hp hv _ => hh i hi T hp hv fun hm => (hu hm).elim)

theorem gap_large (hb : 2*k+1 < b) : k*b < b.choose 2 := by
  have hh := Nat.choose_two_right b
  rw [hh]
  have hw := Nat.mul_le_mul_right b (show 2*k+2 ≤ b by omega)
  have he : b*(b-1) = b*b-b := by rw [Nat.mul_sub,mul_one]
  rw [he]
  nlinarith [show 2*(k*b)+2 ≤ b*b-b by
    have : 2*(k*b)+2+b ≤ b*b := by nlinarith
    omega,Nat.mod_add_div (b*b-b) 2,Nat.mod_lt (b*b-b) (by decide : 0 < 2)]

theorem Near.outside_bad (h : Near G C t D) (hs : Large t b D)
    (hr : Dense G C t b D R) (hb : 2*error t+1 < b)
    (ha : A ∈ G) (hn : ¬ A ⊆ R) : A ∈ bad G C b := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  by_contra he
  exact (gap_large hb).not_ge ((h.outside_gap hs.two hr.low ha hx hx' he).trans hr.gaps)

theorem Near.core_bound (h : Near G C t D) (hs : Large t b D)
    (hr : Dense G C t b D R) (hb : 2*error t+1 < b) :
    (core G).card ≤ R.card + t*cost t := by
  have hu : core G ⊆ R ∪ core (bad G C b) := by
    intro i hi
    by_cases hn : i ∈ R
    · exact mem_union_left _ hn
    obtain ⟨A,ha,hi⟩ := mem_core.mp hi
    exact mem_union_right _ (in_core (h.outside_bad hs hr hb ha (fun h => hn (h hi))) hi)
  have he : bad G C b ⊆ G := union_subset (filter_subset _ _) (filter_subset _ _)
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((h.restrict he).core_le.trans (Nat.mul_le_mul_left _
      (h.linear hs.toScale h.close).2)) _))

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
