import Mettapedia.Combinatorics.WitnessRigidity.ProbeScale

/-!
# Recovery at a power of two times the minimum

At the limiting distance the difference could fill the entire
weight budget. Testing a single pivot fibre at one higher order
eliminates this last possibility.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} [DecidableEq K]

theorem meets_every_cell (p : Pivot f Y) (ne : f ≠ g)
    (h : Vanishes (f-g) (Y.card+(k+1))) (u : weight f + weight g ≤ 2^(Y.card+(k+1)))
    (hy : y ⊆ Y) : 0 < weight (piece (f-g) Y y) := by
  have w := h.minimum (weight_pos.mpr (by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
    exact ⟨x,by simpa only [Pi.sub_apply,Ne,sub_eq_zero] using hx⟩))
  have sub : hits (f-g) ⊆ hits f ∪ hits g := by
    intro x hx
    by_contra n
    simp [mem_hits] at n
    exact mem_hits.mp hx (by simp [n.1,n.2])
  have le : weight (f-g) ≤ (hits f ∪ hits g).card := card_le_card sub
  have z : (hits f ∪ hits g).card + (hits f ∩ hits g).card = weight f + weight g :=
    card_union_add_card_inter ..
  obtain ⟨x,hx⟩ := p.nonempty hy
  obtain ⟨a,b⟩ := mem_cell.mp hx
  have c : g x = 0 := by
    by_contra hz
    have := card_pos.mpr (show (hits f ∩ hits g).Nonempty from
      ⟨x,mem_inter.mpr ⟨mem_hits.mpr a,mem_hits.mpr hz⟩⟩)
    omega
  exact weight_pos.mpr ⟨x,by simp [piece,b,c,a]⟩

theorem one_deeper (p : Pivot f Y)
    (h : Vanishes (f-g) (Y.card+(k+1))) (u : weight f + weight g ≤ 2^(Y.card+(k+1)))
    (extra : Vanishes (piece (f-g) Y ∅) (k+2)) : f = g := by
  by_contra n
  have lower (y) (hy : y ∈ Y.powerset) : 2^(k+1) ≤ (cell (f-g) Y y).card := by
    have s := mem_powerset.mp hy
    have v : Vanishes (piece (f-g) Y y) (k+1) := by
      intro T ht
      rw [piece_test _ s]
      have := card_union_le Y T
      split_ifs with d
      · have ht' : (Y ∪ T).card < Y.card + (k+1) := by omega
        have v := h.constant ht'.le (y := y) (s.trans subset_union_left)
        simpa [signed,h _ ht'] using v
      rfl
    rw [← piece_weight]
    exact v.minimum (meets_every_cell p n h u s)
  have high := extra.minimum (meets_every_cell p n h u (empty_subset _))
  rw [piece_weight,pow_succ'] at high
  have a : ∑ _ ∈ Y.powerset, 2^(k+1) < ∑ y ∈ Y.powerset, (cell (f-g) Y y).card :=
    sum_lt_sum lower ⟨∅,mem_powerset.mpr (empty_subset _),
      by have := Nat.two_pow_pos (k+1); omega⟩
  rw [sum_const_nat (fun _ _ => rfl),card_powerset,← pow_add,sum_cell_card] at a
  exact a.not_ge ((diff_le f g).trans u)

def dyadic (D : Finset ι) (k : ℕ) :=
  layers D D.card k ∪ grid D (k+1) 0

theorem dyadic_recovery (p : DegreeLE f D.card) (q : DegreeLE g D.card)
    (nonzero : coefficient f D ≠ 0) (lead : coefficient f D = coefficient g D)
    (w : weight f + weight g ≤ 2^(Dᶜ.card+(k+1)))
    (read : ∀ T ∈ dyadic D k, coefficient f T = coefficient g T) : f = g := by
  have hi : DegreeLE f Dᶜᶜ.card := by rwa [compl_compl]
  have lo : DegreeLE g Dᶜᶜ.card := by rwa [compl_compl]
  have c : coefficient f Dᶜᶜ ≠ 0 := by rwa [compl_compl]
  rw [coefficient_eq] at c
  have pivot : Pivot (twist f) Dᶜ := ⟨hi.on_complement,right_ne_zero_of_mul c⟩
  have e (T) (l : T.card < Dᶜ.card+(k+1) ∨ (Dᶜ ⊆ T ∧ T.card = Dᶜ.card+(k+1))) :
      face (twist f - twist g) T ∅ = 0 := by
    by_cases v : T.card < Dᶜ.card
    · exact (hi.on_complement.sub lo.on_complement) T v
    have a : coefficient f Tᶜ = coefficient g Tᶜ := by
      by_cases d : Tᶜ = D
      · rwa [d]
      apply read
      rcases l with h|⟨s,t⟩
      · apply mem_union_left
        have := card_le_univ T
        have := card_le_univ D
        rw [layers_mem]
        rw [card_compl] at v h ⊢
        exact ⟨d,card_le_card sdiff_subset,by omega,by omega⟩
      apply mem_union_right
      have sub : Tᶜ ⊆ D := by simpa using compl_le_compl s
      have eq : D \ Tᶜ = T \ Dᶜ := by ext; simp [and_comm]
      rw [grid_mem,eq,card_sdiff_of_subset s,t,sdiff_eq_empty_iff_subset.mpr sub,card_empty]
      exact ⟨by omega,rfl⟩
    rw [coefficient_eq,coefficient_eq] at a
    have z := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) a
    simpa only [face,Pi.sub_apply,sum_sub_distrib] using sub_eq_zero.mpr z
  have extra : Vanishes (piece (twist f - twist g) Dᶜ ∅) (k+2) := by
    intro T ht
    rw [piece_test _ (empty_subset _),ite_eq_left (show Disjoint (∅ : Finset ι) T by simp)]
    apply e
    have := card_union_le Dᶜ T
    exact or_iff_not_imp_left.mpr fun _ => ⟨subset_union_left,by omega⟩
  have z := one_deeper pivot (fun T ht => e T (.inl ht)) (by simpa only [weight_twist] using w) extra
  funext x
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (congrFun z x)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
