import Mettapedia.Combinatorics.WitnessRigidity.GapOrient
import Mettapedia.Combinatorics.WitnessRigidity.GapCross

/-!
# A common orientation gives a short description of each partner
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B} {g : ℕ}
variable [Fintype I] [Fintype J] {u v c : J → I}
variable {t : ℝ}

def reversals (u : J → I) (y z : Bits I) :=
  univ.filter (fun j => y (u j) ≠ z (u j))

omit [Fintype I] in
theorem agree_away (hm : Matching edge L R a b u v)
    (hy : Oriented u v univ y x) (hz : Oriented u v univ z x) :
    SameGap L R a b y z := by
  intro i hl hr
  have he (j) (_ : j ∈ (univ : Finset J)) : i ≠ u j ∧ i ≠ v j :=
    ⟨fun h => hl (h ▸ hm.left j),fun h => hr (h ▸ hm.right j)⟩
  exact (hy.2 _ he).symm.trans (hz.2 _ he)

omit [Fintype I] in
theorem same_pair (hy : Oriented u v univ y x) (hz : Oriented u v univ z x) (j : J) :
    (y (u j) || y (v j)) = (z (u j) || z (v j)) :=
  (hy.1 j (mem_univ _)).2.symm.trans (hz.1 j (mem_univ _)).2

omit [Fintype I] in
theorem reversals_count (hy : Oriented u v univ y x) (hz : Oriented u v univ z x)
    (h₁ : (opposition u v y z).card ≤ g) (h₂ : (opposition u v z y).card ≤ g) :
    (reversals u y z).card ≤ 2*g := by
  have hs : reversals u y z ⊆ opposition u v y z ∪ opposition u v z y := by
    intro j hj
    have hu := (mem_filter.mp hj).2
    have he := same_pair hy hz j
    cases ha : y (u j) <;> cases hb : z (u j) <;>
      simp_all [opposition]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem identify (hr : ∀ j, Reversible m (u j) (v j) t)
    {r : Bits I} (hy : Oriented u v univ y x) (hz : Oriented u v univ z x)
    (h₁ : m y ≠ 0) (h₂ : m z ≠ 0)
    (he : reversals u r y = reversals u r z) : y = z := by
  have hu (j : J) : y (u j) = z (u j) := by
    have hh := Finset.ext_iff.mp he j
    simp [reversals] at hh
    cases ha : r (u j) <;> cases hb : y (u j) <;> cases hc : z (u j) <;>
      simp_all only [iff_false,iff_true,
        Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,not_false_eq_true]
  have hv (j : J) : y (v j) = z (v j) := by
    cases h : y (u j)
    · simpa [← hu j,h] using same_pair hy hz j
    · exact (Bool.eq_false_iff.mpr ((hr j).vanish y h₁ h)).trans
        (Bool.eq_false_iff.mpr ((hr j).vanish z h₂ ((hu j).symm.trans h))).symm
  funext i
  by_cases hh : ∃ j, i = u j ∨ i = v j
  · obtain ⟨j,hj|hj⟩ := hh
    · exact hj.symm ▸ hu j
    · exact hj.symm ▸ hv j
  · push Not at hh
    exact (hy.2 i (fun j _ => hh j)).symm.trans (hz.2 i (fun j _ => hh j))

theorem Safe.multiplicity (h : Safe edge g L R E) (hs : Separate L R E)
    (hf : ∀ z, w z ≠ 0 → Paired L R p s z)
    (hm : Matching edge L R (p x) (s x) u v)
    (hr : ∀ j, Reversible m (u j) (v j) t)
    {S : Finset (Bits I)} {a : Bits I}
    (hd : ∀ y ∈ S, Partners E p s w x y ∧ m y ≠ 0 ∧ Oriented u v univ y a) :
    S.card ≤ ((univ : Finset J).powerset.filter (fun T => T.card ≤ 2*g)).card := by
  rcases S.eq_empty_or_nonempty with h₀|⟨z,hz⟩
  · simp [h₀]
  have hh (r s' : Bits I) (ha : r ∈ S) (hb : s' ∈ S) :
      (opposition u v r s').card ≤ g := by
    obtain ⟨⟨ha',he⟩,_,hr⟩ := hd _ ha
    obtain ⟨⟨hb',he'⟩,_,ht⟩ := hd _ hb
    exact h.matching hs he he' (hf _ ha') (hf _ hb') (agree_away hm hr ht) hm
  refine card_le_card_of_injOn (reversals u z) ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      reversals_count (hd _ hz).2.2 (hd _ hy).2.2 (hh _ _ hz hy) (hh _ _ hy hz)⟩
  · intro y hy y' hy'
    exact identify hr (hd _ hy).2.2 (hd _ hy').2.2 (hd _ hy).2.1 (hd _ hy').2.1

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
