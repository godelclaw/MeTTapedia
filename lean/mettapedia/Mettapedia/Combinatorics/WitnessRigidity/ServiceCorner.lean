import Mettapedia.Combinatorics.WitnessRigidity.ServiceAxis

/-!
# Optimal product interventions reduce to a line or two incident steps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

theorem Pattern.localize (hp : Pattern A B w k E) (hw : ∀ z, 0 ≤ w z)
    (hm : ∀ u v, A u v → w u ≤ w v) {m : ℕ}
    (hc : ∀ i, (E i).card ≤ m)
    (htwo : ∀ i j, j ≠ i → (E i).Nonempty → (E j).Nonempty → 2 ≤ m) :
    Line A B w k n m ∨ (2 ≤ m ∧ Corner B w k n) := by
  obtain ⟨a,b,ha,hb,hr⟩ := hp
  obtain ⟨y,i,z,hz,hi,hy⟩ := interpolate (R := fun i => pathOn A B (E i)) hw ha hb hr
  rcases hy with hy|⟨hy,j,hne,u,hu,hj⟩
  · exact Or.inl ⟨y,i,E i,hc i,y i,z,hy.trans_eq (atSite_self _ _ _).symm,hz,hi⟩
  have hk : 0 < k := lt_of_le_of_lt (prod_nonneg fun _ _ => hw _) hb
  have hy₀ : 0 < weight n w y := hk.trans_eq hy.symm
  have hs (l) := (atSite_self w y l).trans hy
  have hg (l : Fin n) (x t : Z) (h : A x t) : atSite w y l x ≤ atSite w y l t :=
    atSite_le hw y l (hm x t h)
  obtain ⟨p,q,hp,hq,hq',he⟩ := enters (hg j) hj (k := k) hu (hs j).le
  obtain ⟨s,t,hs',ht,ht',hx⟩ := exits (hg i) hi (k := k) (hs i).ge hz
  rcases hq.eq_or_lt with hq|hq
  · rcases hs'.eq_or_lt with hs'|hs'
    · exact Or.inr ⟨htwo i j hne ⟨t,ht'⟩ ⟨q,hq'⟩,corner hne hy he
        ((atSite_eq hw hy₀ j).mp (hq.trans (hs j).symm))
        ((atSite_lt hw hy₀ j).mp (hq.trans_lt hp)) hx
        ((atSite_eq hw hy₀ i).mp (hs'.symm.trans (hs i).symm))
        ((atSite_lt hw hy₀ i).mp (ht.trans_eq hs'))⟩
    exact Or.inl ⟨y,i,E i,hc i,s,t,hs',ht,single_path hx ht'⟩
  exact Or.inl ⟨y,j,E j,hc j,p,q,hp,hq,single_path he hq'⟩

theorem Pattern.cost (hp : Pattern A B w k E) (hw : ∀ z, 0 ≤ w z)
    (hm : ∀ u v, A u v → w u ≤ w v) {m : ℕ} (hm₀ : (∑ i, (E i).card) ≤ m) :
    Line A B w k n m ∨ (2 ≤ m ∧ Corner B w k n) := by
  apply hp.localize hw hm (fun i => (single_le_sum (f := fun i => (E i).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hm₀)
  intro i j hne hi hj
  have h₂ : (E j).card + (E i).card ≤ m := by
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun i => (E i).card)
      (subset_univ {j,i}) (fun _ _ _ => Nat.zero_le _)
    simpa [hne] using hle.trans hm₀
  have h₁ := card_pos.mpr hj
  have h₃ := card_pos.mpr hi
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
