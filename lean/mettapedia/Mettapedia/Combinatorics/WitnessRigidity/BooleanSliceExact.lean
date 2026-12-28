import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceProbe

/-!
# Which signed combinations of partial projections suffice?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

variable {w : Finset V → R}

def Recovers (F : Visible V) (w : Finset V → R) (k : ℕ) :=
  ∀ f : MvPolynomial V R, Covers F k f →
    (∀ s : Finset V, s.card < k → eval (point R s) f = 0) →
    homogeneousComponent k (layer w f) = slice k (fun s => eval (point R s) f)

theorem necessary (hr : Recovers F w k) (hk : k ≤ Fintype.card V)
    (hu : F u) (hs : u.card ≤ k) : ∑ t ∈ supersets u, w t = 1 := by
  obtain ⟨t,ht,_,he⟩ := exists_subsuperset_card_eq (subset_univ u) hs (by rwa [card_univ])
  let d := doubled u t
  have hd : repeats d = u := repeats_doubled ht
  have hh : d.support.card = k := by rw [show d.support = t from support_doubled _ _,he]
  have hc : Covers F k (monomial d (1 : R)) := by
    intro e h _
    rw [mem_singleton.mp (support_monomial_subset h),hd]
    exact hu
  have hz : ∀ s : Finset V, s.card < k → eval (point R s) (monomial d 1) = 0 := by
    intro s h
    rw [evaluate,ite_eq_right (fun hs => by have := card_le_card hs; omega)]
  have heq := hr _ hc hz
  have hall : Covers (⊤ : Visible V) k (monomial d (1 : R)) := fun _ _ _ => trivial
  rw [← minimum_eq (beta_balanced R ⊤) (fun _ _ _ _ => trivial) hall hz,← hh] at heq
  have hp := congrArg (eval (fun _ => 1)) heq
  rw [probe,probe,hd,beta_balanced R ⊤ u trivial] at hp
  exact hp

def truncate (F : Visible V) (k : ℕ) : Visible V := fun t => F t ∧ t.card ≤ k

omit [Fintype V] [DecidableEq V] in
theorem lower_truncate (hf : Lower F) (k : ℕ) : Lower (truncate F k) :=
  fun _ _ h hu => ⟨hf h hu.1,(card_le_card h).trans hu.2⟩

theorem recovers_iff (hf : Lower F) (hk : k ≤ Fintype.card V) :
    Recovers F w k ↔ Balanced (truncate F k) w := by
  constructor
  · exact fun h _ hu => necessary h hk hu.1 hu.2
  intro hw f hc hz
  apply minimum_eq hw (lower_truncate hf k) _ hz
  intro d hd hs
  exact ⟨hc d hd hs,(card_le_card (filter_subset _ _)).trans hs⟩

theorem balanced_unique (hw : Balanced F w) (hf : Lower F)
    (ho : ∀ t, ¬ F t → w t = 0) : w = beta R F := by
  funext t
  induction n : Fintype.card V - t.card using Nat.strongRec generalizing t with
  | ind k ih =>
    by_cases ht : F t
    · have h := (hw t ht).trans (beta_balanced R F t ht).symm
      have hm : t ∈ supersets t := mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩
      rw [← sum_erase_add _ w hm,← sum_erase_add _ (beta R F) hm] at h
      have hh : ∑ s ∈ (supersets t).erase t, w s =
          ∑ s ∈ (supersets t).erase t, beta R F s := by
        apply sum_congr rfl
        intro s hs
        obtain ⟨hn,hs⟩ := mem_erase.mp hs
        have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨(mem_filter.mp hs).2,Ne.symm hn⟩)
        have := card_le_univ s
        exact ih _ (by omega) s rfl
      rw [hh] at h
      exact add_left_cancel h
    simp [ho t ht,beta,zero_off hf ht]

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
