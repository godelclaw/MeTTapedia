import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalMobius

/-!
# Shrinking signed masks to a measured set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset

variable {R : Type*} [CommRing R]
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] {u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

def Balanced (F : Visible V) (w : Finset V → R) :=
  ∀ s, F s → ∑ t ∈ supersets s, w t = 1

def beta (R : Type*) [CommRing R] (F : Visible V) (s : Finset V) : R :=
  (coefficient F s : R)

theorem beta_balanced (R : Type*) [CommRing R] (F : Visible V) :
    Balanced F (beta R F) := by
  intro s hs
  unfold beta
  rw [← Int.cast_sum,upper_sum,ite_eq_left hs,Int.cast_one]

variable {w : Finset V → R}

def mass (w : Finset V → R) (u s : Finset V) :=
  ∑ t ∈ univ with t ∩ u = s, w t

theorem upper_mass (hw : Balanced F w) (hf : Lower F) (hu : F u) (r : Finset V) :
    ∑ s ∈ supersets r, mass w u s = if r ⊆ u then 1 else 0 := by
  let A := univ.filter (fun t : Finset V => r ⊆ t ∩ u)
  have he : ∀ t ∈ A, t ∩ u ∈ supersets r := fun t ht =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  have hh (s) (hs : s ∈ supersets r) :
      mass w u s = ∑ t ∈ A with t ∩ u = s, w t := by
    have hr := (mem_filter.mp hs).2
    unfold mass
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [A,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.symm ▸ hr,h⟩,And.right⟩
  rw [sum_congr rfl hh,sum_fiberwise_of_maps_to he]
  by_cases h : r ⊆ u
  · have eq : A = supersets r := by ext t; simp [A,supersets,subset_inter_iff,h]
    rw [eq,hw _ (hf h hu),ite_eq_left h]
  have eq : A = ∅ := by ext t; simp [A,subset_inter_iff,h]
  rw [eq,sum_empty,ite_eq_right h]

theorem mass_eq (hw : Balanced F w) (hf : Lower F) (hu : F u) (s : Finset V) :
    mass w u s = if s = u then 1 else 0 := by
  induction n : Fintype.card V - s.card using Nat.strongRec generalizing s with
  | ind k ih =>
    have he := upper_mass hw hf hu s
    have hh : (∑ t ∈ supersets s, if t = u then (1 : R) else 0) = if s ⊆ u then 1 else 0 := by
      simp [supersets]
    have hs : s ∈ supersets s := mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩
    have ha := he.trans hh.symm
    rw [← sum_erase_add _ (mass w u) hs,← sum_erase_add _ (fun t => if t = u then 1 else 0) hs] at ha
    have hb : ∑ t ∈ (supersets s).erase s, mass w u t =
        ∑ t ∈ (supersets s).erase s, if t = u then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hn,ht⟩ := mem_erase.mp ht
      have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨(mem_filter.mp ht).2,Ne.symm hn⟩)
      have := card_le_univ t
      exact ih _ (by omega) t rfl
    rw [hb] at ha
    exact add_left_cancel ha

theorem restrict_sum {M : Type*} [AddCommGroup M] [Module R M] (hw : Balanced F w) (hf : Lower F)
    (hu : F u) (f : Finset V → M) :
    ∑ t, w t • f (t ∩ u) = f u := by
  rw [← sum_fiberwise univ (fun t => t ∩ u)]
  have he (s : Finset V) :
      (∑ t ∈ univ with t ∩ u = s, w t • f (t ∩ u)) = mass w u s • f s := by
    rw [mass,Finset.sum_smul]
    apply sum_congr rfl
    intro t ht
    rw [(mem_filter.mp ht).2]
  simp only [he,mass_eq hw hf hu,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
