import Mettapedia.Combinatorics.WitnessRigidity.ServiceRecode

/-!
# Independent repetition and a single edge that changes a capacity test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

def weight (n : ℕ) (r : X → ℚ) (x : Fin n → X) := ∏ i, r (x i)

omit [Fintype X] in
theorem weight_cons (r : X → ℚ) (n : ℕ) (x : X × (Fin n → X)) :
    weight (n+1) r (Fin.consEquiv (fun _ => X) x) = times r (weight n r) x := by
  simp [weight,Fin.prod_univ_succ,Fin.consEquiv,times]

theorem Profile.power (h : Profile d s r w) (n : ℕ) :
    Profile (repeatMap n d) (repeatMap n s) (weight n r) (weight n w) := by
  induction n with
  | zero =>
    refine ⟨by simp [weight],by simp [weight],by simp [weight],?_,?_⟩
    · intro u
      rcases u.eq_empty_or_nonempty with h₀|⟨x,hx⟩
      · simp [h₀,weight,access]
      have he : access (repeatMap 0 d) (repeatMap 0 s) u = univ := by
        exact eq_univ_of_forall (fun _ => mem_access.mpr ⟨x,hx,fun i => Fin.elim0 i⟩)
      rw [he]
      have ht := card_le_univ u
      simp [weight] at ht ⊢
      exact_mod_cast ht
    · intro f
      simp [weight]
  | succ n ih =>
    refine (h.product ih).recode (Fin.consEquiv (fun _ => X)) (Fin.consEquiv (fun _ => Z))
      ?_ (weight_cons r n) (weight_cons w n)
    intro x z
    rw [repeat_cons,repeat_cons,OrderIso.le_iff_le]

variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}

theorem Profile.decrease (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') {k : ℚ} (hk : 0 ≤ k)
    {x : X} {z : Z} (hx : k < r x) (hz : w z < k) (hxz : d' x ≤ s' z) :
    excess w' k < excess w k := by
  by_contra! hn
  have hm := he.subset (high r' k)
  have hl : loss d' s' k (high r' k) ≤ loss d s k (high r' k) := by
    unfold loss
    gcongr
  have ht := (h'.attains hk).symm.trans_le (hl.trans (h.upper _ _))
  have hc := h.cut k _ _ hm ((h'.attains hk).trans (le_antisymm ht hn))
  have hu : x ∈ high r' k := hc.1 (mem_filter.mpr ⟨mem_univ _,hx⟩)
  exact hz.not_ge (hc.2.2.1 z (mem_access.mpr ⟨x,hu,hxz⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
