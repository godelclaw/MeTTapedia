import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceRepairs

/-!
# At an equality the partner of a left coordinate depends only on the left color
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

omit [Fintype G] in
theorem pair_face {f : Word G → Bool} (hp : Alternates p) (h : Isolated p f)
    (hx : p x = f x) {i j : Site G} (hi : Safe f x i) (hj : Safe f x j) :
    Face f x {i,j} := by
  intro y he
  have hh (u v : Word G) (hv : Safe f u j) (hu : ∀ a, a ≠ j → u a = v a) :
      f u = f v := by
    rcases line hu with rfl|rfl
    · rfl
    exact hv
  by_cases hv : x i = y i
  · apply hh _ _ hj
    intro a ha
    by_cases hw : a = i
    · rwa [hw]
    exact he _ (by simp [ha,hw])
  apply hi.trans
  apply hh _ _ (h _ ((correct_safe hp hx i).mp hi) j)
  intro z hz
  by_cases heq : z = i
  · subst z
    cases ha : x i <;> cases hb : y i <;> simp_all
  exact (flip_away heq x).trans (he z (by simp [heq,hz]))

def mate (ψ : Equiv.Perm G) (a : NZ G) (g : G) : NZ G :=
  ⟨ψ (g + a.val) - ψ g, sub_ne_zero.mpr fun he => move_ne a g (ψ.injective he)⟩

def pair (a b : NZ G) : Finset (Site G) := {.inl a,.inr b}

theorem matched (h : Binary G) (hp : Alternates p) (hx : p x ≠ test ψ p x) (a : NZ G) :
    Witness (test ψ p) 2 x (pair a (mate ψ a (left x))) := by
  have hi := (isolated h hp ψ) x hx (.inl a)
  have he := error_neighbor hp (isolated h hp ψ) hx (.inl a)
  have hs : Safe (test ψ p) (flip (.inl a) x) (.inl a) := by
    rw [Safe,twice]
    exact hi.symm
  have ht : Safe (test ψ p) (flip (.inl a) x) (.inr (mate ψ a (left x))) := by
    rw [correct_safe hp he,(neighbors h ..).2,(left_flip h x a).1,(left_flip h x a).2,
      ← (error ..).mp hx]
    simp [mate]
  refine ⟨by simp [pair],?_⟩
  have hh := (pair_face hp (isolated h hp ψ) he hs ht).move (i := .inl a) (by simp)
  rwa [twice] at hh

theorem faced [Nonempty (NZ G)] (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G) :
    Faced (test ψ p) 2 := by
  intro z
  by_cases hz : p z = test ψ p z
  · obtain ⟨u,v,he⟩ := repairs h hp hz
    refine ⟨pair u v,by simp [pair],pair_face hp (isolated h hp ψ) hz ?_ ?_⟩
    · exact (mem_free z _).mp (by simp [he])
    exact (mem_free z _).mp (by simp [he])
  obtain ⟨a⟩ := ‹Nonempty (NZ G)›
  exact ⟨_,matched h hp hz a⟩

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
