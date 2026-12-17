import Mettapedia.Combinatorics.WitnessRigidity.ScaleProbes

/-!
# Separating affine hulls with a single coefficient

A pin distinguishes every top exchange from the reference monomial.
For the mixed lower-layer probe the separating equation is equality
of the two removed bits.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {l : ι}

theorem instance_sparse (p : Instance D f) (pos : 2 ≤ r) : Sparse D r f := by
  refine ⟨p.degree,p.leading,?_⟩
  have a : weight f ≤ 2 * 2^Dᶜ.card := by have := p.small; omega
  have b := Nat.mul_le_mul_right (2 * 2^Dᶜ.card - weight f)
    (Nat.pow_le_pow_right (by decide : 0 < 2) pos)
  rw [Nat.mul_sub,Nat.mul_sub] at b
  have := p.small
  unfold Below
  omega

theorem swap_sparse (h : T ∈ grid D k k) (p : 0 < k) (le : k ≤ r) :
    Sparse D r (swapped D T) := by
  obtain ⟨deg,c,_⟩ := exchange_lead h p
  refine ⟨deg,by rw [c]; decide,?_⟩
  have a := exchange_weight h
  have b := Nat.mul_le_mul_right (2 * 2^Dᶜ.card - weight (swapped D T))
    (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [Nat.mul_sub,Nat.mul_sub] at b
  have := base_weight D
  unfold Below
  omega

omit [Fintype ι] in
theorem different_pin (n : ¬ D ⊆ T) : ¬ Equations (monomial F D) (swapped D T) := by
  obtain ⟨a,ha,miss⟩ := Finset.not_subset.mp n
  have v : Holds (monomial F D) (fun x => bit F a x - 1) := by
    intro x h
    have d : D ⊆ x := by simpa [monomial] using h
    simp [bit,d ha]
  intro eq
  have z := (eq _ ((LinearForm.bit F a).sub (LinearForm.const 1))).mp v T
    (by simp [swapped,monomial,n])
  simp [bit,miss] at z

omit [Fintype ι] in
theorem opposite_diagonals (e : D \ T = {i,l}) (ne : i ≠ l) :
    ¬ Equations (corner D T i l) (corner D T i l - monomial F T) := by
  obtain ⟨di,ni⟩ := mem_sdiff.mp (show i ∈ D \ T by rw [e]; simp)
  obtain ⟨dl,nl⟩ := mem_sdiff.mp (show l ∈ D \ T by rw [e]; simp)
  have both : Holds (corner D T i l - monomial F T) (fun x => bit F i x - bit F l x) := by
    intro x hx
    by_cases sub : T ⊆ x
    · have law := diag_iff e sub
      by_cases a : i ∈ x <;> by_cases b : l ∈ x <;>
        simp [corner,monomial,insert_subset_iff,sub,law,a,b,bit] at hx ⊢
    have d : D ⊆ x := by simpa [corner,monomial,insert_subset_iff,sub] using hx
    simp [bit,d di,d dl]
  have miss : l ∉ insert i T := by simp [ne.symm,nl]
  have n : ¬ D ⊆ insert i T := fun s => miss (s dl)
  intro eq
  have z := (eq _ ((LinearForm.bit F i).sub (LinearForm.bit F l))).mpr both (insert i T)
    (by simp [corner,monomial,insert_subset_iff,n,miss])
  simp [bit,miss] at z

theorem mixed_sparse (h : T ∈ grid D 2 1) (e : D \ T = {i,l}) (pos : 2 ≤ r) :
    Sparse D r (corner D T i l) ∧ Sparse D r (corner D T i l - monomial F T) ∧
    coefficient (corner D T i l) D = 1 ∧ coefficient (corner D T i l - monomial F T) D = 1 := by
  obtain ⟨a,b⟩ := grid_mem.mp h
  have no := missing b (by decide)
  have ne : T ≠ D := fun he => no he.subset
  have neq (j : ι) : insert j T ≠ D := fun he => no ((subset_insert _ _).trans he.subset)
  have cap := sizes D T
  have cost (j : ι) : Cost (monomial F (insert j T)) D.card :=
    (monomial_cost F (insert j T)).mono
    (by have := card_insert_le j T; omega)
  have good : Cost (corner D T i l) D.card := ((monomial_cost F D).add (cost i)).add (cost l)
  have cf : coefficient (corner D T i l) D = 1 := by
    simp [corner,coefficient_add,coefficient_monomial,neq]
  have cg : coefficient (corner D T i l - monomial F T) D = 1 := by
    simp [coefficient_sub,cf,coefficient_monomial,ne]
  have := corner_weight h e
  have := base_weight D
  refine ⟨instance_sparse ⟨good.degree,by rw [cf]; decide,by omega⟩ pos,?_,cf,cg⟩
  exact instance_sparse ⟨(good.sub ((monomial_cost F T).mono (by omega))).degree,
    by rw [cg]; decide,by omega⟩ pos

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
