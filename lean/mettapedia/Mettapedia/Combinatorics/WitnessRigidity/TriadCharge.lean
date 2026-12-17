import Mettapedia.Combinatorics.WitnessRigidity.TriadMixed
import Mettapedia.Combinatorics.WitnessRigidity.TriadSmall

/-!
# Bounding the number of sites by local detection and isolation
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

open PairShift
variable {I Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y} {L : I → F → F → Z}

omit [Module F Y] [Module F Z] in
theorem reject (sound : ∀ p, q p = 0 → Valid p.1 p.2.1) (L : I → F → F → Z)
    (s : Finset I) (a : q (∑ i ∈ s, (block L i).v) = 0) : s = ∅ := by
  by_contra ne
  obtain ⟨i,u⟩ := nonempty_iff_ne_empty.mpr ne
  have y : (∑ j ∈ s, (block L j).v).2.1 i = 1 := by
    rw [Prod.snd_sum,Prod.fst_sum,Finset.sum_apply,sum_eq_single_of_mem i u]
    · exact (forbidden L i).2
    intro j _ n
    simp [block,Four.v,Four.p,Four.t,atSite,n.symm]
  have x : (∑ j ∈ s, (block L j).v).1 i = 0 := by
    rw [Prod.fst_sum,Finset.sum_apply,sum_eq_single_of_mem i u]
    · exact (forbidden L i).1
    intro j _ n
    simp [block,Four.v,Four.p,Four.t,atSite]
  exact one_ne_zero (y.symm.trans (sound _ a i x))

variable [Fintype I] [Module.Finite F Y] [Module.Finite F Z]

theorem charge (h : Quadratic q) (e : q 0 = 0) (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    (C : Finset I) (U : Submodule F Y)
    (ok : ∀ i ∉ C, ∀ x, (block L i).mem x → q x = 0)
    (off : ∀ i ∉ C, ∀ j ∉ C, i ≠ j → ∀ u, (block L i).mem u →
      ∀ v, (block L j).mem v → polar q u v ∈ U) :
    Fintype.card I ≤ finrank F Z + finrank F U * 4 + #C := by
  have t := mixed h e U (vertical I Z) (univ \ C) (block L) (vert L)
    (fun i a => ok i (mem_sdiff.mp a).2)
    (fun i a j b => off i (mem_sdiff.mp a).2 j (mem_sdiff.mp b).2)
    (fun t _ => reject sound L t)
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at t
  omega

theorem small_case (h : Quadratic q) (e : q 0 = 0) (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    {E : Point I Z} (ok : ∀ i u, (block L i).mem u → q u = 0)
    (pair : ∀ i j, i ≠ j → ∀ u, (block L i).mem u → ∀ v, (block L j).mem v → Can q E (u+v))
    (p : Flat (view E h e).axis (fun i => (block L i).mem)) :
    Fintype.card I ≤ finrank F Z + 18 := by
  obtain ⟨C,U,b,d,t⟩ := mixed_plane E h e ok pair p
  have g := charge h e sound C U (fun i _ => ok i) t
  omega

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
