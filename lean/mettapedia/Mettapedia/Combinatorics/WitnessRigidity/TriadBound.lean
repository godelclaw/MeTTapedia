import Mettapedia.Combinatorics.WitnessRigidity.TriadLarge

/-!
# One correcting direction through triples costs only a bounded surplus

The scalar on a pair or triple is arbitrary. No consistency rule for
these scalars is assumed, and witnesses may be nonunique.
Only four single letters per site are used.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

open PairShift
variable {I Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y} {L : I → F → F → Z}
variable [Fintype I] [Module.Finite F Y] [Module.Finite F Z]

theorem bound (h : Quadratic q) (e : q 0 = 0)
    (sound : ∀ p, q p = 0 → Valid p.1 p.2.1) {E : Z}
    (r : Family q (vertical I Z E) (fun i => (block L i).mem)) :
    Fintype.card I ≤ finrank F Z + 18 := by
  let d := view (vertical I Z E) h e
  rcases split d.axis (fun i => (block L i).mem) with small|large
  · exact small_case h e sound r.ok r.pair small
  have t := tall_case d sound r large
  omega

theorem trits {K : Type*} [Fintype K] {p : Point I (Vec K) → Y}
    (h : Quadratic p) (e : p 0 = 0) (sound : ∀ x, p x = 0 → Valid x.1 x.2.1)
    (w : I → F → F → Vec K) (E : Vec K)
    (ok : ∀ i a b, a ≠ 0 → p (atSite w i a b) = 0)
    (pair : ∀ i j, i ≠ j → ∀ a b c d : F, a ≠ 0 → c ≠ 0 →
      ∃ s : F, p (atSite w i a b + atSite w j c d + s • vertical I (Vec K) E) = 0)
    (triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c d u v : F,
      a ≠ 0 → c ≠ 0 → u ≠ 0 →
      ∃ s : F, p (atSite w i a b + atSite w j c d + atSite w k u v +
        s • vertical I (Vec K) E) = 0) :
    Fintype.card I ≤ Fintype.card K + 18 := by
  rw [← finrank_pi F (ι := K)]
  apply bound h e sound (L := w) (E := E)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i x t
    obtain ⟨a,b,r,_,rfl⟩ := member t
    exact ok _ _ _ r
  · intro i j ij x t y s
    obtain ⟨a,b,r,_,rfl⟩ := member t
    obtain ⟨c,d,l,_,rfl⟩ := member s
    exact pair _ _ ij _ _ _ _ r l
  intro i j k ij ik jk x t y s z f
  obtain ⟨a,b,r,_,rfl⟩ := member t
  obtain ⟨c,d,l,_,rfl⟩ := member s
  obtain ⟨u,v,m,_,rfl⟩ := member f
  exact triple _ _ _ ij ik jk _ _ _ _ _ _ r l m

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
