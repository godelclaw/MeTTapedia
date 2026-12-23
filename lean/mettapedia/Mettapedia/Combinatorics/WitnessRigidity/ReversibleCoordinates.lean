import Mettapedia.Combinatorics.WitnessRigidity.ReversibleRequirements

/-!
# When the orbit bound is tight

If every subset of one size occurs as the whole set of shared answers
of a memory state and the count is tight, these subsets are coordinates
on the memory. Updates transport them exactly. This also determines the
entire population admitted at each memory state.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction Disclosure

variable {I A M : Type*} [DecidableEq I] {s B : Finset I}
    {letter : A → Perm I} {K : Machine A I M}

theorem orbit_card (u : orbit (Perm I) B) : u.val.card = B.card := by
  obtain ⟨_,g,rfl⟩ := u
  exact size ..

def coordinates (letter : A → Perm I) (s : Finset I) (K : Machine A I M)
    (e : M ≃ orbit (Perm I) B) :=
  ∀ u, shared member (support letter s K u) = (↑(e u).val : Set I)

theorem identify [Fintype I] [Finite M] (tight : Nat.card M ≤ (Fintype.card I).choose B.card)
    (all : ∀ D : Finset I, D.card = B.card →
      ∃ v, shared member (support letter s K v) = (↑D : Set I)) :
    ∃ e : M ≃ orbit (Perm I) B, coordinates letter s K e := by
  choose state eq using fun D : orbit (Perm I) B => all D.val (orbit_card D)
  have inj : Function.Injective state := by
    intro D E same
    apply Subtype.ext
    apply coe_injective
    rw [← eq,← eq E,same]
  let iso := Equiv.ofBijective state (inj.bijective_of_nat_card_le (by rwa [orbit_size]))
  refine ⟨iso.symm,fun u => ?_⟩
  have law := eq (iso.symm u)
  have cancel : state (iso.symm u) = u := iso.apply_symm_apply _
  rwa [cancel] at law

namespace coordinates

variable {e : M ≃ orbit (Perm I) B}

theorem walk (c : coordinates letter s K e) (u : M) (l : List A) :
    (e (K.walk u l)).val = product letter l • (e u).val := by
  apply eq_of_subset_of_card_le _ (by rw [size,orbit_card,orbit_card])
  rw [← coe_subset,coe_smul_finset,← c,← c u,← shared_moves equivariant_member]
  exact fun _ good z hz => good z (advance letter s K u l hz)

theorem update (c : coordinates letter s K e) (u : M) (a : A) :
    (e (K.update u a)).val = letter a • (e u).val := by
  simpa [Machine.walk,product] using c.walk u [a]

theorem answer (c : coordinates letter s K e) (ok : correct letter s member K) (u : M) :
    K.answer u ∈ (e u).val :=
  (c u).le (compatible letter s member K ok u)

theorem support_eq (c : coordinates letter s K e) (gen : generates letter) (u : M) :
    support letter s K u = worlds s.card (e u).val := by
  ext z
  constructor
  · intro mem
    refine ⟨?_,fun i hi => (c u).ge hi z mem⟩
    obtain ⟨l,_,rfl⟩ := mem
    exact size ..
  intro hz
  have sub : (e K.start).val ⊆ s := fun i hi => (c K.start).ge hi s (start_mem ..)
  let v : orbit (Perm I) (e K.start).val :=
    ⟨(e u).val,move ((orbit_card _).trans (orbit_card _).symm)⟩
  obtain ⟨g,gs,gu⟩ := reach_both sub v hz
  obtain ⟨l,rfl⟩ := gen g
  exact ⟨l,e.injective (Subtype.ext ((c.walk _ l).trans gu)),gs⟩

end coordinates
end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
