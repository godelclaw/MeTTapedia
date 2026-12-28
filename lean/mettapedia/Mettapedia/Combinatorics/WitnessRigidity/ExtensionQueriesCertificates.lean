import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesLaw

/-!
# Certificates can depend on the input table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 2] [Nontrivial R]

variable {E : (Finset V → R) → Finset V → Finset W → R}
  {D : Finset V → Finset W → Finset (Finset V)} {f : Finset V → R} {q : ℕ}

def Certifies (E : (Finset V → R) → Finset V → Finset W → R)
    (f : Finset V → R) (D : Finset V → Finset W → Finset (Finset V)) : Prop :=
  ∀ s t g, (∀ a ∈ D s t, f a = g a) → E f s t = E g s t

def flip (f : Finset V → R) (a x : Finset V) := f x + if x = a then 1 else 0

omit [CharP R 2] [Fintype V] in
theorem changes {a : Finset V} {s : Finset (Finset V)} (ha : a ∈ s) :
    ∑ x ∈ s, f x ≠ ∑ x ∈ s, flip f a x := by
  simp [flip,sum_add_distrib,ha]

omit [CharP R 2] [Nontrivial R] [Fintype V] [Fintype W] [DecidableEq W] in
theorem Certifies.stable (hd : Certifies E f D) (s : Finset V)
    (b : Finset (Finset W)) {a : Finset V} (ha : a ∉ b.biUnion (D s)) :
    ∑ t ∈ b, E f s t = ∑ t ∈ b, E (flip f a) s t := by
  refine sum_congr rfl fun t ht => hd _ _ _ fun x hx => ?_
  have h : x ≠ a := by
    rintro rfl
    exact ha (mem_biUnion.mpr ⟨_,ht,hx⟩)
  simp [flip,h]

omit [Fintype V] [DecidableEq W] in
theorem Certifies.cover (hd : Certifies E f D) (h : Section E) (s : Finset V) :
    s.powerset ⊆ (univ : Finset (Finset W)).biUnion (D s) := by
  intro a ha
  by_contra hn
  apply changes (f := f) ha
  rw [← h.row,← h.row,powerset_univ]
  exact hd.stable _ _ hn

omit [Fintype V] in
theorem Certifies.strict (hd : Certifies E f D) (h : Section E) (s : Finset V) :
    s.powerset.erase s ⊆ (univ.erase (univ : Finset W)).biUnion (D s) := by
  intro a ha
  by_contra hn
  apply changes (f := f) ha
  rw [← h.below,← h.below,powerset_univ]
  exact hd.stable _ _ hn

omit [Fintype V] [CharP R 2] [DecidableEq W] in
theorem Certifies.diagonal (hd : Certifies E f D) (h : Section E) (s : Finset V) :
    s ∈ D s univ := by
  by_contra hn
  have hh := hd s univ (flip f s) (by
    intro x hx
    have he : x ≠ s := fun he => hn (he ▸ hx)
    simp [flip,he])
  simp [h.read,flip] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
