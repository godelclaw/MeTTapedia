import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesRigidity

/-!
# Reusing previously purchased entries across rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

open ReadPartition

variable {R : Type*} [CommRing R] [CharP R 2] [Nontrivial R]

variable {E : (Finset V → R) → Finset V → Finset W → R}
  {D : Finset V → Finset W → Finset (Finset V)} {f : Finset V → R} {q : ℕ}
  {d : (Finset V → R) → Finset V → Finset W → Finset (Finset V)}

def request (D : Finset V → Finset W → Finset (Finset V)) (I : Finset (Finset V)) :=
  I.biUnion fun s => univ.biUnion (D s)

omit [Fintype V] [DecidableEq W] in
theorem Certifies.batch (h : Certifies E f D) (he : Section E)
    (I cache : Finset (Finset V)) :
    (I.biUnion powerset) \ cache ⊆ request D I \ cache :=
  sdiff_subset_sdiff_left _ (biUnion_mono fun s _ => h.cover he s)

theorem Optimal.batch (h : Optimal E d) (x : Finset V → R) (I cache : Finset (Finset V)) :
    request (d x) I \ cache = (I.biUnion powerset) \ cache := by
  refine Subset.antisymm (sdiff_subset_sdiff_left _ ?_) ((h.valid x).batch h.fixed _ _)
  apply biUnion_mono
  intro s _
  rw [biUnion_subset]
  intro t _ a ha
  exact ((h.tight s x).unique (h.fixed.detects s) ha).1

variable {M : Type*} [AddCommMonoid M]

omit [Fintype V] in
theorem Certifies.price [Preorder M] [AddLeftMono M] (h : Certifies E f D) (he : Section E)
    (s : Finset V) (w : Finset V → M) (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ s.powerset, w a ≤ ∑ t, ∑ a ∈ D s t, w a :=
  (h.local_row s).weighted (he.detects s) w hw

theorem Optimal.price (h : Optimal E d) (x : Finset V → R)
    (s : Finset V) (w : Finset V → M) :
    ∑ t, ∑ a ∈ d x s t, w a = ∑ a ∈ s.powerset, w a :=
  (h.tight s x).weighted (h.fixed.detects s) w

omit [Nontrivial R] in
theorem simultaneous (R : Type*) [CommRing R] [CharP R 2]
    (hq : Capacity (Fintype.card V) (Fintype.card W) q) :
    ∃ (E : (Finset V → R) → Finset V → Finset W → R)
      (D : Finset V → Finset W → Finset (Finset V)),
      Optimal E (fun _ => D) ∧ ∀ s t, (D s t).card ≤ q := by
  obtain ⟨E,D,he,hv,hb,ht⟩ := sufficient (R := R) hq le_rfl
  exact ⟨E,D,⟨he,hv,fun _ => ht⟩,hb⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
