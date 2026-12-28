import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesExact
import Mettapedia.Combinatorics.WitnessRigidity.ReadPartitionConservation
import Mettapedia.Combinatorics.WitnessRigidity.ReadPartitionPrices

/-!
# Equality forces every optimal extension to have fixed affine outputs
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

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [CommRing R]
  [CharP R 2] [Nontrivial R] in
theorem Certifies.local_row (h : Certifies E f D) (s : Finset V) :
    Local (fun x => E x s) f (D s) := h s

omit [Fintype V] [DecidableEq W] [Nontrivial R] in
theorem Section.conserves (h : Section E) (s : Finset V) :
    Conserves s.powerset (fun _ x => x) 0 (fun x => E x s) := by
  intro x
  simpa only [powerset_univ,zero_add] using h.row x s

omit [Fintype V] [DecidableEq W] in
theorem Section.detects (h : Section E) (s : Finset V) :
    Detects s.powerset (fun x => E x s) :=
  (h.conserves s).detects fun _ _ x => ⟨x+1,by simp⟩

variable {d : (Finset V → R) → Finset V → Finset W → Finset (Finset V)}

structure Optimal (E : (Finset V → R) → Finset V → Finset W → R)
    (d : (Finset V → R) → Finset V → Finset W → Finset (Finset V)) : Prop where
  fixed : Section E
  valid : ∀ f, Certifies E f (d f)
  cost : ∀ f, ∑ s, ∑ t, (d f s t).card ≤ 3^Fintype.card V

omit [DecidableEq W] in
theorem Optimal.tight (h : Optimal E d) (s : Finset V) (x : Finset V → R) :
    Tight s.powerset (fun f => E f s) x (d x s) := by
  have he := (h.valid x).equality h.fixed (le_antisymm (h.cost x) ((h.valid x).total h.fixed)) s
  exact ⟨(h.valid x).local_row s,by rw [he,card_powerset]⟩

theorem Optimal.constant (h : Optimal E d) (x y : Finset V → R) : d x = d y := by
  funext s
  exact rigid (d := fun f => d f s) (h.fixed.detects s) (h.tight s) x y

theorem Optimal.affine (h : Optimal E d) (x : Finset V → R) (s : Finset V) (t : Finset W) :
    E x s t = E 0 s t + ∑ a ∈ d 0 s t, x a := by
  have he := (h.fixed.conserves s).difference (d := fun f => d f s) (h.fixed.detects s)
    (h.tight s) x 0 t
  rw [h.constant x 0] at he
  simpa [sub_eq_iff_eq_add, add_comm] using he

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
