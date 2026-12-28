import Mettapedia.Combinatorics.WitnessRigidity.CoincidentTranspose
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# What a fixed table has to preserve at each row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

open Coincident

variable {R : Type*} [CommRing R] [CharP R 2]

omit [Fintype V] in
theorem undo (f : Finset V → R) (s : Finset V) : zeta (zeta f) s = f s := by
  have he (t : Finset V) (ht : t ∈ s.powerset) :
      zeta f t = ∑ a ∈ s.powerset, incidence f a t := by
    simp only [incidence, ← sum_filter,zeta]
    congr 1
    ext a
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.trans (mem_powerset.mp ht),h⟩,And.right⟩
  rw [zeta,sum_congr rfl he,sum_comm]
  simp [cancel]

def Fixed (g : Finset V → Finset W → R) : Prop :=
  ∀ s t, (∑ a ∈ s.powerset, ∑ b ∈ t.powerset, g a b) = g s t

structure Section (E : (Finset V → R) → Finset V → Finset W → R) : Prop where
  fixed (f) : Fixed (E f)
  read (f s) : E f s univ = f s

variable {E : (Finset V → R) → Finset V → Finset W → R}

omit [Fintype V] [DecidableEq W] in
theorem Section.row (h : Section E) (f : Finset V → R) (s : Finset V) :
    ∑ t ∈ (univ : Finset W).powerset, E f s t = ∑ a ∈ s.powerset, f a := by
  let g (u : Finset V) := ∑ t ∈ (univ : Finset W).powerset, E f u t
  have hh : zeta g = f := funext fun a => (h.fixed f a univ).trans (h.read f a)
  exact (undo g s).symm.trans (congrArg (fun u => zeta u s) hh)

omit [Fintype V] in
theorem Section.below (h : Section E) (f : Finset V → R) (s : Finset V) :
    ∑ t ∈ (univ : Finset W).powerset.erase univ, E f s t =
      ∑ a ∈ s.powerset.erase s, f a := by
  apply add_right_cancel (b := f s)
  rw [sum_erase_add _ _ (mem_powerset.mpr Subset.rfl),← h.read f s,
    sum_erase_add _ _ (mem_powerset.mpr Subset.rfl)]
  exact h.row f s

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
