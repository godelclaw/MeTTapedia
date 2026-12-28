import Mettapedia.Combinatorics.WitnessRigidity.LabelColor

/-!
# Affine realization of every directed coloring on independent points
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {B K L : Type*} [Fintype B] [AddCommGroup L]

def basis (b : B) : Bits B := fun i => decide (i = b)

omit [Fintype B] in
theorem basis_inj : Function.Injective (basis (B := B)) := by
  intro i j h
  have he := congrFun h i
  simpa [basis] using he

def asSeed (g : B → B → L) (i : B) : Seed B L := (0,g i)

theorem evaluates (g : B → B → L) (i j : B) :
    label (asSeed g i) (basis j) = g i j := by
  simp [label,asSeed,basis]

theorem affine_iff (g : B → B → L) :
    Universal K basis (fun i => label (asSeed g i)) ↔ Universal K id g := by
  exact rename_iff (d := id) ⟨basis,basis_inj⟩ _ (evaluates g)

theorem independent_domain {Y : Type*} {d : B → Y} {g : B → Y → L}
    (h : Universal K d g) :
    ∃ w : B → Seed B L, Universal K basis (fun i => label (w i)) :=
  ⟨_,(affine_iff (fun i j => g i (d j))).mpr (lift_identity h)⟩

/-- At fixed alphabet size this matches the arbitrary-map order if the
witness dimension can be as large as the number of restrictions. -/
theorem affine_logarithmic (k q : ℕ) (hk : 0 < k) (hq : 2 ≤ q) [NeZero q] :
    ∃ w : Fin (copies k q) → Seed (Fin (copies k q)) (Fin q),
      Universal (Fin k) basis (fun i => label (w i)) := by
  obtain ⟨g,hg⟩ := logarithmic k q hk hq
  exact ⟨_,(affine_iff g).mpr hg⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
