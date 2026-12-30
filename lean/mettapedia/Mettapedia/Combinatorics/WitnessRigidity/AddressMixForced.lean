import Mettapedia.Combinatorics.WitnessRigidity.AddressMixRead

/-!
# What agreement under every common continuation forces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}
variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

def sameTail (C : Code I X) (u : Y → Batch X) (P : Finset I) (U : Finset Y)
    (x y : Bits I) (a b : Bits Y) :=
  ∀ z c, good C u (splice P x z) (splice U a c) ↔ good C u (splice P y z) (splice U b c)

variable [Module 𝔽 X] [Fintype X]

theorem forced [Nontrivial X] (h : Balanced u d) (hd : 0 < d) (hu : 280*d ≤ Uᶜ.card)
    (hf : sameTail C u P U x y a b) :
    (∀ i ∈ P, x i = y i) ∧
      project (C.reach P x) (sumBits u U a) = project (C.reach P x) (sumBits u U b) := by
  have he (z) := response h hd hu (hf z)
  have ht (z) : splice P x z = splice P y z := by
    exact C.recover _ _ (congrArg View.data (he z)) (congrArg View.index (he z))
  constructor
  · intro i hi
    simpa only [on_set hi] using congrFun (ht x) i
  apply agree (C.some P x)
  intro j hj
  obtain ⟨z,_,rfl⟩ := mem_image.mp hj
  have hh := congrArg View.offset (he z)
  simp only [config,payload,← ht z] at hh
  exact hh

theorem projected_bound (h : Balanced u d) (hu : 175*d ≤ U.card)
    (R : Finset X) (S : Finset (Bits Y))
    (hf : ∀ a ∈ S, ∀ b ∈ S, project R (sumBits u U a) = project R (sumBits u U b)) :
    S.card * (4^R.card * Fintype.card X) ≤ 2 * 2^Fintype.card Y := by
  rw [← slice_card]
  apply (h.map _ (onto_project R)).bound hu
  intro a ha b hb
  rw [← map_sum,← map_sum]
  exact hf a ha b hb

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
