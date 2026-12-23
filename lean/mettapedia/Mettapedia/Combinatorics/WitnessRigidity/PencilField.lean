import Mettapedia.Combinatorics.WitnessRigidity.PencilBound

/-!
# Using all nonzero parameters of a finite field
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module
variable {I K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

variable [Fintype K]

theorem width_units : Width (fun s : Kˣ => (s : K)) (Fintype.card K - 2) := by
  intro c hc
  have t : #((univ.erase (0 : K)).erase c) = Fintype.card K - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Nat.sub_sub]
  rw [← t]
  apply card_le_card_of_injOn (fun p => (p.1 : K))
  · intro p hp
    have e : (p.1 : K) + p.2 = c := (mem_filter.mp hp).2
    exact mem_erase.mpr ⟨fun l => p.2.ne_zero (add_left_cancel
      (e.trans (l.symm.trans (add_zero _).symm))),mem_erase.mpr ⟨p.1.ne_zero,mem_univ _⟩⟩
  intro p hp q hq z
  have e : (p.1 : K) + p.2 = c := (mem_filter.mp hp).2
  have g : (q.1 : K) + q.2 = c := (mem_filter.mp hq).2
  change (p.1 : K) = q.1 at z
  rw [z] at e
  exact Prod.ext (Units.ext z) (Units.ext (add_left_cancel (e.trans g.symm)))

variable [Fintype I] [DecidableEq I] [Fintype V] [NeZero (2 : K)]

theorem units_bound (P : (I → K) → Y) {A : (I → K) → (I → V) →ₗ[K] Y}
    (g : Supported A) (h : Affine A) :
    let l := Fintype.card K - 1
    let v := Fintype.card V
    ((l * v) ^ Fintype.card I)^2 ≤
      #(univ.image (sample (fun s : Kˣ => (s : K)) P A)) * (v *
        (l ^ 2 + (v - 1)*(Fintype.card K - 2))) ^ Fintype.card I := by
  simpa only [Fintype.card_units] using bound P g h (width_units (K := K))

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
