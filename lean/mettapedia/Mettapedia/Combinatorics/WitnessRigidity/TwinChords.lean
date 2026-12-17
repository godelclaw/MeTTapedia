import Mettapedia.Combinatorics.WitnessRigidity.TwinMove

/-!
# From an opposite pair of rows to an injective affine map
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}

structure Chords (Q : X × X × Z → Y) (u b : X) (v : Z) (t : Z → X) : Prop where
  inj : Function.Injective t
  left : ∀ e, Q (u,b+t e,v+e) = 0
  right : ∀ e, Q (-u,b-t e,v-e) = 0

theorem chords [Fintype X] [Fintype Z] (q : Quadratic Q) {b : X} (r : Regular Q b)
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X)
    (u : X) (p : ∀ t, ∃ z, Q (u,t,z) = 0) (m : ∀ t, ∃ z, Q (-u,t,z) = 0)
    (v : Z) : Fintype.card X = Fintype.card Z * Fintype.card Z ∧ ∃ t, Chords Q u b v t := by
  obtain ⟨g⟩ := (make q u b r p m).fill n
  refine ⟨by rw [← Fintype.card_prod]; exact Fintype.card_congr g.cell.symm,
    fun e => g.cell (v+e,v-e),?_,fun e => g.row _ _,fun e => g.col _ _⟩
  exact fun a c h => add_left_cancel (Prod.mk.inj (g.cell.injective h)).1

variable {u b : X} {v : Z} {t : Z → X}

omit [Module F X] [Module F Y] [Module F Z] in
theorem Chords.odd (h : Chords Q u b v t) (e : Z) :
    oddAt Q (0,b,v) (u,t e,e) = 0 := by
  simp [oddAt,h.left,h.right]

theorem Chords.delta (h : Chords Q u b v t) (q : Quadratic Q) (e : Z) :
    oddAt Q (0,b,v) (0,t e-t 0,e) = 0 := by
  have a := odd_add q (0,b,v) (u,t 0,0) (0,t e-t 0,e)
  rw [h.odd,zero_add] at a
  simpa only [Prod.mk_add_mk,add_zero,zero_add,add_sub_cancel,h.odd] using a.symm

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
