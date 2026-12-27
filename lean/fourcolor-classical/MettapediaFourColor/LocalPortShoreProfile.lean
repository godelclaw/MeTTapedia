import MettapediaFourColor.LocalPortShoreUnique

/-!
# Only two colour distributions can occur at a tight nine-edge cut
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

theorem price (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    ports G R = cost G R := by
  let d : DecidableRel G.Adj := fun i j => Classical.propDecidable (G.Adj i j)
  exact congrArg (fun (t : DecidableRel G.Adj) => @cost V _ _ G t R)
    (Subsingleton.elim d _)

theorem Tight.odd (t : Tight G p a R) (g : Geometry G) : R.card % 2 = 1 := by
  obtain ⟨k,e⟩ := split G R
  have z : incident G R = 3 * R.card := by
    rw [incident,mul_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i _
    rw [card_neighborFinset_eq_degree]
    exact (degree_instance_independent i _ _).trans (g.cubic i)
  rw [z,price G] at e
  have := t.2
  omega

theorem Tight.nine (t : Tight G p a R) (six : size (req G p) = 6) :
    ports G R = 9 := by
  rw [price]
  have := t.2
  omega

theorem Tight.one_three_five (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (six : size (req G p) = 6)
    (b : Full G B) (h : Full (G \ B) H) :
    let x := ports B R
    let y := ports H R
    let z := ports ((G \ B) \ H) R
    (x = 3 ∧ y = 3 ∧ z = 3) ∨ (x+y+z = 9 ∧
      (x = 1 ∨ y = 1 ∨ z = 1) ∧ (x = 3 ∨ y = 3 ∨ z = 3) ∧ (x = 5 ∨ y = 5 ∨ z = 5)) := by
  dsimp only
  have l := third g b h
  have p1 := t.per_colour g s r b
  have p2 := t.per_colour g s r (lift_full h)
  have p3 := t.per_colour g s r (lift_full l)
  have u := additive b.sub R
  have v := additive h.sub R
  have i := parity b R
  have j := parity h R
  have k := parity l R
  have a1 := t.odd g
  have a2 := t.nine six
  omega

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem no_touch (sub : B ≤ G) (w : Wall G p a R) :
    touches B p a R = 0 ↔
      ∀ ⦃i j⦄, (req G p).Adj i j → p i = a → ¬ B.Adj i j := by
  rw [touches,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro l i j e k b
    have iR := (w.fixed i fun h => avail.mp h j e).mpr k
    exact l i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨iR,k⟩,fun f => f j ⟨b,e.2⟩⟩)
  intro k i h
  obtain ⟨m,n⟩ := Finset.mem_filter.mp h
  apply n
  intro j b
  exact k ⟨sub b.1,b.2⟩ (Finset.mem_filter.mp m).2 b.1

end Shore

end
end FourColor.Augment.Local.Port.Height
