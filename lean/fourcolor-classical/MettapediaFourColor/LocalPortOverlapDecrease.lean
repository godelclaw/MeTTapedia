import MettapediaFourColor.LocalPortOverlapAvoid

/-!
# A decreasing count for a fixed exterior partition

Each switch is on one actual component of colours 1 and 2.
No new neighbour of colour 2 appears at corner 0. While the
left obstruction persists, such a neighbour must exist.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}


theorem source (hp : Vertex.Proper H p) (e : p ∘ z = meet)
    (l : Side H z false (low p)) : ∃ x, H.Adj (z 0) x ∧ p x = ink 2 := by
  have a : Left H z (low p) := l.2.2
  have t : Lift H (low p) p := ⟨hp,fun _ => rfl⟩
  have path := forces_path l.1 (l.2.1.a.trans l.2.1.c.symm) a.1
  rw [← underlying t] at path
  have hit {j} (r : (Vertex.chains H p (ink 2)).Reachable (z 0) j) :
      z 0 = j ∨ ∃ x, H.Adj (z 0) x ∧ p x = ink 2 := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact .inl rfl
    | @tail x y _ d ih =>
      rcases ih with rfl|u
      · right
        refine ⟨y,d.1,?_⟩
        have h := d.2
        rw [show p (z 0) = 0 from congrFun e 0,zero_add] at h
        exact h
      exact .inr u
  exact (hit path).resolve_left (fun f => a.1 _ t (congrArg p f))

def red [Fintype W] (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) :=
  Finset.univ.filter fun i => H.Adj (z 0) i ∧ p i = ink 2

theorem drop [Fintype W] (hp : Vertex.Proper H p) (e : p ∘ z = meet)
    (can : Viable H (move (part p) (z 0)))
    (touch : H.Adj (z 0) x) (pc : p x = ink 2) :
    red H z (Vertex.flip H p (ink 3) x) ⊂ red H z p := by
  obtain ⟨l,s⟩ := relabel hp e
  have clear := (move_iff l).mp can
  have zero : part p (z 0) = 1 := congrFun s 0
  have spec (q : W → Ink) (i) : i ∈ red H z q ↔ H.Adj (z 0) i ∧ q i = ink 2 := by
    simp [red]
  constructor
  · intro j hj
    obtain ⟨d,r⟩ := (spec _ _).mp hj
    refine (spec _ _).mpr ⟨d,?_⟩
    unfold Vertex.flip at r
    split at r
    next reach =>
      have one := (show ∀ u : Ink, u + ink 3 = ink 2 → u = ink 1 by decide +kernel) _ r
      rw [part_chain hp] at reach
      have ne : part p x ≠ part p (z 0) := by
        rw [zero]
        change bit (ink 2) (rename (p x)) ≠ 1
        rw [pc]
        decide +kernel
      exact (clear ⟨x,j,touch,d,ne,fun h => ne ((mono reach).trans h),reach,by
        change rename (p x) ≠ rename (p j)
        rw [pc,one]
        decide +kernel⟩).elim
    exact r
  intro sub
  have bad := ((spec _ _).mp (sub ((spec _ _).mpr ⟨touch,pc⟩))).2
  rw [Vertex.flip,ite_eq_left Reachable.rfl,pc] at bad
  exact (by decide +kernel : ink 2 + ink 3 ≠ ink 2) bad

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
