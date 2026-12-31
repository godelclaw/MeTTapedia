import MettapediaFourColor.ShoreReverse

/-!
# A law for actual words read around a connected hole
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

open RimWord

/-- All six names, or more generally all k names, are actual readings
of a single complete colouring of the indicated graph. -/
def Visits (H : SimpleGraph W) (z : Fin k → W) (w : Word k) : Prop :=
  ∃ p, Vertex.Proper H p ∧ p ∘ z = w

variable {w t : Word k} {a : Ink} {i j : Fin k}

omit [NeZero k] in
theorem Visits.rename (h : Visits H z w) (σ : Equiv.Perm Ink) :
    Visits H z (σ ∘ w) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨σ ∘ p,fun _ _ e => σ.injective.ne (hp e),rfl⟩

/-- Equality of the partitions of positions, including singleton
classes. -/
abbrev Shape (w t : Word k) := ∀ i j, w i = w j ↔ t i = t j

omit [NeZero k] in
theorem Shape.align (same : Shape w t) : ∃ σ : Equiv.Perm Ink, σ ∘ w = t := by
  suffices ∀ l : List (Fin k), ∃ σ : Equiv.Perm Ink, ∀ i ∈ l, σ (w i) = t i by
    obtain ⟨σ,h⟩ := this (List.finRange k)
    exact ⟨σ,funext fun i => h i (List.mem_finRange i)⟩
  intro l
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons i l ih =>
    obtain ⟨σ,h⟩ := ih
    refine ⟨σ.trans (Equiv.swap (σ (w i)) (t i)),?_⟩
    intro j hj
    rw [Equiv.trans_apply]
    by_cases b : w j = w i
    · rw [b,Equiv.swap_apply_left,(same j i).mp b]
    have ne : j ≠ i := fun e => b (congrArg w e)
    have a := h j ((List.mem_cons.mp hj).resolve_left ne)
    have c : t j ≠ t i := fun e => b ((same j i).mpr e)
    rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne b) (by rwa [a])]
    exact a

omit [NeZero k] in
theorem Visits.shape (o : Visits H z w) (same : Shape w t) : Visits H z t := by
  obtain ⟨σ,rfl⟩ := Shape.align same
  exact o.rename σ

abbrev Opposite (w : Word k) (a : Ink) (i j : Fin k) :=
  j ≠ i ∧ Turn w a j ∧ bit a (w i) ≠ bit a (w j)

/-- In an actual disk the second crossing has the opposite direction.
The exchanged interval is realized by a sequence of whole-component
moves on the same input colouring. -/
theorem echo [Finite W] (d : PlanarCuts H z) {p : W → Ink}
    (h : Vertex.Proper H p) (nz : a ≠ 0) (turn : Turn (p ∘ z) a i) :
    ∃ j q, Opposite (p ∘ z) a i j ∧ Vertex.Route H p q ∧
      q ∘ z = interval (p ∘ z) a i j := by
  obtain ⟨j,n,u,sep⟩ := d.divides p a i turn
  have side := d.facing n.symm sep
  obtain ⟨b,flat,read⟩ := sep
  have path := PlanarCuts.Flat.run h nz (show PlanarCuts.Flat H p a b from flat)
  refine ⟨j,_,⟨n,u,fun g => turn (g.trans side.2.symm)⟩,path.route nz,?_⟩
  ext1 l
  simp only [Function.comp_apply,PlanarCuts.paint,interval]
  by_cases e : b (z l) = 0
  · have off := mt (read l).mpr (not_not.mpr e)
    rw [ite_eq_left e,ite_eq_right off]
  · rw [ite_eq_right e,ite_eq_left ((read l).mp e)]

theorem Visits.echo [Finite W] (o : Visits H z w) (d : PlanarCuts H z)
    (nz : a ≠ 0) (turn : Turn w a i) :
    ∃ j, Opposite w a i j ∧ Visits H z (interval w a i j) := by
  obtain ⟨p,h,rfl⟩ := o
  obtain ⟨j,q,v,e,t⟩ := RingCut.echo d h nz turn
  exact ⟨j,v,q,Vertex.route_proper h e,t⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
