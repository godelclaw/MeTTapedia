import MettapediaFourColor.LocalPortTriadMoments

/-!
# An eleven-field family with no quadratic obstruction
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
namespace Gram
variable {W : Type} {G : SimpleGraph W} {x y u v l : W} {z : Fin 5 → W}
  {p : W → Ink} {P Q : Fin 5 → W → Ink} {t : Fin 5}
variable {a b : W → Trit} {r : Fin 5 → W}

abbrev Channel := Option (Bool × Fin 5)

def family (x y : W) (a b : W → Trit) (P Q : Fin 5 → W → Ink) : Channel → W → W → Trit
  | none => joint x y a b
  | some (false, i) => extend x (P i)
  | some (true, i) => extend y (Q i)

structure Couple (G : SimpleGraph W) (x y : W) (z r : Fin 5 → W)
    (a b : W → Trit) (P Q : Fin 5 → W → Ink) : Prop where
  left : Blink.Disk G x z
  right : Blink.Disk G y r
  link : Bridge G x y a b
  inputs : ∀ i, Input G x z i (P i)
  others : ∀ i, Input G y r i (Q i)

theorem Couple.sums (h : Couple G x y z r a b P Q) (i : Channel) :
    Conserves G (family x y a b P Q i) := by
  rcases i with _|⟨(_|_),j⟩
  · exact h.link.sums
  · exact (h.inputs j).sums h.left.toRing h.left.cycle
  · exact (h.others j).sums h.right.toRing h.right.cycle

theorem family_symm (x y : W) (a b : W → Trit) (P Q : Fin 5 → W → Ink)
    (i : Channel) (u v : W) : family x y a b P Q i u v = family x y a b P Q i v u := by
  rcases i with _|⟨(_|_),j⟩
  · exact joint_sym _ _ _ _ _ _
  · exact mirrored x (P j) u v
  · exact mirrored y (Q j) u v

theorem Couple.index (h : Couple G x y z r a b P Q) : ∃ t, z (t + 1) = y := by
  obtain ⟨i,e⟩ := h.left.full _ h.link.edge
  exact ⟨i-1,by simpa using e⟩

variable {X : Type} [Fintype X]

theorem Couple.detect (h : Couple G x y z r a b P Q) (d : X → Spot G) (w : X → Trit)
    (s : ∑ i, w i ≠ 0) : ∃ j, moment d w (family x y a b P Q j) ≠ 0 := by
  by_contra! no
  obtain ⟨t,tip⟩ := h.index
  have p (i) : moment d w (extend x (P i)) = 0 := no (some (false,i))
  have q (i) : moment d w (extend y (Q i)) = 0 := no (some (true,i))
  have first : moment d w (joint x y a b) = 0 := no none
  apply s
  rw [← balance h.left h.right h.link tip h.inputs h.others d w]
  simp [p,q,first]

theorem Couple.no_barrier (h : Couple G x y z r a b P Q) (d : X → Spot G) (w : X → Trit) :
    ¬ Barrier w (fun i j => sample (d i) (family x y a b P Q j)) := by
  intro trap
  obtain ⟨j,s⟩ := h.detect d w trap.total
  exact s (Barrier.annihilates (i := j) (F := family x y a b P Q) (d := d) trap)

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
