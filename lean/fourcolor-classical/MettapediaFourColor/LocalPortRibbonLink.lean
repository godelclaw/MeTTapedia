import MettapediaFourColor.LocalPortRibbonMove

/-!
# An edge can force a whole region in the complement of a colour
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Blink
variable {W : Type} {G : SimpleGraph W} {x y i j u v r s t : W} {p q l : W → Ink}
  {a b c d k : Ink} {z : Fin 5 → W} {n : ℕ}

/-- A region in the complement of a colour class. Begin with the edge
ab. At each step two settled endpoints force a third one, without
crossing any site of the forbidden colour. -/
inductive Fixed (H : SimpleGraph W) (M : W → Prop) (a b : W) : W → Prop
  | left : Fixed H M a b a
  | right : Fixed H M a b b
  | join {i j v : W} : Fixed H M a b i → Fixed H M a b j →
      H.Adj i j → H.Adj j v → H.Adj v i →
      ¬ M i → ¬ M j → ¬ M v → Fixed H M a b v

/-- Only three names are available in such a region. -/
theorem Fixed.determine {M : W → Prop} (d : Fixed G M i j u)
    (hp : Vertex.Proper G p) (hq : Vertex.Proper G q)
    (pk : ∀ t, p t = k ↔ M t) (qk : ∀ t, q t = k ↔ M t)
    (hi : p i = q i) (hj : p j = q j) : p u = q u := by
  induction d with
  | left => exact hi
  | right => exact hj
  | @join a b t _ _ ab bt ta A B C ha hb =>
    have n : Names (p a) (p b) (p t) k :=
      ⟨hp ab,hp ta.symm,fun h => A ((pk _).mp h),hp bt,
        fun h => B ((pk _).mp h),fun h => C ((pk _).mp h)⟩
    rcases n.cover (q t) with e|e|e|e
    · exact (hq ta (e.trans ha)).elim
    · exact (hq bt.symm (e.trans hb)).elim
    · exact e.symm
    exact (C ((qk _).mp e)).elim

/-- A relation on a four-vertex path. Each edge has to be read separately. -/
def Fused (H : SimpleGraph W) (M : W → Prop) (z : Fin 5 → W) :=
  Fixed H M (z 1) (z 2) (z 4) ∨ Fixed H M (z 2) (z 3) (z 1) ∨
  Fixed H M (z 2) (z 3) (z 4) ∨ Fixed H M (z 4) (z 3) (z 1)

variable {r' : W → Ink}

theorem Three.split (w : Three G x z p q l r') (ok : Vertex.Proper (holeAt G x) p)
    (d : Ring G x z) : ¬ Fused (holeAt G x) (fun u => p u = p (z 0)) z := by
  have eq (i : Fin 5) : q (z i) ≠ q (z (i+1)) :=
    w.center.ok ok ⟨(d.center _).ne.symm,(d.center _).ne.symm,d.rim i⟩
  have kl (i : Fin 5) (ne : i ≠ 1) := (w.keepLeft i ne).symm
  have kr (i : Fin 5) (ne : i ≠ 4) := (w.keepRight i ne).symm
  have u : q (z 1) ≠ l (z 1) := by
    intro e
    exact eq 3 ((kl 3 (by decide)).trans (w.left.symm.trans (e.symm.trans w.middle)))
  have v : q (z 4) ≠ r' (z 4) := by
    intro e
    exact eq 1 (w.middle.trans (e.trans (w.right.symm.trans (kr 2 (by decide)).symm)))
  rintro (t|t|t|t)
  · exact v (t.determine (w.center.ok ok) (w.last.ok ok) w.center.fixed w.last.fixed
      (kr 1 (by decide)) (kr 2 (by decide)))
  · exact u (t.determine (w.center.ok ok) (w.first.ok ok) w.center.fixed w.first.fixed
      (kl 2 (by decide)) (kl 3 (by decide)))
  · exact v (t.determine (w.center.ok ok) (w.last.ok ok) w.center.fixed w.last.fixed
      (kr 2 (by decide)) (kr 3 (by decide)))
  exact u (t.determine (w.center.ok ok) (w.first.ok ok) w.center.fixed w.first.fixed
    (kl 4 (by decide)) (kl 3 (by decide)))

theorem finish (d : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0)
    (m : Fused (holeAt G x) (fun u => p u = p (z 0)) z) :
    Finish G x 2 p := by
  by_contra no
  obtain ⟨_,_,_,w⟩ := supply d ok one no
  exact w.split ok d.toRing m

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
