import MettapediaFourColor.LocalPortOverlapDegree

/-!
# A component that misses the six corners

The normalized word is 032123. Group colours 2 and 1 together
and 0 and 3 together. If the first part can also take corner 0,
each of its components meeting a neighbour of 0 coloured 2
misses the rim. It meets that neighbourhood only in colour 2.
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


abbrev part (p : W → Ink) := low (rename ∘ p)

theorem part_chain (h : Vertex.Proper H p) :
    Vertex.chains H p (ink 3) = graph H (part p) := by
  ext i j
  change (H.Adj i j ∧ p i + p j = ink 3) ↔ H.Adj i j ∧ part p i = part p j
  apply and_congr_right
  intro adj
  exact (show ∀ x y : Ink, x ≠ y →
    (x + y = ink 3 ↔ bit (ink 2) (rename x) = bit (ink 2) (rename y))
      by decide +kernel) _ _ (h adj)

theorem stays :
    part (Vertex.flip H p (ink 3) x) = part p := by
  funext i
  change bit (ink 2) (rename (Vertex.flip _ _ _ _ _)) = bit (ink 2) (rename (p i))
  unfold Vertex.flip
  split
  · exact (show ∀ t : Ink, bit (ink 2) (rename (t + ink 3)) = bit (ink 2) (rename t)
      by decide +kernel) _
  rfl

theorem subpath {i j} (path : (graph H b).Reachable i j) (ne : b i ≠ b x) :
    (Common H b (move b x)).Reachable i j := by
  rw [reachable_iff_reflTransGen] at path ⊢
  induction path with
  | refl => exact .refl
  | @tail u v h e ih =>
    have off {s} (t : (graph H b).Reachable i s) : s ≠ x :=
      fun f => ne ((mono t).trans (congrArg b f))
    have r : (graph H b).Reachable i u := by rwa [reachable_iff_reflTransGen]
    exact ih.tail ⟨e,e.1,by simp [move,off r,off (r.trans e.reachable),e.2]⟩

theorem misses [Finite W] (disk : PlanarCuts H z) (no : Stuck H z)
    (hp : Vertex.Proper H p) (e : p ∘ z = meet)
    (can : Viable H (move (part p) (z 0))) (touch : H.Adj (z 0) x) (pc : p x = ink 2) :
    ∀ i, ¬ (Vertex.chains H p (ink 3)).Reachable x (z i) := by
  obtain ⟨l,s⟩ := relabel hp e
  have lab (i : Fin 6) : part p (z i) = runs i := congrFun s i
  have zero : part p x = 0 := by
    change bit (ink 2) (rename (p x)) = 0
    rw [pc]
    decide +kernel
  have ne : part p x ≠ part p (z 0) := by rw [zero,lab]; decide +kernel
  have f : move (part p) (z 0) ∘ z = profile false := by
    funext i
    have eq : z i = z 0 ↔ i = 0 := (injective disk no hp).eq_iff
    change (if z i = z 0 then part p (z i) + 1 else part p (z i)) = _
    simp only [eq,lab]
    fin_cases i <;> decide +kernel
  obtain ⟨q,h,eq⟩ := match_leaf disk no can f
  have avoid : ¬ (graph H (part p)).Reachable x (z 2) := by
    intro path
    have d := phase l h (subpath path ne)
    have same : (rename ∘ p) x = (rename ∘ p) (z 2) :=
      congrArg rename (pc.trans (show p (z 2) = ink 2 from congrFun e 2).symm)
    rw [same] at d
    exact h.1 touch (eq.trans (add_left_cancel d).symm)
  rw [part_chain hp]
  intro i t
  have link (j : Fin 6) (u : runs j = runs (j+1)) :
      (graph H (part p)).Adj (z j) (z (j+1)) := ⟨disk.rim j,by rw [lab,lab,u]⟩
  have cases' : i = 2 ∨ i = 3 ∨ i = 4 :=
    (show ∀ i, runs i = 0 → i = 2 ∨ i = 3 ∨ i = 4 by decide +kernel)
      i ((lab _).symm.trans ((mono t).symm.trans zero))
  rcases cases' with rfl|rfl|rfl
  · exact avoid t
  · exact avoid (t.trans (link 2 rfl).symm.reachable)
  exact avoid ((t.trans (link 3 rfl).symm.reachable).trans (link 2 rfl).symm.reachable)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
