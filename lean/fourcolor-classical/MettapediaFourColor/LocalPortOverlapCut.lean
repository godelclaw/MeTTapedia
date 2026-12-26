import MettapediaFourColor.LocalPortOverlapProfile

/-!
# The crossing supplies the required equality

If all lifts separate the two requested terminals, one path is
forced. All lifts then agree on the other two leaves, forcing
a crossing path in the other bit. The two paths are disjoint.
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


private theorem chords :
    ∀ a : Bool, ∀ k : Fin 6, k ≠ Bend.pos a 0 →
      (between (Bend.pos a 0) k (Bend.pos a 0) ↔ between (Bend.pos a 0) k (Bend.pos a 1)) →
      ¬ (between (Bend.pos a 0) k (Bend.pos (!a) 1) ↔
        between (Bend.pos a 0) k (Bend.pos (!a) 2)) := by
  decide +kernel

theorem match_leaf (disk : PlanarCuts H z) (no : Stuck H z)
    (v : Viable H b) (e : b ∘ z = profile a) :
    ∃ p, Lift H b p ∧ p (Bend.ends z a 0) = p (Bend.ends z a 1) := by
  by_contra! h
  have lab (i : Fin 6) : b (z i) = profile a i := congrFun e i
  have same : b (Bend.ends z a 0) = b (Bend.ends z a 1) := by
    simp only [Bend.ends,Function.comp_apply,lab,(shared a).1,(shared a).2.1]
  have first := forces_path v same h
  have second : (graph H b).Reachable (Bend.ends z (!a) 1) (Bend.ends z (!a) 2) :=
    implies_path v fun p l => equal l e disk.rim (h p l) (no p l.1)
  obtain ⟨p,l⟩ := v
  have turn : Turn (p ∘ z) (ink 2) (Bend.pos a 0) := by
    unfold Turn
    simp only [Function.comp_apply,l.2,lab]
    exact (shared a).2.2.2.2
  obtain ⟨k,ne,_,f,flat,label⟩ := disk.divides p _ _ turn
  have cut {x y : Fin 6} (r : (graph H b).Reachable (z x) (z y)) :
      between (Bend.pos a 0) k x ↔ between (Bend.pos a 0) k y := by
    have chain : (Vertex.chains H p (ink 2)).Reachable (z x) (z y) :=
      (underlying l).symm ▸ r
    have eq := PlanarCuts.Flat.reach (show PlanarCuts.Flat H p (ink 2) f from flat) chain
    rw [← label,← label,eq]
  exact chords a k ne (cut first) (cut second)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
