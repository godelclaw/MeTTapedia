import MettapediaFourColor.LocalPortMinorityWeave

/-!
# A Cartesian product of complete readings at fixed seam colours

The actual four seam colours at the initial field can be retained
at the end while varying the two interiors independently. This gives
one hundred distinct exterior witnesses. Nothing here restricts
the vertices used by intermediate switches.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

theorem match_seam {t k w} (fit : Fits t k w) :
    Compatible t (w (site k 0 0)) (w (site k 0 4)) (w (site k 5 0)) (w (site k 5 4)) := by
  have seam : ∀ i, site i 0 4 + 1 = site i 5 0 ∧ site i 5 4 + 1 = site i 0 0 := by decide
  refine ⟨?_,?_,?_⟩
  · rw [← (seam k).1]; exact fit.1.1 _
  · rw [← (seam k).2]; exact fit.1.1 _
  have f : Aligned k w ↔ w (site k 0 0) = w (site k 5 0) := by simp [site,start,Aligned]
  simpa only [Gate,ends k,f] using fit.2

theorem separate (k : Id) (e f : Ten.Palette) :
    Function.Injective (fun t : Ten.Phase × Ten.Phase =>
      weave k (Ten.paint e t.1) (Ten.paint f t.2)) := by
  intro a b eq
  apply Prod.ext
  · exact Ten.injective e (funext fun i => by
      simpa only [left_at] using congrFun eq (site k 0 i))
  exact Ten.injective f (funext fun i => by
    simpa only [right_at] using congrFun eq (site k 5 i))

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  {p : W → Ink} {z : Fin 10 → W}

theorem independent (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (stop : Stalled (Measure.ofClass disk p)) :
    ∃ (k : Id) (e f : Ten.Palette) (q : Ten.Phase × Ten.Phase → W → Ink),
      e 0 = p (z (site k 0 0)) ∧ e 1 = p (z (site k 0 4)) ∧
      f 0 = p (z (site k 5 0)) ∧ f 1 = p (z (site k 5 4)) ∧
      Function.Injective q ∧ ∀ t, Vertex.Route H p (q t) ∧ Vertex.Proper H (q t) ∧
        q t ∘ z = weave k (Ten.paint e t.1) (Ten.paint f t.2) := by
  obtain ⟨k,s,fit,all⟩ := universal_piece disk ok stop
  obtain ⟨e,el,er⟩ := Ten.names _ _ fit.1.2.1.1
  obtain ⟨f,fl,fr⟩ := Ten.names _ _ fit.1.2.2.1
  have each (t : Ten.Phase × Ten.Phase) := by
    obtain ⟨a,l,r⟩ := Ten.filling e t.1
    obtain ⟨b,y,u⟩ := Ten.filling f t.2
    exact all _ (usable k _ _ a b (by rw [l,r,y,u,el,er,fl,fr]; exact match_seam fit))
  choose q path fields using each
  refine ⟨k,e,f,q,el,er,fl,fr,?_,fun t =>
    ⟨path t,Vertex.route_proper ok (path t),fields t⟩⟩
  intro a b eq
  apply separate k e f
  exact (fields a).symm.trans ((congrArg (· ∘ z) eq).trans (fields b))


end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
