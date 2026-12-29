import MettapediaFourColor.LocalPortSeamRows

/-!
# A transfer estimate along every run and around the whole rim
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s : Finset W} {h p q x y z u v a b c e f j : W}
  [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}


variable {Z : Fin d → W} {i : Fin d}

include geo
theorem no_double (k : Strip G s) (shield : Shield G s) (clean : Clear R s)
    (o : RimAt R h r) (op : Opposite R r Z) (hi : 7 ≤ G.degree h)
    (m : Active s r i) (n : Active s r (i + 1)) (e : price R s (Z i) = 0)
    (f : price R s (Z (i + 1)) = 0) : False := by
  obtain ⟨l,_,a⟩ := internal geo k o op m
  obtain ⟨t,_,b⟩ := internal geo k o op n
  rw [add_sub_cancel_right] at t
  rcases free_edge geo k clean l a e with di|⟨_,x,_⟩
  · rcases free_edge geo k clean t b f with dj|⟨_,_,y,_⟩
    · exact no_sixes geo k shield o op hi m di dj
    exact (heavy_free geo k clean l a e).1 y
  exact (heavy_free geo k clean t b f).2 x

theorem after_half (k : Strip G s) (clean : Clear R s)
    (o : RimAt R h r) (op : Opposite R r Z)
    (l : Active s r (i - 1)) (m : Active s r i) (n : Active s r (i + 1))
    (e : price R s (Z (i - 1)) = 0) (f : price R s (Z i) = 1) :
    2 ≤ price R s (Z (i + 1)) := by
  obtain ⟨t,_,a⟩ := internal geo k o op l
  obtain ⟨c,_,_⟩ := internal geo k o op m
  obtain ⟨u,_,b⟩ := internal geo k o op n
  rw [sub_add_cancel] at t
  rw [add_sub_cancel_right] at u
  have no := (heavy_free geo k clean t a e).1
  have high := (half_edge geo clean c f).resolve_right no
  have low : ¬Heavy G (Z (i + 1)) (Z i) := fun y => no (half_forces geo clean c f y.1).2
  have non : 0 ≤ price R s (Z (i + 1)) := limits.1
  by_contra ht
  rcases (show price R s (Z (i + 1)) = 0 ∨ price R s (Z (i + 1)) = 1 by omega) with g|g
  · exact (heavy_free geo k clean u b g).2 high
  exact low (half_forces geo clean u g high.1).2

theorem received (k : Strip G s) (shield : Shield G s) (clean : Clear R s)
    (o : RimAt R h r) (hi : 7 ≤ G.degree h) :
    ((span (Active s r)).card : ℤ) ≤ receipt R s h := by
  obtain ⟨Z,op⟩ := second_row geo o
  have bound := path (Q := Active s r) (k := fun i => price R s (Z i)) (fun _ => limits.1)
    (fun _ => no_double geo k shield clean o op hi) (fun _ => after_half geo k clean o op)
  refine bound.trans ?_
  let T := Finset.univ.filter (Active s r)
  let key (i : Fin d) : W × W := (Z i,r (i + 1))
  have sub : T.image key ⊆ gifts R s h := by
    intro w m
    obtain ⟨j,u,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨view,out,_⟩ := internal geo k o op (Finset.mem_filter.mp u).2
    exact gift.mpr ⟨out,mem_pairs.mp (pair_member view),_,view.pair,o.order j⟩
  have inj : Function.Injective key := by
    intro j l e
    exact add_right_cancel (o.dist (congrArg Prod.snd e))
  have b := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => price R s x.1) sub
    (fun _ _ _ => limits.1)
  rw [Finset.sum_image inj.injOn] at b
  unfold cash
  rw [← Finset.sum_filter]
  exact b

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
