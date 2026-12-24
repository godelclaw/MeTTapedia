import MettapediaFourColor.LocalPortRegionWeight

/-!
# Propagation at a widest edge

With four tests every edge has width at most two under permanent
failure. At a widest edge the four neighbours have room for the
required changes only if all five edges have width two. Propagate
through the connected cubic graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace FourTests
variable {R : Fin 4 → Face D → Ink}

def span (D : Data K) (R : Fin 4 → Face D → Ink) (d : K.Dart) :=
  width R (left D d) (outer D d)

theorem reverse (d : K.Dart) : span D R d.symm = span D R d := flip _ _ _

include sphere g in
theorem fan (h : Locked D R) (d : K.Dart)
    (best : ∀ a, span D R a ≤ span D R d) :
    span D R d = 2 ∧ ∀ b : K.Dart, b.fst = d.fst → span D R b = 2 := by
  obtain ⟨a,b,ua,ub,tri,la,ra,lb,rb⟩ := sides_at sphere g d
  obtain ⟨c,e,_,_,_,lc,rc,le,re⟩ := sides_at sphere g d.symm
  have one : width R (outer D d) (corner D d.fst d.snd d.adj) = span D R a := by
    rw [span,la,ra]
  have two : width R (left D d) (corner D d.fst d.snd d.adj) = span D R b := by
    rw [span,lb,rb,flip]
  have three : width R (left D d) (corner D d.snd d.fst d.adj.symm) = span D R c := by
    rw [span,lc,rc]
    rfl
  have four : width R (outer D d) (corner D d.snd d.fst d.adj.symm) = span D R e := by
    rw [span,le,re,flip]
    rfl
  obtain ⟨f,t⟩ := cost R (left D d) (outer D d)
    (corner D d.fst d.snd d.adj) (corner D d.snd d.fst d.adj.symm)
  rw [one,two,three,four] at t
  change span D R d + _ ≤ 4 at f
  change 2 * span D R d + _ ≤ _ at t
  have r := h d
  have s := best a
  have u := best b
  have v := best c
  have w := best e
  have mx : span D R d = 2 := by omega
  refine ⟨mx,?_⟩
  intro m same
  rcases tri _ (show K.Adj d.fst m.snd by rw [← same]; exact m.adj) with z|z|z
  · exact (Dart.ext m d (Prod.ext same z)) ▸ mx
  · rw [Dart.ext m a (Prod.ext (same.trans ua.symm) z)]
    omega
  rw [Dart.ext m b (Prod.ext (same.trans ub.symm) z)]
  omega

include sphere g in
theorem constant (h : Locked D R) (d : K.Dart) : span D R d = 2 := by
  obtain ⟨a,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset K.Dart)
    (span D R) ⟨d,Finset.mem_univ _⟩
  have best : ∀ b, span D R b ≤ span D R a := fun b => maximal b (Finset.mem_univ _)
  obtain ⟨mx,base⟩ := fan sphere g h a best
  have propagate (v : V) (path : K.Reachable a.fst v) :
      ∀ b : K.Dart, b.fst = v → span D R b = 2 := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact base
    | @tail x y _ e ih =>
      let b : K.Dart := ⟨(x,y),e⟩
      have eq : span D R b.symm = span D R a := (reverse b).trans ((ih b rfl).trans mx.symm)
      exact (fan sphere g h b.symm (fun c => (best c).trans_eq eq.symm)).2
  exact propagate d.fst (g.conn _ _) d rfl

end FourTests

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
