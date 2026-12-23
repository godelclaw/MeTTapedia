import MettapediaFourColor.LocalPortWindowName
import MettapediaFourColor.LocalPortPentagonClose

/-!
# An exact two-pentagon alternative on the octagon

An opening confined to a diameter gives two pentagons sharing that
diameter. The same full exterior class works on the two windows.
Conversely a colour used on both windows cannot have its only
occurrence off the diameter.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

namespace Cycle


open Eight PlanarCuts
variable {v : I → G.Dart}
abbrev firstFive : Fin 5 → I := fun i => i.castSucc.castSucc.castSucc
abbrev lastFive : Fin 5 → I := fun i => 4 + firstFive i

include sphere in
theorem eight_path (g : Geometry G) (c : Cycle D u v) (ok : Vertex.Proper (disk D u) p)
    {x : Ink} (miss : ∀ i, word D v p (firstFive i) ≠ x) :
    ∃ r, Vertex.Route (disk D u) p r ∧ free (word D v r) := by
  obtain ⟨q,h,a,b,y⟩ := (c.planar sphere g).name_missing ok (s := firstFive) rfl rfl miss
  have pq := Vertex.route_proper ok h
  have step {l : Face D → Ink} (path : Vertex.Route (disk D u) p l)
      (act : lastCut (word D v l)) :
      ∃ r, Vertex.Route (disk D u) p r ∧ free (word D v r) := by
    rcases act with stop|⟨turn,after⟩
    · exact ⟨_,path,stop⟩
    obtain ⟨r,t,e⟩ := cut_step sphere g c (Vertex.route_proper ok path)
      (P := free) (by decide : B ≠ 0) turn after
    exact ⟨_,path.trans t,e⟩
  rcases Eight.reach (w := word D v q) (fun i => pq (c.pair sphere g i)) a b y with
    done|⟨turn,after⟩
  · exact step h done
  obtain ⟨r,t,e⟩ := cut_step sphere g c pq (P := lastCut) (by decide : B ≠ 0) turn after
  exact step (h.trans t) e

include sphere in
theorem eight_left (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f)
    (miss : ∀ i, Access D u m f (v i) → i = 0 ∨ i = 4) :
    Pentagon (disk D u) p (outer D ∘ v) firstFive := by
  refine ⟨planar sphere c g,start.proper,?_,?_⟩
  · unfold FiveSites Ordered
    decide +kernel
  intro q h x
  by_contra stuck
  have avoid (i) : word D v q (firstFive i) ≠ x := fun t => stuck ⟨i,t⟩
  obtain ⟨r,t,a,no,far,only⟩ := eight_path sphere g c (Vertex.route_proper start.proper h) avoid
  have conflict (i) (off : i ≠ (0 : I)) (e : i ≠ 4)
      (uniq : ∀ j, word D v r j = a → j = i) : False := by
    apply (not_or.mpr ⟨off,e⟩)
    apply miss
    rw [access_iff sphere c g start]
    exact ⟨_,(Measure.positive _ start.proper).mpr ⟨r,h.trans t,rfl⟩,
      a,fun j ne z => ne (uniq j z.symm)⟩
  by_cases found : ∃ i, word D v r i = a
  · obtain ⟨i,b⟩ := found
    exact conflict i (by rintro rfl; exact no b.symm) (by rintro rfl; exact far b.symm)
      (fun j e => only j i e b)
  exact conflict 1 (by decide) (by decide) fun j e => (found ⟨_,e⟩).elim

include sphere in
theorem eight_iff (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f) :
    (∀ i, Access D u m f (v i) → i = 0 ∨ i = 4) ↔
      Pentagon (disk D u) p (outer D ∘ v) firstFive ∧
      Pentagon (disk D u) p (outer D ∘ v) lastFive := by
  constructor
  · intro miss
    have other := eight_left sphere g (c.reroot 4) start (by
      intro i e
      exact (show ∀ i : I, (4+i = 0 ∨ 4+i = 4) → i = 0 ∨ i = 4 by decide +kernel)
        i (miss _ e))
    exact ⟨eight_left sphere g c start miss,⟨planar sphere c g,start.proper,
      by unfold FiveSites Ordered; decide +kernel,other.full⟩⟩
  rintro ⟨l,r⟩ i a
  obtain ⟨w,pos,x,e⟩ := (access_iff sphere c g start i).mp a
  obtain ⟨q,path,rfl⟩ := (Measure.positive _ start.proper).mp pos
  obtain ⟨j,fj⟩ := l.full q path x
  obtain ⟨u,fu⟩ := r.full q path x
  have a : firstFive j = i := Classical.byContradiction fun ne => e _ ne fj.symm
  have b : lastFive u = i := Classical.byContradiction fun ne => e _ ne fu.symm
  exact (show ∀ (i : I) (j u : Fin 5), firstFive j = i → lastFive u = i → i = 0 ∨ i = 4
    by decide +kernel) i j u a b

end Cycle

end
end FourColor.Augment.Local.Port.Dual
