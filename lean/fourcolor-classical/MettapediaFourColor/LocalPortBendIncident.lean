import MettapediaFourColor.LocalPortBendTouch

/-!
# A boundary pentagon with two interior neighbours

Start on an edge inside the removed patch. The previous and
next darts touch the patch. Only slots two and three can lead
to the two interior neighbours. A remaining neighbour sees one
of those neighbours across a retained spoke.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

variable {S : V → Prop} (ring : PortRing D S d) {b c : Face D → F2}

variable {x y k : Face D} {a : Bool}

variable {t : Face D}

include ring in
theorem inner (off : x ∉ Set.range (left D ∘ d)) (m : G.Dart)
    (side : outer D m = x) (ex : ¬ (S m.fst ∧ S m.snd)) :
    ¬ S m.fst ∧ ¬ S m.snd := by
  have far : ¬ S m.fst := avoids ring off (m := m.symm) side
    (fun p => ex p.symm) side
  refine ⟨far,fun yes => ?_⟩
  obtain ⟨i,e⟩ := ring.onto m.symm yes far
  exact off ⟨i,(congrArg (left D) e).trans side⟩

include ring in
theorem slot {r : Fin 5 → G.Dart} (R : Cycle D k r)
    (hidden : S (r 0).fst ∧ S (r 0).snd)
    (off : x ∉ Set.range (left D ∘ d)) (kx : (Outside D S).Adj k x) :
    ∃ i, (i = 2 ∨ i = 3) ∧ outer D (r i) = x ∧ ¬ S (r i).fst ∧ ¬ S (r i).snd := by
  obtain ⟨_,m,e,base,side⟩ := kx
  obtain ⟨i,rfl⟩ := R.onto m ((on_rim _).mpr base)
  obtain ⟨far,dist⟩ := inner ring off _ side e
  have link (j : Fin 5) : (r (j+1)).fst = (r j).snd :=
    (congrArg (fun m : G.Dart => m.fst) (R.next j).symm).trans (Dual.ends _).1
  refine ⟨i,?_,side,far,dist⟩
  fin_cases i
  · exact (far hidden.1).elim
  · exact (far ((congrArg S (link 0).symm).mp hidden.2)).elim
  · exact .inl rfl
  · exact .inr rfl
  exact (dist ((congrArg S (link 4)).mp hidden.1)).elim

include sphere g ring in
theorem near_edge (small : ShortFaces.size D.toRotationSystem k = 5)
    (hidden : ∃ e : G.Dart, left D e = k ∧ S e.fst ∧ S e.snd)
    (off : x ∉ Set.range (left D ∘ d)) (far : y ∉ Set.range (left D ∘ d))
    (diff : x ≠ y) (kx : (Outside D S).Adj k x) (ky : (Outside D S).Adj k y)
    (kt : (Outside D S).Adj k t) (tx : t ≠ x) (ty : t ≠ y) :
    Touch (Outside D S) x y t := by
  obtain ⟨e,base,kept⟩ := hidden
  obtain ⟨r,R,zero⟩ := index base (show (Dual.rim D k).card = 5 from small)
  have hidden : S (r 0).fst ∧ S (r 0).snd := zero.symm ▸ kept
  obtain ⟨i,I,ix,fi,si⟩ := slot ring R hidden off kx
  obtain ⟨j,J,jy,fj,sj⟩ := slot ring R hidden far ky
  obtain ⟨_,m,keep,src,dst⟩ := kt
  obtain ⟨u,rfl⟩ := R.onto m ((on_rim _).mpr src)
  have ij : i ≠ j := fun e => diff (ix.symm.trans ((congrArg (outer D ∘ r) e).trans jy))
  have ui : u ≠ i := fun e => tx (dst.symm.trans ((congrArg (outer D ∘ r) e).trans ix))
  have uj : u ≠ j := fun e => ty (dst.symm.trans ((congrArg (outer D ∘ r) e).trans jy))
  have u0 : u ≠ 0 := fun e => keep (e.symm ▸ hidden)
  have next (l) (no : ¬ S (r l).snd) :
      (Outside D S).Adj (outer D (r l)) (outer D (r (l+1))) := by
    have link := outside_link (S := S) (e := spoke D (r l)) sphere (fun t => no t.1)
    rw [beside,behind sphere g,R.next] at link
    exact link.symm
  have see (l) (first : ¬ S (r l).fst) (last : ¬ S (r l).snd)
      (e : u + 1 = l ∨ l + 1 = u) : (Outside D S).Adj (outer D (r l)) t := by
    rw [← dst]
    rcases e with eq|eq
    · have h := (congrArg (fun d : G.Dart => d.fst) ((R.next u).trans (congrArg r eq))).symm
      have n : ¬ S (r u).snd := fun t =>
        first ((congrArg S (h.trans (Dual.ends _).1).symm).mp t)
      simpa only [eq] using (next u n).symm
    rw [← eq]
    exact next _ last
  have positions : ∀ i j u : Fin 5, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      i ≠ j → u ≠ i → u ≠ j → u ≠ 0 →
      (u + 1 = i ∨ i + 1 = u) ∨ (u + 1 = j ∨ j + 1 = u) := by decide
  unfold Touch
  rw [← ix,← jy]
  exact (positions _ _ _ I J ij ui uj u0).imp (see _ fi si) (see _ fj sj)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
