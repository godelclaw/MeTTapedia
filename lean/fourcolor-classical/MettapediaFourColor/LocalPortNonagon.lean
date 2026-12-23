import MettapediaFourColor.LocalPortAlternative
import MettapediaFourColor.LocalPortPentagonClose

/-!
# A single accessible site on a nine-sided rim

The four sites in each direction form a virtual pentagon with
the common site. The three-gap rule works in a single exterior
class, allowing the matching of gaps to change at every step.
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

open Nine PlanarCuts

abbrev Nine.otherFive : Fin 5 → I := fun i => -(five i.rev)

namespace Cycle

include sphere in
theorem away (g : Geometry G) (c : Cycle D u d) (start : Model D u p m f)
    (lo : 1 < k) (path : Vertex.Route (disk D u) p q)
    (avail : Away (word D d q)) : ∃ i, i ≠ 0 ∧ Access D u m f (d i) := by
  obtain ⟨a,nz,once⟩ := avail
  have move (i) (ne : i ≠ 0) (only : ∀ j, word D d q j = a → j = i) :
      ∃ i, i ≠ 0 ∧ Access D u m f (d i) := by
    refine ⟨i,ne,?_⟩
    rw [access_iff sphere c g start]
    exact ⟨_,(Measure.positive _ start.proper).mpr ⟨q,path,rfl⟩,
      a,fun j diff e => diff (only j e.symm)⟩
  by_cases exists_a : ∃ i, word D d q i = a
  · obtain ⟨i,b⟩ := exists_a
    exact move i (by rintro rfl; exact nz b.symm) fun j e => once j e i b
  exact move ⟨1,lo⟩ (fun e => Nat.one_ne_zero (congrArg Fin.val e))
    fun j e => (exists_a ⟨_,e⟩).elim

include sphere in
theorem second_opening (g : Geometry G) (c : Cycle D u d) (start : Model D u p m f)
    (lo : 4 ≤ k) (hi : k ≤ 8) (l : Fin k) :
    ∃ i, i ≠ l ∧ Access D u m f (d i) := by
  have t := c.reroot l
  obtain ⟨q,path,e⟩ := (t.planar sphere g).alternative start.proper lo hi
  obtain ⟨i,ne,w⟩ := t.away sphere g start (by omega) path e
  exact ⟨l+i,by simpa only [ne_eq,add_eq_left] using ne,w⟩


variable {v : I → G.Dart}

include sphere in
theorem nine_iff (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f) :
    (∀ i, Access D u m f (v i) → i = 0) ↔
      Pentagon (disk D u) p (outer D ∘ v) five ∧
      Pentagon (disk D u) p (outer D ∘ v) otherFive := by
  have cut := c.planar sphere g
  constructor
  · intro trapped
    have no (q : Face D → Ink) (path : Vertex.Route (disk D u) p q) :
        ¬ Nine.free (word D v q) := by
      intro h
      obtain ⟨i,ne,a⟩ := c.away sphere g start (by decide) path h
      exact ne (trapped i a)
    refine ⟨⟨cut,start.proper,by unfold FiveSites Ordered; decide +kernel,?_⟩,
      ⟨cut,start.proper,by unfold FiveSites Ordered; decide +kernel,?_⟩⟩
    · intro q h x
      by_contra fail
      obtain ⟨r,t,win⟩ := Nine.escape cut (Vertex.route_proper start.proper h)
        (x := x) (fun i e => fail ⟨i,e⟩)
      exact no r (h.trans t) win
    intro q h x
    by_contra fail
    obtain ⟨r,t,a,nz,once⟩ := Nine.escape cut.reverse (Vertex.route_proper start.proper h)
      (x := x) (fun i e => fail ⟨i.rev,by simpa only [Function.comp_apply,otherFive,
        Fin.rev_rev] using e⟩)
    apply no r (h.trans t)
    refine ⟨a,by simpa only [word,Function.comp_apply,neg_zero] using nz,?_⟩
    intro i hi j hj
    exact neg_injective (once (-i) (by simpa only [word,Function.comp_apply,neg_neg] using hi)
      (-j) (by simpa only [word,Function.comp_apply,neg_neg] using hj))
  rintro ⟨l,r⟩ i a
  obtain ⟨w,pos,x,e⟩ := (access_iff sphere c g start i).mp a
  obtain ⟨q,path,rfl⟩ := (Measure.positive _ start.proper).mp pos
  obtain ⟨j,fj⟩ := l.full q path x
  obtain ⟨u,fu⟩ := r.full q path x
  have a : five j = i := Classical.byContradiction fun ne => e _ ne fj.symm
  have b : otherFive u = i := Classical.byContradiction fun ne => e _ ne fu.symm
  exact (show ∀ (i : I) (j u : Fin 5), five j = i → otherFive u = i → i = 0
    by decide +kernel) i j u a b

end Cycle


end
end FourColor.Augment.Local.Port.Dual
