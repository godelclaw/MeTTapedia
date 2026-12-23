import MettapediaFourColor.LocalPortVirtual

/-!
# When the omitted sites form a clique

If the unselected sites are pairwise adjacent, any colour which
avoids the selected sites is free at some unselected opening.
Consequently inaccessibility of all unselected openings is
equivalent to seeing the full palette on the selected sites at
every stage. This applies to one omitted site and to two consecutive
omitted sites, with no bound on the number of retained sites.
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


variable {I : Type} {s : I → Fin k}

def CliqueRest (D : Data G) (u : Face D) (d : Fin k → G.Dart) (s : I → Fin k) :=
  ∀ i j, i ∉ Set.range s → j ∉ Set.range s → i ≠ j →
    (disk D u).Adj (outer D (d i)) (outer D (d j))

include sphere in
theorem cover_iff (g : Geometry G) (c : Cycle D u d) (start : Model D u p m f)
    (someOff : ∃ i, i ∉ Set.range s) (clique : CliqueRest D u d s) :
    Vertex.Covers (disk D u) p (outer D ∘ d ∘ s) ↔
      ∀ i, i ∉ Set.range s → ¬ Access D u m f (d i) := by
  constructor
  · intro cover i off reach
    obtain ⟨w,pos,a,free⟩ := (access_iff sphere c g start i).mp reach
    obtain ⟨q,path,rfl⟩ :=
      (PlanarCuts.Measure.positive (planar sphere c g) start.proper).mp pos
    obtain ⟨j,e⟩ := cover q path a
    exact free (s j) (fun u => off ⟨j,u⟩) e.symm
  intro blocked q path a
  by_contra no
  have off (i) (eq : q (outer D (d i)) = a) : i ∉ Set.range s := by
    rintro ⟨j,rfl⟩
    exact no ⟨j,eq⟩
  have expose (i) (hi : i ∉ Set.range s) (only : ∀ j, q (outer D (d j)) = a → j = i) :
      False := by
    apply blocked i hi
    rw [access_iff sphere c g start]
    exact ⟨_,(PlanarCuts.Measure.positive _ start.proper).mpr ⟨q,path,rfl⟩,
      a,fun j ne h => ne (only j h.symm)⟩
  by_cases e : ∃ i, q (outer D (d i)) = a
  · obtain ⟨i,h⟩ := e
    refine expose i (off i h) (fun j e => Classical.byContradiction fun ne => ?_)
    exact Vertex.route_proper start.proper path
      (clique j i (off j e) (off i h) ne) (e.trans h.symm)
  obtain ⟨i,v⟩ := someOff
  exact expose i v fun j h => (e ⟨j,h⟩).elim

include sphere in
theorem virtual (g : Geometry G) (c : Cycle D u d) (start : Model D u p m f)
    {t : Fin 5 → Fin k} (inOrder : PlanarCuts.FiveSites t)
    (someOff : ∃ i, i ∉ Set.range t) (clique : CliqueRest D u d t)
    (miss : ∀ i, i ∉ Set.range t → ¬ Access D u m f (d i)) (i : Fin 5) :
    (Vertex.forced (disk D u) p).Adj (outer D (d (t i))) (outer D (d (t (i+1)))) :=
  (planar sphere c g).virtual_side start.proper inOrder
    ((cover_iff sphere g c start someOff clique).mpr miss) i

end Cycle

end
end FourColor.Augment.Local.Port.Dual
