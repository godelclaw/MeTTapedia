import MettapediaFourColor.LocalPortZone

/-!
# A face patch may visit the same outside vertex twice

A circuit of distinct unoriented edges suffices. Read each occurrence
of a repeated vertex from the same exterior colouring.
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

variable {I : Face D → Prop} {a b : V}

variable {k : ℕ} [NeZero k] {z : Fin k → Face D}

include sphere in
theorem zone_sides (g : Geometry G)
    (simple : ∀ e f : G.Dart, left D e = left D f → outer D e = outer D f → e = f)
    (connect : ∀ a b, zone D I a → zone D I b → (Cap.inside G (zone D I)).Reachable a b)
    (same : ∀ i j, z i = z j → z (i+1) = z (j+1) → i = j)
    (reverse : ∀ i j, z j = z (i+1) → z (j+1) ≠ z i)
    (far : ∀ i, ¬I (z i))
    (list : ∀ i, sector D I (z i) (z (i+1)))
    (complete : ∀ m : G.Dart, I (left D m) → ¬I (outer D m) → ¬I (outer D (advance D m)) →
      ∃ i, outer D (advance D m) = z i ∧ outer D m = z (i+1)) :
    ∃ d : Fin k → G.Dart, PortRing D (zone D I) d ∧ left D ∘ d = z ∧
      ∀ e : G.Dart, zone D I e.fst → zone D I e.snd → ¬freeEdge D I e := by
  unfold sector at list
  choose e he using list
  let d (i) := spoke D (e i)
  have read (i) : left D (d i) = z i := (beside _).trans (he i).2.1
  have next (i) : outer D (d i) = z (i+1) := (behind sphere g _).trans (he i).2.2
  have root (i) : zone D I (d i).fst := (both (he i).1).2
  have free (i) : freeEdge D I (d i) :=
    ⟨by rw [read]; exact far _,by rw [next]; exact far _⟩
  have through (n : G.Dart) (s : zone D I n.fst) (a : freeEdge D I n) :
      ∃ i, d i = n := by
    obtain ⟨m,endpt,b⟩ := s
    have eq := third_edge sphere g b endpt.symm a
    subst n
    obtain ⟨i,l,r⟩ := complete m b (by rw [← behind sphere g m]; exact a.2)
      (by rw [← beside m]; exact a.1)
    exact ⟨i,simple _ _ ((read i).trans (l.symm.trans (beside m).symm))
      ((next i).trans (r.symm.trans (behind sphere g m).symm))⟩
  have never (n : G.Dart) (s : zone D I n.fst) (t : zone D I n.snd) (a : freeEdge D I n) :
      False := by
    obtain ⟨i,rfl⟩ := through n s a
    obtain ⟨j,h⟩ := through (d i).symm t ⟨a.2,a.1⟩
    exact reverse i j ((read j).symm.trans (by rw [h]; exact next i))
      ((next j).symm.trans (by rw [h]; exact read i))
  refine ⟨d,⟨root,fun i t => never _ (root i) t (free i),?_,?_,
    fun i j => connect _ _ (root i) (root j),fun i => (next i).trans (read _).symm⟩,
    funext read,never⟩
  · intro i j h
    have eq : d i = d j := third_edge sphere g (he j).1 h (free i)
    exact same i j ((read i).symm.trans (eq ▸ read j))
      ((next i).symm.trans (eq ▸ next j))
  exact fun n s t => through n s (free_of_exit (fun h => t h.2))


end
end FourColor.Augment.Local.Port.Dual
