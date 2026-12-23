import MettapediaFourColor.LocalPortInstall

/-!
# Opening a union of faces of a cubic sphere

At a vertex of the union, at most one outgoing dart has both sides
outside. Such a dart leaves the union precisely when its reverse is
absent from that list. An injective boundary circuit of length greater
than two guarantees this, even for a non-induced circuit.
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

def zone (D : Data G) (I : Face D → Prop) (v : V) :=
  ∃ e : G.Dart, e.snd = v ∧ I (left D e)

def freeEdge (D : Data G) (I : Face D → Prop) (e : G.Dart) :=
  ¬ I (left D e) ∧ ¬ I (outer D e)

theorem both (s : I (left D m)) :
    zone D I m.fst ∧ zone D I m.snd := by
  obtain ⟨e,he⟩ := D.toRotationSystem.phi.surjective m
  have t : advance D e = m := he
  refine ⟨⟨e,(ends e).1.symm.trans (congrArg (fun r : G.Dart => r.fst) t),?_⟩,
    ⟨m,rfl,s⟩⟩
  rwa [← advance_left (D := D) e,t]

theorem free_of_exit (cut : ¬ (zone D I m.fst ∧ zone D I m.snd)) :
    freeEdge D I m :=
  ⟨fun h => cut (both h),fun h => cut (both (m := m.symm) h).symm⟩

include sphere in
theorem third_edge (g : Geometry G) (s : I (left D m))
    (endpt : n.fst = m.snd) (away : freeEdge D I n) :
    n = spoke D m := by
  have r := around_rho D sphere g
  have b := m.adj.symm
  have c := r.three g b
  have d : G.Adj m.snd n.snd := endpt ▸ n.adj
  rcases list_three g b (r.near b) (r.near (r.near b)) (r.away b).symm c.1.symm
    c.2.1.symm _ d with h|h|h
  · have eq : n = m.symm := SimpleGraph.Dart.ext n _ (Prod.ext endpt h)
    subst n
    exact (away.2 s).elim
  · have eq : n = advance D m := SimpleGraph.Dart.ext n _
      (Prod.ext (endpt.trans (ends m).1.symm) (h.trans (ends m).2.symm))
    exact (away.1 (by rwa [eq,advance_left])).elim
  exact SimpleGraph.Dart.ext n _ (Prod.ext endpt h)

theorem perimeter (s : I u) :
    outline D u ≤ Cap.inside G (zone D I) := by
  intro i j h
  let e : G.Dart := ⟨(i,j),h.1⟩
  refine ⟨h.1,?_⟩
  rcases (border_iff e).mp h.2 with l|r
  · exact both (m := e) (l.symm ▸ s)
  exact (both (m := e.symm) (show I (outer D e) from r.symm ▸ s)).symm

theorem zone_path (s : I u) (l : left D m = u) (r : left D n = u) :
    (Cap.inside G (zone D I)).Reachable m.snd n.snd :=
  (around_rim l r).mono (perimeter s)

theorem cross_edge (s : I (left D m)) (t : I (outer D m)) :
    (Cap.inside G (zone D I)).Reachable m.snd m.symm.snd :=
  Adj.reachable ⟨m.adj.symm,(both s).2,(both (m := m.symm) t).2⟩

/-- The order on the external faces reverses the order at a corner
of an inside face. The two outer labels in this definition are ordered. -/
def sector (D : Data G) (I : Face D → Prop) (v w : Face D) :=
  ∃ e : G.Dart, I (left D e) ∧ outer D (advance D e) = v ∧ outer D e = w

variable {k : ℕ} [NeZero k] {z : Fin k → Face D}

include sphere in
theorem zone_ring (g : Geometry G)
    (simple : ∀ e f : G.Dart, left D e = left D f → outer D e = outer D f → e = f)
    (connect : ∀ a b, zone D I a → zone D I b → (Cap.inside G (zone D I)).Reachable a b)
    (dist : Function.Injective z) (long : ∀ i : Fin k, i + 1 + 1 ≠ i)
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
    have h₁ : j = i+1 := dist ((read j).symm.trans (by rw [h]; exact next i))
    have h₂ : j+1 = i := dist ((next j).symm.trans (by rw [h]; exact read i))
    exact long i (h₁ ▸ h₂)
  refine ⟨d,⟨root,fun i t => never _ (root i) t (free i),?_,?_,
    fun i j => connect _ _ (root i) (root j),fun i => (next i).trans (read _).symm⟩,
    funext read,never⟩
  · intro i j h
    have eq : d i = d j := third_edge sphere g (he j).1 h (free i)
    exact dist ((read i).symm.trans (eq ▸ read j))
  exact fun n s t => through n s (free_of_exit (fun h => t h.2))


end
end FourColor.Augment.Local.Port.Dual
