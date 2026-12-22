import MettapediaFourColor.LocalCapField
import MettapediaFourColor.LocalCyclic

/-!
# Transport along the other exterior paths

For each closed field take a face potential on the sphere. Along a
different exterior path its value is the same at every step. At a
turn, both used edges and the third incident edge carry zero.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G A : SimpleGraph V} [DecidableRel G.Adj]
  {i u v w m : V} {f : Sym2 V → Ink} {d : V → V → Ink} {R : V → V → V}

theorem turn (g : Geometry G) (r : Rho G R) (s : Sides G R f d)
    (a : G.Adj u v) (b : G.Adj u w) (quiet : ∀ t, f s(u, t) = 0) : d u v = d u w := by
  have move (t : V) (e : G.Adj u t) : d u t = d u (R u t) := by
    rw [s.glue e,← ink_zero,s.edge e,quiet]
  have h := r.three g a
  rcases list_three g a (r.near a) (r.near (r.near a)) (r.away a).symm h.1.symm
    h.2.1.symm _ b with rfl|rfl|rfl
  · rfl
  · exact move _ a
  exact (move _ a).trans (move _ (r.near a))

theorem Circuit.carry (c : Circuit G A i f) (g : Geometry G) (r : Rho G R)
    (s : Sides G R f d) (sub : A ≤ G) (n : ¬A.Reachable i u)
    (a : A.Adj u v) (walk : A.Reachable u m) (b : A.Adj m w) : d u v = d m w := by
  rw [reachable_iff_reflTransGen] at walk
  induction walk generalizing w with
  | refl =>
    by_cases h : v = w
    · rw [h]
    exact turn g r s (sub a) (sub b) (c.quiet _ _ _ n a b h)
  | @tail x y t e ih =>
    have off : ¬A.Reachable i x :=
      fun z => n (z.trans ((reachable_iff_reflTransGen _ _).mpr t).symm)
    have out : ¬A.Reachable i y := fun z => off (z.trans e.symm.reachable)
    have eq : d x y = d y x := by rw [← ink_zero,s.edge (sub e),c.still x y off e]
    refine ((ih e).trans eq).trans ?_
    by_cases h : x = w
    · rw [h]
    exact turn g r s (sub e.symm) (sub b) (c.quiet _ _ _ out e.symm b h)

variable [DecidableEq V] (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

def side (p : OrbitFace D.toRotationSystem → Ink) (u v : V) :=
  if e : G.Adj u v then p (dartOrbitFace D.toRotationSystem ⟨(u,v),e⟩) else 0

theorem side_val (p : OrbitFace D.toRotationSystem → Ink) (a : G.Adj u v) :
    side D p u v = p (dartOrbitFace D.toRotationSystem ⟨(u,v),a⟩) := dite_eq_left a

include sphere in
theorem Circuit.potential (c : Circuit G A i f) (g : Geometry G) :
    ∃ p, Sides G (around D) f (side D p) := by
  obtain ⟨p,hp⟩ := FaceCut.integrate D sphere g c.closed
  refine ⟨p,⟨?_,?_⟩⟩
  · intro j k e
    rw [side_val D _ (around_edge D e),side_val D _ e.symm,← around_dart D e]
    exact congrArg p (dartOrbitFace_phi_eq D.toRotationSystem ⟨(k,j),e.symm⟩)
  intro j k e
  rw [side_val D _ e,side_val D _ e.symm]
  exact hp ⟨(j,k),e⟩

end
end FourColor.Augment.Local.Cap
