import MettapediaFourColor.LocalPortOddMove

/-!
# Comparing simultaneous choices on two openings

Remove the two specified links, keeping both incident faces.
A proper lift of the same partition can differ in the first
coordinate only. Along a chain of the corresponding difference
the change of that coordinate is constant.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

def gap (D : Data G) (m n : G.Dart) : SimpleGraph (Face D) where
  Adj i j := i ≠ j ∧ ∃ t : G.Dart, t.edge ≠ m.edge ∧ t.edge ≠ n.edge ∧
    left D t = i ∧ outer D t = j
  symm := by
    constructor
    rintro i j ⟨ne,t,x,y,rfl,rfl⟩
    exact ⟨ne.symm,t.symm,by simpa using x,by simpa using y,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem gaps (b : atMark D p m) (n : G.Dart) :
    Vertex.Proper (gap D m n) p := by
  rintro _ _ ⟨_,t,h,_,rfl,rfl⟩ eq
  exact h ((b t).mp eq)

theorem gaps' (b : atMark D p n) (m : G.Dart) :
    Vertex.Proper (gap D m n) p := by
  rintro _ _ ⟨_,t,_,h,rfl,rfl⟩ eq
  exact h ((b t).mp eq)

def stepBit : Ink := (1,0)

section
variable {U : Type} {K : SimpleGraph U} {p q : U → Ink} {i j : U}

theorem lane_equal (pr : Vertex.Proper K q) (eq : ∀ i, (p i).2 = (q i).2)
    (w : (Vertex.chains K p stepBit).Reachable i j) :
    p i + q i = p j + q j := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => rfl
  | @tail x y _ d ih =>
    rw [ih]
    exact (show ∀ x y z w : Ink, x + y = stepBit → z ≠ w → x.2 = z.2 → y.2 = w.2 →
      x + z = y + w by decide +kernel) _ _ _ _ d.2 (pr d.1) (eq _) (eq _)

theorem apart (pr : Vertex.Proper K q) (eq : ∀ i, (p i).2 = (q i).2)
    (same : p i = p j) (ne : q i ≠ q j) :
    ¬ (Vertex.chains K p stepBit).Reachable i j := by
  intro w
  have t := lane_equal pr eq w
  rw [same] at t
  exact ne (add_left_cancel t)

theorem split_at (same : p i = p j)
    (sep : ¬ (Vertex.chains K p stepBit).Reachable i j) :
    Vertex.flip K p stepBit i i ≠ Vertex.flip K p stepBit i j := by
  rw [Vertex.flip,Vertex.flip,ite_eq_left (.refl _),ite_eq_right sep,same]
  exact (show ∀ t : Ink, t + stepBit ≠ t by decide +kernel) _
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
