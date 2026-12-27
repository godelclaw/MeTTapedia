import MettapediaFourColor.LocalPortResidueHolds

/-!
# Reserving one name at a contact

Away from the centre and its neighbours, keep the exact set with
the specified name. The other three names may change throughout
the map. This reservation is available for any of the four names.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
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


open Junction.Opposite SphericalTurns



def reserveAt (D : Data G) (p : Face D → Ink) (u : Face D) (name : Ink) (z : Face D) :=
  z = u ∨ p z = name ∧ ¬ (dualGraph D).Adj u z

variable {name : Ink}

theorem touches (h : atMark D p m) (e : (dualGraph D).Adj x y) (same : p x = p y) :
    x = left D m ∨ y = left D m := by
  obtain ⟨_,d,_,rfl,rfl⟩ := e
  rcases (dart_edge_eq_iff d m).mp ((h d).mp same) with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

include sphere in
theorem unshifted (h : atMark D p m) (ne : p (left D m) ≠ name) :
    Apart (sphereDual sphere) (fun x => p x = name) := by
  intro d i j
  rcases touches h (SideBit.link sphere d) (i.trans j.symm) with l|l
  · exact ne ((congrArg p l).symm.trans i)
  exact ne ((congrArg p l).symm.trans j)

include sphere in
theorem reserved (h : atMark D p m) (b : Ink) :
    Apart (sphereDual sphere) (reserveAt D p (left D m) b) := by
  intro d i j
  have adj := SideBit.link sphere d
  change reserveAt D p (left D m) b (left D d) at i
  change reserveAt D p (left D m) b (outer D d) at j
  rcases i with l|⟨a,t⟩ <;> rcases j with e|⟨w,z⟩
  · exact adj.ne (l.trans e.symm)
  · exact z (l ▸ adj)
  · exact t (e ▸ adj.symm)
  rcases touches h adj (a.trans w.symm) with l|e
  · exact z (l ▸ adj)
  exact t (e ▸ adj.symm)

def fixedAway (D : Data G) (p : Face D → Ink) (u : Face D) (name : Ink) :=
  ∃ q, Vertex.Proper (dualGraph D) q ∧ q u = name ∧
    ∀ x, x ≠ u → ¬ (dualGraph D).Adj u x → (q x = name ↔ p x = name)

theorem reserve_iff : Holds D (reserveAt D p u name) name ↔ fixedAway D p u name := by
  constructor
  · rintro ⟨q,h,s⟩
    refine ⟨q,h,(s u).mpr (.inl rfl),?_⟩
    intro x ne na
    simp [s,reserveAt,ne,na]
  rintro ⟨q,h,hq,t⟩
  refine ⟨q,h,fun x => ?_⟩
  by_cases e : x = u
  · simp [reserveAt,e,hq]
  by_cases a : (dualGraph D).Adj u x
  · have off : q x ≠ name := fun j => h a (hq.trans j.symm)
    simp [reserveAt,e,a,off]
  simp [reserveAt,e,a,t x e a]

include sphere in
theorem four_choices (h : atMark D p m) (b : Ink) :
    let A := reserveAt D p (left D m) b
    fixedAway D p (left D m) b ↔
      Works (space (sphereDual sphere) A) (demands (sphereDual sphere) A) :=
  reserve_iff.symm.trans (holds_exact sphere (reserved sphere h b) b)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
