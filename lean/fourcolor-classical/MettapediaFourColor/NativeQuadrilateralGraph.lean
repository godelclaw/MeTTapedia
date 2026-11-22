import MettapediaFourColor.NativeQuadrilateralFilling

/-!
# A filling retains exactly the old graph and one named diagonal

Every retained cone vertex is a unique original disk vertex. This gives
a whole-carrier equivalence, and the native flip-and-deletion adjacency
law identifies its graph exactly: no old vertex or edge is forgotten.
Both diagonal endpoints and the complete colouring transport are literal.
-/
namespace FourColor.NativeQuadrilateralGraph

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere NativeQuadrilateralFilling

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4) (d : OuterDart R)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

local notation "S" => cone R disk simple four
local notation "g" => cone_geometry R disk simple four
local notation "f" => cone_four R disk simple four d
local notation "s" => cone_simple R disk simple four d

theorem old_witness (v : Vertex R disk simple four d) :
    ∃ w : V, NativeDiskCone.old R w = v.val := by
  rcases NativeDiskCone.exhaustive R v.val with found | atApex
  · exact found
  · have away := QuadrilateralHoleFilling.retained (S) (spoke R d) g f s v
    exact (away atApex).elim

def label (v : Vertex R disk simple four d) : V := (old_witness R disk simple four d v).choose

theorem labelled (v : Vertex R disk simple four d) :
    NativeDiskCone.old R (label R disk simple four d v) = v.val :=
  (old_witness R disk simple four d v).choose_spec

def equiv : Vertex R disk simple four d ≃ V where
  toFun := label R disk simple four d
  invFun := fun v => project R disk simple four d (NativeDiskCone.old R v)
  left_inv v := Subtype.ext ((project_old R disk simple four d _).trans
    (labelled R disk simple four d v))
  right_inv v := NativeDiskCone.old_injective R
    ((labelled R disk simple four d _).trans (project_old R disk simple four d v))

theorem corner_away (i : Fin 4) (nonzero : i ≠ 0) :
    TriangularFlip.corner (S) (spoke R d) i ≠ NativeDiskCone.apex R := by
  intro same
  exact nonzero (QuadrilateralHoleFilling.distinct (S) (spoke R d) g f s same)

def endpoint (i : Fin 4) : V :=
  label R disk simple four d
    (project R disk simple four d (TriangularFlip.corner (S) (spoke R d) i))

theorem endpoint_value (i : Fin 4) (nonzero : i ≠ 0) :
    NativeDiskCone.old R (endpoint R disk simple four d i) =
      TriangularFlip.corner (S) (spoke R d) i :=
  (labelled R disk simple four d _).trans
    (QuadrilateralHoleFilling.project_value (S) (spoke R d) g f s _
      (corner_away R disk simple four d i nonzero))

theorem endpoints_distinct : endpoint R disk simple four d 2 ≠ endpoint R disk simple four d 3 := by
  intro same
  have corners := congrArg (NativeDiskCone.old R) same
  rw [endpoint_value R disk simple four d 2 (by decide),
    endpoint_value R disk simple four d 3 (by decide)] at corners
  exact (by decide : (2 : Fin 4) ≠ 3)
    (QuadrilateralHoleFilling.distinct (S) (spoke R d) g f s corners)

def graph : SimpleGraph V where
  Adj u v := (rotationPrimalGraph R).Adj u v ∨
    (u = endpoint R disk simple four d 2 ∧ v = endpoint R disk simple four d 3) ∨
    (u = endpoint R disk simple four d 3 ∧ v = endpoint R disk simple four d 2)
  symm := by
    constructor
    intro u v edge
    rcases edge with old | ⟨left,right⟩ | ⟨left,right⟩
    · exact Or.inl old.symm
    · exact Or.inr (Or.inr ⟨right,left⟩)
    · exact Or.inr (Or.inl ⟨right,left⟩)
  loopless := by
    constructor
    intro u edge
    rcases edge with old | ⟨left,right⟩ | ⟨left,right⟩
    · exact old.ne rfl
    · exact endpoints_distinct R disk simple four d (left.symm.trans right)
    · exact endpoints_distinct R disk simple four d (right.symm.trans left)

def iso : rotationPrimalGraph (map R disk simple four d) ≃g graph R disk simple four d where
  toEquiv := equiv R disk simple four d
  map_rel_iff' := by
    intro u v
    change ((rotationPrimalGraph R).Adj (label R disk simple four d u)
        (label R disk simple four d v) ∨
      (label R disk simple four d u = endpoint R disk simple four d 2 ∧
        label R disk simple four d v = endpoint R disk simple four d 3) ∨
      (label R disk simple four d u = endpoint R disk simple four d 3 ∧
        label R disk simple four d v = endpoint R disk simple four d 2)) ↔ _
    rw [QuadrilateralHoleFilling.adjacency]
    rw [← labelled R disk simple four d u,← labelled R disk simple four d v,
      ← endpoint_value R disk simple four d 2 (by decide),
      ← endpoint_value R disk simple four d 3 (by decide)]
    rw [EulerianSimpleColouring.primal]
    simp only [NativeDiskCone.old_adj,(NativeDiskCone.old_injective R).eq_iff]

theorem diagonal : (graph R disk simple four d).Adj
    (endpoint R disk simple four d 2) (endpoint R disk simple four d 3) :=
  Or.inr (Or.inl ⟨rfl,rfl⟩)

end
end FourColor.NativeQuadrilateralGraph
