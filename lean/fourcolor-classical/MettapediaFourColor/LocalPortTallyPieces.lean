import MettapediaFourColor.LocalPortTallyLinear

/-!
# Components seen by all constant bits
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {X Y : W → Prop} {x i j : W}

def Steady (G : SimpleGraph W) (X : W → Prop) (b : W → F2) :=
  ∀ ⦃i j⦄, G.Adj i j → X i → X j → b i = b j

/-- A component is determined by all tests constant along the allowed edges. -/
def piece (G : SimpleGraph W) (X : W → Prop) (i : W) : Set W :=
  {j | X j ∧ ∀ b, Steady G X b → b i = b j}

theorem self (G : SimpleGraph W) (hi : X i) : i ∈ piece G X i :=
  ⟨hi,fun _ _ => rfl⟩

theorem member (_hi : X i) : j ∈ piece G X i ↔ X j ∧ piece G X j = piece G X i := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    ext v
    exact and_congr_right fun _ => forall_congr' fun b => forall_congr' fun l => by rw [h.2 b l]
  rintro ⟨hj,e⟩
  rw [← e]
  exact self G hj

theorem same (ij : G.Adj i j) (hi : X i) (hj : X j) :
    piece G X i = piece G X j :=
  ((member hj).mp ⟨hi,fun _ b => b ij.symm hj hi⟩).2

variable [Fintype W]

def vertices (X : W → Prop) := Finset.univ.filter X
def pieces (G : SimpleGraph W) (X : W → Prop) :=
  (vertices X).image (piece G X)

def near (G : SimpleGraph W) (x : W) (C : Set W) := ∃ i ∈ C, G.Adj x i

def away (G : SimpleGraph W) (x : W) (X : W → Prop) :=
  (pieces G X).filter (fun C => ¬ near G x C)

theorem instance_of {C : Set W} : C ∈ pieces G X ↔ ∃ i, X i ∧ piece G X i = C := by
  simp [pieces,vertices]

theorem present (G : SimpleGraph W) (hi : X i) : piece G X i ∈ pieces G X :=
  instance_of.mpr ⟨_,hi,rfl⟩

theorem locate {C : Set W} (c : C ∈ pieces G X) (h : i ∈ C) :
    X i ∧ piece G X i = C := by
  obtain ⟨j,hj,rfl⟩ := instance_of.mp c
  exact (member hj).mp h

def anchor (G : SimpleGraph W) (X : W → Prop) (C : ↥(pieces G X)) : W :=
  Classical.choose (instance_of.mp C.property)

theorem base (C : ↥(pieces G X)) :
    X (anchor G X C) ∧ piece G X (anchor G X C) = C.val :=
  Classical.choose_spec (instance_of.mp C.property)

theorem selected (C : ↥(pieces G X)) : anchor G X C ∈ C.val := by
  exact (base C).2 ▸ self G (base C).1

def plant (G : SimpleGraph W) (x : W) (X : W → Prop) :
    (↥(away G x X) → F2) →ₗ[F2] (W → F2) where
  toFun := fun b i =>
    if h : X i ∧ ¬ near G x (piece G X i) then
      b ⟨piece G X i,Finset.mem_filter.mpr ⟨present G h.1,h.2⟩⟩ else 0
  map_add' := by
    intro u v
    funext j
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro k b
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem plant_injective : Function.Injective (plant G x X) := by
  intro u v e
  funext C
  have a := Finset.mem_filter.mp (show C.val ∈ away G x X from C.property)
  obtain ⟨i,hi,c⟩ := instance_of.mp a.1
  have h : X i ∧ ¬ near G x (piece G X i) := ⟨hi,c.symm ▸ a.2⟩
  have z := congrFun e i
  simp only [plant, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h] at z
  exact (congrArg u (Subtype.ext c.symm)).trans (z.trans (congrArg v (Subtype.ext c)))

end
end FourColor.Augment.Local.Port.Vertex.Tally
