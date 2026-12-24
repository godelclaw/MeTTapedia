import MettapediaFourColor.LocalPortPhaseSweep

/-!
# Changing the partition of the four colours

Only neighbours with the same first bit need different second bits.
Starting at a single gap, we may change the first bit on any set.
It suffices that every new tie and the surviving gap are bridges
among the ties. Cycles made entirely of old correct ties are harmless.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {G H : SimpleGraph W} {p q : W → Ink} {x y i j : W} {s b t : W → F2}

def ties (G : SimpleGraph W) (b : W → F2) : SimpleGraph W where
  Adj i j := G.Adj i j ∧ b i = b j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def pack (b t : W → F2) (i : W) : Ink := (b i,t i)

theorem packed : Vertex.Proper G (pack b t) ↔ Valid (ties G b) t := by
  constructor
  · intro h i j e eq
    exact h e.1 (Prod.ext e.2 eq)
  intro h i j e eq
  exact h ⟨e,congrArg Prod.fst eq⟩ (congrArg Prod.snd eq)

def Safe (G : SimpleGraph W) (x y : W) (p : W → Ink) (b : W → F2) :=
  ∀ ⦃i j⦄, (ties G b).Adj i j → (s(i, j) = s(x, y) ∨ (p i).1 ≠ (p j).1) →
    (ties G b).IsBridge s(i, j)

theorem locate (d : Defect G x y p) (e : G.Adj i j) (eq : (p i).2 = (p j).2) :
    s(i, j) = s(x, y) ∨ (p i).1 ≠ (p j).1 := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (Sym2.eq_iff.mpr (d.2 e (Prod.ext h eq)))
  exact .inr h

theorem restore [Finite W] (d : Defect G x y p) (safe : Safe G x y p b) :
    ∃ t, Sweep (ties G b) (fun i => (p i).2) t ∧ Vertex.Proper G (pack b t) := by
  obtain ⟨t,h,v⟩ := sweep (H := ties G b) (fun i => (p i).2)
    (fun _ _ e eq => safe e (locate d e.1 eq))
  exact ⟨t,h,packed.mpr v⟩

theorem obstruction [Finite W] (s : W → F2)
    (stuck : ¬∃ t, Vertex.Proper G (pack b t)) :
    ∃ i j, (ties G b).Adj i j ∧ s i = s j ∧
      ∃ (u : W) (c : (ties G b).Walk u u), c.IsCycle ∧ s(i, j) ∈ c.edges := by
  by_contra fail
  apply stuck
  have ready : ∀ ⦃i j⦄, (ties G b).Adj i j → s i = s j →
      (ties G b).IsBridge s(i, j) := by
    intro i j e same
    apply (isBridge_iff_forall_cycle_notMem (G := ties G b)
      (e := s(i, j)) e).mpr
    exact fun u c hc he => fail ⟨i,j,e,same,u,c,hc,he⟩
  obtain ⟨t,_,v⟩ := sweep s ready
  exact ⟨t,packed.mpr v⟩

open SimpleGraphDartRotation GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry K)
  {z : V → F2} {U : Finset V} (state : Narrow K z U)
  {P : Face D → Ink} {X Y : Face D} {B : Face D → F2}


include sphere a g state in
theorem gain (d : Defect H X Y P) (h : Safe H X Y P B) : ∃ t, Better K z t := by
  obtain ⟨_,_,proper⟩ := restore d h
  exact gain_of_tait g state (a.colour sphere g proper)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
