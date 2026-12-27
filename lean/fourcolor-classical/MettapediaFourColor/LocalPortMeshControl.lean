import MettapediaFourColor.LocalPortMeshStable

/-!
# Simultaneous control in the actual edge field

From any conserved field whose distinguished comparisons form a
perfect matching, keep this matching and reduce the zero set by
inclusion. One such reduced set works for every request.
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

variable {E T : Finset (Sym2 V)}

def Pattern (D : Data G) (f : Sym2 V → Ink) (d : Sym2 V → F2) :=
  ∀ l : G.Dart, f l.edge = 0 →
    f (advance D l).edge = f (spoke D l).edge ∧
    (f (advance D l).edge).2 = 1 ∧
    f (advance D l).edge + f (advance D l.symm).edge = (d l.edge,0)

def Control (D : Data G) (f : Sym2 V → Ink) :=
  ∀ d : Sym2 V → F2, ∃ h, Phase.Layer G stepBit f h ∧ Pattern D h d ∧
    (∀ l : G.Dart, h l.edge = 0 ↔ f l.edge = 0) ∧
    ∀ l : G.Dart, Phase.Bit stepBit (f l.edge) → h l.edge = f l.edge

include sphere g in
theorem control_field (p : Mirrors D A F) (s : Straddles D A)
    (u : MinimalMarks D A a) : Control D (inField D A a) := by
  intro d
  obtain ⟨b,stays,ok⟩ := joint_choice sphere g u s d
  have supp : HoldsMatching (G := G) F (inField D A a) := retained p a
  have eq (l : G.Dart) : inField D A b l.edge = 0 ↔ inField D A a l.edge = 0 := by
    rw [zero_at,zero_at,stays l]
  refine ⟨_,field_layer sphere g p supp b,?_,eq,?_⟩
  · intro l zero
    have old := (zero_at D A b l).mp zero
    obtain ⟨x,y⟩ := paired_side sphere g old s
    exact ⟨x,y,(port_bit old s).trans (congrArg (fun i => (i,0)) (ok l ((stays l).mp old)))⟩
  intro l t
  have v := (retained p b l).mpr ((supp l).mp t)
  exact (show ∀ x y : Ink, Phase.Bit stepBit x → Phase.Bit stepBit y →
    (x = 0 ↔ y = 0) → x = y by unfold Phase.Bit; decide +kernel) _ _ v t (eq l)

include sphere g in
theorem reduce_field (h : Local.Full G F) (z : Boundary G f 0)
    (old : HoldsMatching (G := G) F f) :
    ∃ k, Phase.Layer G stepBit f k ∧ HoldsMatching (G := G) F k ∧
      (∀ l : G.Dart, k l.edge = 0 → f l.edge = 0) ∧ StableZeros G k ∧ Control D k := by
  obtain ⟨A,p⟩ := palettes sphere g h
  obtain ⟨c,readout⟩ := recover_marks sphere g p z old
  obtain ⟨a,u,o⟩ := minimize D A c
  refine ⟨_,field_layer sphere g p old a,retained p a,fun l t => ?_,stable_field sphere g p u,
    control_field sphere g p (both_tips sphere g h p) u⟩
  exact (readout l).mpr (o l ((zero_at D A a l).mp t))

include sphere g in
theorem every_matching (h : Local.Full G F) :
    ∃ k, Boundary G k 0 ∧ HoldsMatching (G := G) F k ∧ StableZeros G k ∧ Control D k := by
  obtain ⟨A,a,p,t,u,_⟩ := matching_choice sphere g h (fun _ => 0)
  exact ⟨_,Dual.conservation D sphere g _,retained p a,stable_field sphere g p u,
    control_field sphere g p t u⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
