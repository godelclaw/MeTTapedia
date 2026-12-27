import MettapediaFourColor.LocalPortMeshField

/-!
# Minimality means actual irreducibility in the retained direction

Every comparison that preserves the matching lives in the same
phase. Integration of any competing field reads its zeros in
the original partition, with no choice of global colour names.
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

def HoldsMatching {G : SimpleGraph V} (F : SimpleGraph V) (w : Sym2 V → Ink) :=
  ∀ l : G.Dart, Phase.Bit stepBit (w l.edge) ↔ F.Adj l.fst l.snd

def StableZeros (G : SimpleGraph V) (f : Sym2 V → Ink) :=
  ∀ h, Phase.Layer G stepBit f h → (∀ l : G.Dart, h l.edge = 0 → f l.edge = 0) →
    ∀ l : G.Dart, f l.edge = 0 → h l.edge = 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem keep_iff :
    Phase.Bit stepBit (f m.edge + h m.edge) ↔
      (Phase.Bit stepBit (f m.edge) ↔ Phase.Bit stepBit (h m.edge)) :=
  (show ∀ x y : Ink, Phase.Bit stepBit (x+y) ↔
    (Phase.Bit stepBit x ↔ Phase.Bit stepBit y) by unfold Phase.Bit; decide +kernel) _ _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem supported_phase (p : HoldsMatching (G := G) F f) (z : Boundary G h 0) :
    Phase.Layer G stepBit f h ↔ HoldsMatching (G := G) F h := by
  constructor
  · intro l m
    exact ((keep_iff (m := m) (f := f) (h := h)).mp (l.2 m.adj)).symm.trans (p m)
  intro k
  refine ⟨z,fun i j e => ?_⟩
  let l : G.Dart := ⟨(i,j),e⟩
  exact (keep_iff (m := l) (f := f) (h := h)).mpr ((p l).trans (k l).symm)

include sphere g in
theorem recover_marks (p : Mirrors D A F) (z : Boundary G h 0)
    (support : HoldsMatching (G := G) F h) :
    ∃ c, ∀ l : G.Dart, h l.edge = 0 ↔ Marked D A c l := by
  obtain ⟨q,readout⟩ := FaceCut.integrate D sphere g z
  refine ⟨fun i => (q i).1,fun l => ?_⟩
  rw [marked_iff,p l,← support l,← show q (left D l) + q (outer D l) = h l.edge from readout l]
  exact (show ∀ i j : Ink, i+j = 0 ↔ Phase.Bit stepBit (i+j) ∧ i.1 = j.1 by
    unfold Phase.Bit
    decide +kernel) _ _

include sphere g in
theorem field_layer (p : Mirrors D A F) (old : HoldsMatching (G := G) F f)
    (a : Face D → F2) :
    Phase.Layer G stepBit f (inField D A a) :=
  (supported_phase old (Dual.conservation D sphere g _)).mpr (retained p a)

include sphere g in
theorem stable_field (p : Mirrors D A F) (u : MinimalMarks D A a) :
    StableZeros G (inField D A a) := by
  intro h layer sub l zero
  have supp : HoldsMatching (G := G) F (inField D A a) := retained p a
  obtain ⟨c,readout⟩ := recover_marks sphere g p layer.1
    ((supported_phase supp layer.1).mp layer)
  apply (readout l).mpr
  exact u c (fun t h => (zero_at D A a t).mp (sub t ((readout t).mpr h)))
    l ((zero_at D A a l).mp zero)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
