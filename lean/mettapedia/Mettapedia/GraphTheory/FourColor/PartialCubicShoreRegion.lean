import Mettapedia.GraphTheory.FourColor.PartialCubicDartBoundary
import Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport
import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

/-! # A finite cubic trace supplies an actual shore region

Recorded darts name real incidences of the retained shore. Closure under
recorded edge reversal and the active slots of each full cubic star
proves saturation in the entire current component web. The exterior can
have arbitrary size and additional edges outside the recorded region.
-/
namespace Mettapedia.GraphTheory.FourColor.PartialCubicShoreRegion

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb VertexShoreKempeTransport
open GoertzelV24HexagonPairingTargetAwareBoundary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {W V : Type*} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (keep : V → Prop) (outer : RetainedDart data.toRotationSystem keep)
  {P : Diagram W} (F : Realization P G)

def selected (mask : Dart W → Prop) (d : ShoreD data keep) : Prop :=
  ∃ s, mask s ∧ ambientDart data keep d = F.dart s

instance selectedDecidable (mask : Dart W → Prop) [DecidablePred mask] :
    DecidablePred (selected data keep F mask) := fun d =>
  inferInstanceAs (Decidable (∃ s, mask s ∧ ambientDart data keep d = F.dart s))

def slot (s : Dart W) (retained : keep (F.vertex s.1)) : ShoreD data keep :=
  retainedDartEquivInternalSumBoundary data.toRotationSystem keep
    ⟨F.dart s,by
      change keep (F.dart s).fst
      rw [F.fst]
      exact retained⟩

theorem ambient_slot (s : Dart W) (retained : keep (F.vertex s.1)) :
    ambientDart data keep (slot data keep F s retained) = F.dart s :=
  congrArg Subtype.val ((retainedDartEquivInternalSumBoundary data.toRotationSystem keep).symm_apply_apply _)

theorem reversal_step (c : Coloring (vertexSidePortTangle data keep outer))
    (pair : TaitColorPair) (d e : ShoreD data keep)
    (activeD : pairActiveDart c pair d) (activeE : pairActiveDart c pair e)
    (reverse : ambientDart data keep e = (ambientDart data keep d).symm) :
    KempeConnected (vertexSidePortTangle data keep outer) c pair d e := by
  cases d with
  | inl i =>
    have same : e = .inl ((vertexSidePortTangle data keep outer).alpha i) :=
      ambientDart_injective data keep reverse
    exact Relation.EqvGen.rel _ _ ⟨activeD,activeE,Or.inr ⟨i,rfl,same⟩⟩
  | inr p =>
    have retained := ((vertexSidePortTangle data keep outer).vert e).property
    rw [shore_vertex data keep outer,reverse] at retained
    exact (p.property retained).elim

/-- A recorded local chain is a chain in the entire current exterior web. -/
theorem chain_connected (c : Coloring (vertexSidePortTangle data keep outer))
    (pair : TaitColorPair) {n : Nat} (path : Fin (n+1) → Dart W)
    (retained : ∀ i, keep (F.vertex (path i).1))
    (active : ∀ i, pairActiveDart c pair (slot data keep F (path i) (retained i)))
    (steps : ∀ i : Fin n, (path i.castSucc).1 = (path i.succ).1 ∨
      P.flip (path i.castSucc) = some (path i.succ)) (i : Fin (n+1)) :
    KempeConnected (vertexSidePortTangle data keep outer) c pair
      (slot data keep F (path 0) (retained 0)) (slot data keep F (path i) (retained i)) := by
  induction i using Fin.induction with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih =>
    apply Relation.EqvGen.trans _ _ _ ih
    rcases steps i with vertex | edge
    · apply Relation.EqvGen.rel
      refine ⟨active _,active _,Or.inl (Subtype.ext ?_)⟩
      rw [shore_vertex data keep outer,shore_vertex data keep outer,
        ambient_slot,ambient_slot,F.fst,F.fst,vertex]
    · apply reversal_step data keep outer c pair _ _ (active _) (active _)
      rw [ambient_slot,ambient_slot]
      exact (F.flip_eq _ _ edge).symm

/-- A saturated region exhausted by one recorded chain is exactly the
whole current component of its original root. -/
theorem chain_component (c : Coloring (vertexSidePortTangle data keep outer))
    (pair : TaitColorPair) (mask : Dart W → Prop)
    (region : KempeRegion (vertexSidePortTangle data keep outer) c pair (selected data keep F mask))
    {n : Nat} (path : Fin (n+1) → Dart W)
    (retained : ∀ i, keep (F.vertex (path i).1))
    (covered : ∀ s, mask s ↔ ∃ i, path i = s)
    (steps : ∀ i : Fin n, (path i.castSucc).1 = (path i.succ).1 ∨
      P.flip (path i.castSucc) = some (path i.succ))
    (root : ShoreD data keep) (first : ambientDart data keep root = F.dart (path 0))
    (d : ShoreD data keep) :
    selected data keep F mask d ↔
      KempeConnected (vertexSidePortTangle data keep outer) c pair root d := by
  have chosen (i) : selected data keep F mask (slot data keep F (path i) (retained i)) :=
    ⟨path i,(covered _).mpr ⟨i,rfl⟩,ambient_slot data keep F _ _⟩
  have start : root = slot data keep F (path 0) (retained 0) :=
    ambientDart_injective data keep (first.trans (ambient_slot data keep F _ _).symm)
  constructor
  · rintro ⟨s,hs,same⟩
    obtain ⟨i,equal⟩ := (covered s).mp hs
    have finish : d = slot data keep F (path i) (retained i) :=
      ambientDart_injective data keep
        (same.trans ((congrArg F.dart equal.symm).trans (ambient_slot data keep F _ _).symm))
    rw [start,finish]
    exact chain_connected data keep outer F c pair path retained
      (fun i => region.active _ (chosen i)) steps i
  · intro connected
    exact (PortTangleKempeRestriction.selected_iff_of_connected region connected).mp
      ⟨path 0,(covered _).mpr ⟨0,rfl⟩,first⟩

theorem selected_slot (injective : Function.Injective F.vertex)
    (mask : Dart W → Prop) (d : ShoreD data keep) (s : Dart W)
    (same : ambientDart data keep d = F.dart s) :
    selected data keep F mask d ↔ mask s := by
  constructor
  · rintro ⟨t,ht,equal⟩
    have ts := F.dart_injective injective (equal.symm.trans same)
    exact ts ▸ ht
  · intro hs
    exact ⟨s,hs,same⟩

/-- The mask is saturated in the actual current field, not in a graph of
independently chosen boundary possibilities. -/
theorem region (c : Coloring (vertexSidePortTangle data keep outer))
    (pair : TaitColorPair) (mask : Dart W → Prop) (a : Dart W → Color)
    (read : ∀ d s, ambientDart data keep d = F.dart s → c.color d = a s)
    (active : ∀ s, mask s → pairActiveColor pair (a s))
    (edge : ∀ s, mask s → ∃ t, P.flip s = some t ∧
      (keep (F.vertex t.1) → mask t))
    (star : ∀ s t, mask s → pairActiveColor pair (a (s.1,t)) → mask (s.1,t)) :
    KempeRegion (vertexSidePortTangle data keep outer) c pair (selected data keep F mask) := by
  have across : ∀ i : InternalDart data.toRotationSystem keep,
      selected data keep F mask (.inl i) →
        selected data keep F mask (.inl ((vertexSidePortTangle data keep outer).alpha i)) := by
    intro i selectedI
    obtain ⟨s,hs,same⟩ := selectedI
    obtain ⟨t,known,closed⟩ := edge s hs
    have opposite : ambientDart data keep
        (.inl ((vertexSidePortTangle data keep outer).alpha i)) = (F.dart s).symm := by
      change (ambientDart data keep (.inl i)).symm = _
      rw [same]
    have target : ambientDart data keep
        (.inl ((vertexSidePortTangle data keep outer).alpha i)) = F.dart t :=
      opposite.trans (F.flip_eq s t known)
    have retained : keep (F.vertex t.1) := by
      have h := ((vertexSidePortTangle data keep outer).vert
        (.inl ((vertexSidePortTangle data keep outer).alpha i))).property
      rw [shore_vertex data keep outer,target,F.fst] at h
      exact h
    exact ⟨t,closed retained,target⟩
  have along : ∀ d e : ShoreD data keep,
      pairActiveDart c pair e →
      (vertexSidePortTangle data keep outer).vert d =
        (vertexSidePortTangle data keep outer).vert e →
      selected data keep F mask d → selected data keep F mask e := by
    intro d e activeE sameVertex selectedD
    obtain ⟨s,hs,same⟩ := selectedD
    have atVertex : (ambientDart data keep e).fst = F.vertex s.1 :=
      (shore_vertex data keep outer e).symm.trans
        ((congrArg Subtype.val sameVertex).symm.trans
          ((shore_vertex data keep outer d).trans ((congrArg (fun d : G.Dart => d.fst) same).trans (F.fst s))))
    obtain ⟨t,actual⟩ := F.slots_surjective s.1 (ambientDart data keep e) atVertex
    refine ⟨(s.1,t),star s t hs ?_,actual.symm⟩
    change pairActiveColor pair (c.color e) at activeE
    rwa [read e (s.1,t) actual.symm] at activeE
  exact {
    active := by
      rintro d ⟨s,hs,same⟩
      change pairActiveColor pair (c.color d)
      rw [read d s same]
      exact active s hs
    alpha_closed := by
      intro i
      constructor
      · intro h
        have h' := across ((vertexSidePortTangle data keep outer).alpha i) h
        simpa only [(vertexSidePortTangle data keep outer).alpha_involutive] using h'
      · exact across i
    vertex_closed := by
      intro d e hd he same
      exact ⟨along d e he same,along e d hd same.symm⟩ }

end
end Mettapedia.GraphTheory.FourColor.PartialCubicShoreRegion
