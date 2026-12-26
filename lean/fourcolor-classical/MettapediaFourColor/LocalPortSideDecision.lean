import MettapediaFourColor.LocalPortSideSufficiency

/-!
# A decision theorem for prescribed large faces

The large faces use the two colours with second bit one.
The statement tests exactly this prescription, while leaving
the pentagons all four colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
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

open Corners
variable {a : Face D → F2} {c : Face D → Ink}

include sphere g in
theorem matching_iff (five : CyclicallyFiveEdgeConnected G) (cl : LowFaces.Clear D) :
    (∃ c, Completes D a c) ↔ Fixed D a ∧ Enough (options D a) := by
  have sp := sparse sphere g five cl
  rw [criterion sp fits]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨prescribed h,necessary sphere g sp h⟩
  rintro ⟨fix,_,ok⟩
  exact sufficient sphere g five fix ok

include sphere g in
theorem decision_iff (five : CyclicallyFiveEdgeConnected G) (cl : LowFaces.Clear D)
    {n : ℕ} (stop : prune (prune^[n] (options D a)) = prune^[n] (options D a)) :
    (∃ c, Completes D a c) ↔
      Fixed D a ∧ ∀ s, (prune^[n] (options D a) s).Nonempty := by
  have sp := sparse sphere g five cl
  rw [matching_iff sphere g five cl,criterion sp fits,decision sp fits stop]

include sphere g in
theorem supported_tait (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (fix : Fixed D a)
    (supply : LowFaces.Clear D → ∃ C : Tile (lows D) → Finset (Face D),
      (∀ s, C s ⊆ options D a s) ∧ Corners.Supported C) :
    TaitColorable G := by
  by_contra no
  have cl := clear_of_failure sphere g internal size all no
  obtain ⟨C,sub,ok⟩ := supply cl
  have fit : Corners.Fits C := fun s => (sub s).trans (fits s)
  obtain ⟨f,mem,sep⟩ := choose_joint (sparse sphere g internal.1 cl) fit ok
  have choice : Corners.Choice (options D a) f := ⟨fun s => sub s (mem s),sep⟩
  obtain ⟨_,h⟩ := sufficient sphere g internal.1 fix choice
  exact no (Chamber.colour sphere g h.1)

include sphere g in
theorem no_triples (five : CyclicallyFiveEdgeConnected G) (fix : Fixed D a)
    (empty : IsEmpty (Tile (lows D))) : ∃ c, Completes D a c :=
  sufficient sphere g five fix (pick := fun s => isEmptyElim s)
    ⟨fun s => isEmptyElim s,fun s => isEmptyElim s⟩

include sphere g in
theorem residual (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) :
    (∃ r', Better G r r') ∨ (LowFaces.Clear D ∧ ∀ a, Fixed D a →
      ∃ n ≤ Corners.weight (options D a), ∃ s, prune^[n] (options D a) s = ∅) := by
  by_cases win : TaitColorable G
  · exact .inl (gain_of_tait g state win)
  have cl := clear_of_failure sphere g internal size all win
  refine .inr ⟨cl,fun a fix => ?_⟩
  obtain ⟨n,lim,h⟩ := Corners.stable (options D a)
  refine ⟨n,lim,?_⟩
  by_contra no
  obtain ⟨_,c⟩ := (decision_iff sphere g internal.1 cl h).mpr
    ⟨fix,fun s => Finset.nonempty_iff_ne_empty.mpr (fun e => no ⟨s,e⟩)⟩
  exact win (Chamber.colour sphere g c.1)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
