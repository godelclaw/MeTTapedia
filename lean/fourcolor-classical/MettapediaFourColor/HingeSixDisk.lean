import MettapediaFourColor.HingeSixHole
import MettapediaFourColor.HingeSix

/-!
# Closing an indexed hexagonal disk with an inscribed triangle

Only the parity of the six ports is needed to read the cone rotation.
Rim edges and any diameter chords respect it. The disk condition
excludes short chords. The cone construction can choose either orientation.
-/
namespace FourColor.SixRing.Disk
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere IndexedTriangularDisk TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {step : Equiv.Perm Column}
  (C : Cap R step) (plain : NativeSimpleCore.Simple R)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

include C in
theorem large : 3 ≤ Fintype.card V := by
  have count := Fintype.card_le_of_injective _ C.port.injective
  simp only [Column,Fintype.card_fin] at count
  omega

local notation "H" => NativeDiskCone.graph R
local notation "r" => NativeDiskCone.data R C.geometry plain (large C)
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem (H) (r)

def port (i : Column) := NativeDiskCone.old R (C.port i)

theorem port_injective : Function.Injective (port C) :=
  (NativeDiskCone.old_injective R).comp C.port.injective

theorem spokeEdge (i : Column) : (H).Adj (NativeDiskCone.apex R) (port C i) :=
  (NativeDiskCone.apex_adj R _).mpr (C.port_boundary i)

def spoke (i : Column) : (T).D :=
  ⟨(NativeDiskCone.apex R,port C i),
    spokeEdge C i⟩

theorem spoke_at (i : Column) : (T).vertOf (spoke C plain i) =
    NativeDiskCone.apex R := rfl

theorem geometry : Geometry (T) :=
  EulerianSphere.ofSimple (r) (NativeDiskCone.sphere R C.geometry plain (large C))

theorem six (i : Column) : degree (T) ((T).vertOf (spoke C plain i)) = 6 := by
  rw [spoke_at,EulerianSimpleColouring.degree]
  exact ((H).degree_instance_independent _ _ _).trans
    ((NativeDiskCone.apex_degree R C.geometry).trans (C.outer_count.trans (Fintype.card_fin 6)))

theorem simple (i : Column) : SimpleAt (T) ((T).vertOf (spoke C plain i)) := by
  intro a b source target same
  apply SimpleGraph.Dart.ext
  exact Prod.ext (source.trans target.symm) same

def Alternates : Prop :=
  ∀ i j, (rotationPrimalGraph R).Adj (C.port i) (C.port j) → i.val % 2 ≠ j.val % 2

local notation "d" => spoke C plain 1
local notation "geo" => geometry C plain
local notation "sixfold" => six C plain 1
local notation "simpAt" => simple C plain 1
local notation "P" => HexagonTriangleFilling.program (T) d geo sixfold simpAt

abbrev child := (P).fill
abbrev old (v : V) := HexagonTriangleFilling.image (T) d geo sixfold simpAt (NativeDiskCone.old R v)

theorem spherical : Geometry (child C plain) := (P).fill_spherical

theorem darts : Nat.card (child C plain).D = Nat.card R.D + 6 := by
  have after := (P).fill_darts
  simp only [Fintype.card_eq_nat_card] at after
  change Nat.card (child C plain).D + 6 = Nat.card (H).Dart at after
  have before := NativeDiskCone.darts R C.geometry plain (large C)
  rw [C.outer_count] at before
  simp only [Column,Nat.card_fin,Fintype.card_eq_nat_card] at before
  omega

theorem preserved {u v : V} (edge : (rotationPrimalGraph R).Adj u v) :
    (rotationPrimalGraph (child C plain)).Adj (old C plain u) (old C plain v) := by
  have before : (rotationPrimalGraph (T)).Adj
      (NativeDiskCone.old R u) (NativeDiskCone.old R v) := by
    rw [EulerianSimpleColouring.primal]
    exact (NativeDiskCone.old_adj R u v).mpr edge
  apply HexagonTriangleFilling.retained (T) d geo sixfold simpAt
    (NativeDiskCone.old_ne_apex R u) (NativeDiskCone.old_ne_apex R v)
  exact (P).preserved (NativeDiskCone.old_ne_apex R u) (NativeDiskCone.old_ne_apex R v) before

abbrev nextPort (i : Column) := FanHoleStar.neighbour (T) d i

theorem indexed (i : Column) : ∃ j, nextPort C plain i = port C j := by
  have a := FanHoleStar.neighbour_adjacent (T) d i
  rw [EulerianSimpleColouring.primal] at a
  change (H).Adj (NativeDiskCone.apex R) (nextPort C plain i) at a
  rcases NativeDiskCone.exhaustive R (nextPort C plain i) with ⟨v,e⟩|bad
  · rw [← e,NativeDiskCone.apex_adj] at a
    obtain ⟨j,rfl⟩ := (C.boundary_iff v).mp a
    exact ⟨j,e.symm⟩
  · exact (a.ne bad.symm).elim

theorem consecutive (i : Column) :
    (H).Adj (nextPort C plain i) (nextPort C plain (i-1)) := by
  rw [← EulerianSimpleColouring.primal (H) (r)]
  exact ⟨FanHoleStar.rim (T) d i,(T).vert_rho _,FanHoleStar.back_source
    (T) d geo sixfold (Or.inr rfl) i⟩

theorem aligned (alt : Alternates C) :
    ∀ j : Column, j.val % 2 = 0 →
    ∃ i : Column, i.val % 2 = 1 ∧ nextPort C plain i = port C j := by
  choose ix h using indexed C plain
  have inj : Function.Injective ix := by
    intro i j e
    exact fan_boundary (T) d geo (Or.inr rfl) sixfold simpAt
      ((h i).trans ((congrArg (port C) e).trans (h j).symm))
  have start : ix 0 = 1 := port_injective C (h 0).symm
  have diff (i : Column) : (ix i).val % 2 ≠ (ix (i-1)).val % 2 := by
    have e := consecutive C plain i
    rw [h,h] at e
    exact alt _ _ ((NativeDiskCone.old_adj R _ _).mp e)
  intro j hj
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  refine ⟨i,?_,h i⟩
  have step (k : ℕ) (hk : k < 6) : (ix ⟨k,hk⟩).val % 2 = (k+1)%2 := by
    induction k with
    | zero => change (ix 0).val % 2 = _; rw [start]; decide
    | succ k ih =>
      have ne := diff ⟨k+1,hk⟩
      have sub : (⟨k+1,hk⟩ : Column) - 1 = ⟨k,by omega⟩ := by
        apply Fin.ext
        simp only [Fin.sub_def]
        change (6-1+(k+1))%6 = k
        omega
      rw [sub,ih (by omega)] at ne
      omega
  have w := step i.val i.isLt
  rw [Fin.eta,hj] at w
  omega

theorem link (alt : Alternates C) (i j : Column)
    (hi : i.val % 2 = 0) (hj : j.val % 2 = 0) (ne : i ≠ j) :
    (rotationPrimalGraph (child C plain)).Adj
      (old C plain (C.port i)) (old C plain (C.port j)) := by
  obtain ⟨a,ha,ea⟩ := aligned C plain alt i hi
  obtain ⟨b,hb,eb⟩ := aligned C plain alt j hj
  have neq : a ≠ b := by
    rintro rfl
    exact ne (port_injective C (ea.symm.trans eb))
  have ed := HexagonTriangleFilling.central (T) d geo sixfold simpAt ha hb neq
  change (rotationPrimalGraph (child C plain)).Adj
    (HexagonTriangleFilling.image (T) d geo sixfold simpAt (nextPort C plain a))
    (HexagonTriangleFilling.image (T) d geo sixfold simpAt (nextPort C plain b)) at ed
  rw [ea,eb] at ed
  exact ed

theorem adjacent (i : Column) :
    (rotationPrimalGraph R).Adj (C.port i) (C.port (step i)) := by
  rw [← C.source_seam i,← C.target_seam i]
  exact ⟨_,rfl,rfl⟩

end
end FourColor.SixRing.Disk
