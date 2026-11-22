import MettapediaFourColor.FiveCycleFanAdjacency
import MettapediaFourColor.FiveCycleFanDegree
import MettapediaFourColor.NativeLowDegreeOddBudget
import MettapediaFourColor.NativeThreeStarRebase

/-!
# Admission of an actual pentagonal fan from its ordered port degrees

Interior degrees are unchanged, so upper bounds and the low fringe can
be checked at the five ports. A fan with two high vertices may use a
common boundary ear and rebase at the fan root. All degrees and edges
used in admission refer to the actual spherical filling.
-/
namespace FourColor.FiveCycleFanAdmission

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

abbrev port (root i : Fin 5) :=
  FiveCycleFanFillings.old rotation sphere C side cut root
    (FiveCycleNativePorts.port rotation C side cut i)

local notation "T" i => FiveCycleFanFillings.map rotation sphere C side cut i
local notation "p" => port rotation sphere C side cut
local notation "s" => FiveCycleNativePorts.port rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut

local instance (i : Fin 5) :
    DecidableEq (FiveCycleFanFillings.Vertex rotation sphere C side cut i) :=
  Subtype.instDecidableEq
local instance (i : Fin 5) : DecidableEq (FiveCycleFanFillings.Edge rotation sphere C side cut i) :=
  Subtype.instDecidableEq
local instance : Fintype (NativeDiskCone.Vertex (FiveCycleNativeDisk.raw rotation C side cut)) :=
  FinsetCoe.fintype _

def portEdge (root i j : Fin 5) : Prop :=
  i ≠ j ∧ ((cycleGraph 5).Adj i j ∨ i = root ∨ j = root)

instance (root i j : Fin 5) : Decidable (portEdge root i j) := by
  unfold portEdge
  infer_instance

theorem port_injective (root : Fin 5) : Function.Injective (p root) :=
  (FiveCycleFanFillings.old_injective rotation sphere C side cut root).comp
    (FiveCycleNativePorts.port_injective rotation C side cut)

theorem adjacency (root i j : Fin 5) :
    (rotationPrimalGraph (T root)).Adj (p root i) (p root j) ↔ portEdge root i j := by
  rw [port,port,FiveCycleFanAdjacency.adjacency,
    FiveCycleNativePorts.adjacency rotation sphere C side cut]
  have injective := FiveCycleNativePorts.port_injective rotation C side cut
  have portEq (a b : Fin 5) : s a = s b ↔ a = b :=
    ⟨fun same => injective same,congrArg s⟩
  simp only [ne_eq,portEq,portEdge]
  constructor
  · rintro ⟨different,edge | ⟨same,_⟩ | ⟨same,_⟩⟩
    · exact ⟨different,Or.inl edge⟩
    · exact ⟨different,Or.inr (Or.inl same)⟩
    · exact ⟨different,Or.inr (Or.inr same)⟩
  · rintro ⟨different,edge | same | same⟩
    · exact ⟨different,Or.inl edge⟩
    · exact ⟨different,Or.inr (Or.inl ⟨same,j,rfl⟩)⟩
    · exact ⟨different,Or.inr (Or.inr ⟨same,i,rfl⟩)⟩

theorem port_or_interior (root : Fin 5)
    (v : FiveCycleFanFillings.Vertex rotation sphere C side cut root) :
    (∃ i, p root i = v) ∨ ∃ w : NativeFaceSideRotation.Vertex rotation.toRotationSystem side,
      w.val ∉ InducedFiveCycleShores.vertices C ∧
      degree (T root) v = G.degree w.val := by
  obtain ⟨w,rfl⟩ := FiveCycleFanFillings.old_surjective rotation sphere C side cut root v
  by_cases boundary : w.val ∈ InducedFiveCycleShores.vertices C
  · obtain ⟨i,_,equal⟩ := Finset.mem_image.mp boundary
    exact Or.inl ⟨i,congrArg (FiveCycleFanFillings.old rotation sphere C side cut root)
      (show s i = w from Subtype.ext equal)⟩
  · exact Or.inr ⟨w,boundary,FiveCycleFanDegree.interior rotation sphere C side cut root w boundary⟩

def fanDegree (caps : Fin 5 → ℕ) (root i : Fin 5) : ℕ :=
  caps i + (if i = root then 1 else 0) -
    ((if i = root + 1 then 1 else 0) + (if i = root - 1 then 1 else 0))

theorem degree_eq (caps : Fin 5 → ℕ)
    (counts : ∀ i, (H).degree (FiveCycleNativeCone.port rotation C side cut i) = caps i)
    (root i : Fin 5) : degree (T root) (p root i) = fanDegree caps root i := by
  have actual := FiveCycleFanDegree.at_port rotation sphere C side cut root i
  rw [counts i] at actual
  change degree (T root) (p root i) + _ + _ + _ = _ at actual
  unfold fanDegree
  split_ifs at actual ⊢ <;> omega

/-- Degree guards for entry into the native induction with a marked port. -/
def Regular (caps : Fin 5 → ℕ) (root marker low : Fin 5) : Prop :=
  fanDegree caps root marker ≤ 8 ∧ portEdge root marker low ∧ fanDegree caps root low ≤ 4 ∧
    (∀ j, j ≠ marker → fanDegree caps root j ≤ 6) ∧
    ∀ j, j ≠ marker → ¬ portEdge root marker j → 5 ≤ fanDegree caps root j

/-- A common ear can lower every high port while a distinct low port survives. -/
def CommonEar (caps : Fin 5 → ℕ) (root ear low : Fin 5) : Prop :=
  fanDegree caps root ear = 3 ∧ portEdge root ear root ∧ portEdge root root low ∧
    low ≠ ear ∧ fanDegree caps root low ≤ 4 ∧
    ∀ j, fanDegree caps root j ≤ (6 + if portEdge root ear j then 1 else 0) ∧
      (portEdge root ear j → 4 ≤ fanDegree caps root j)

instance (caps : Fin 5 → ℕ) (root marker low : Fin 5) :
    Decidable (Regular caps root marker low) := by
  unfold Regular
  infer_instance
instance (caps : Fin 5 → ℕ) (root ear low : Fin 5) :
    Decidable (CommonEar caps root ear low) := by
  unfold CommonEar
  infer_instance

variable (caps : Fin 5 → ℕ)
  (counts : ∀ i, (FiveCycleNativeCone.graph rotation C side cut).degree
    (FiveCycleNativeCone.port rotation C side cut i) = caps i)
  (lower : ∀ v, 5 ≤ G.degree v) (upper : ∀ v, v ≠ C 0 → G.degree v ≤ 6)
  {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (parent : RotationSystem.{0, 0, 0} W F) (smaller : NativeTwoSeamContinuation.Smaller parent)

include counts lower upper smaller in
theorem regular_colourable (root marker low : Fin 5) (guards : Regular caps root marker low)
    (strict : Nat.card (T root).D < Nat.card parent.D) :
    (rotationPrimalGraph (T root)).Colorable 4 := by
  obtain ⟨coreUpper,near,small,portUpper,portRemote⟩ := guards
  have higher (v) (away : v ≠ p root marker) : degree (T root) v ≤ 6 := by
    rcases port_or_interior rotation sphere C side cut root v with ⟨j,rfl⟩ | ⟨w,inside,read⟩
    · rw [degree_eq rotation sphere C side cut caps counts]
      exact portUpper j (fun same => away (congrArg (p root) same))
    · rw [read]
      exact upper w.val (fun same => inside (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,same.symm⟩))
  have remote (v) (away : v ≠ p root marker)
      (far : ¬ (rotationPrimalGraph (T root)).Adj (p root marker) v) : 5 ≤ degree (T root) v := by
    rcases port_or_interior rotation sphere C side cut root v with ⟨j,rfl⟩ | ⟨w,_inside,read⟩
    · rw [degree_eq rotation sphere C side cut caps counts]
      exact portRemote j (fun same => away (congrArg (p root) same))
        (fun edge => far ((adjacency rotation sphere C side cut root marker j).mpr edge))
    · rw [read]
      exact lower w.val
  have geometry := FiveCycleFanFillings.spherical rotation sphere C side cut root
  have lowDegree : degree (T root) (p root low) ≤ 4 := by
    rwa [degree_eq rotation sphere C side cut caps counts]
  have lowEdge := (adjacency rotation sphere C side cut root marker low).mpr near
  have bound := NativeLowDegreeOddBudget.one (T root) geometry (p root marker) (p root low)
    higher lowEdge.ne.symm lowDegree
  have coreDegree := degree_eq rotation sphere C side cut caps counts root marker
  exact smaller (T root) (p root marker) geometry
    (FiveCycleFanDegree.minimum rotation sphere C side cut lower root)
    higher remote (by omega) ⟨p root low,lowEdge,lowDegree⟩ strict

include counts lower upper smaller
set_option maxHeartbeats 800000 in
-- Substitution at a port compares vertices of the nested cone and fan maps.
theorem ear_colourable (root ear low : Fin 5) (guards : CommonEar caps root ear low)
    (strict : Nat.card (T root).D < Nat.card parent.D) :
    (rotationPrimalGraph (T root)).Colorable 4 := by
  obtain ⟨earDegree,earRoot,rootLow,lowKept,lowDegree,portBounds⟩ := guards
  have three : degree (T root) (p root ear) = 3 :=
    (degree_eq rotation sphere C side cut caps counts root ear).trans earDegree
  have geometry := FiveCycleFanFillings.spherical rotation sphere C side cut root
  apply NativeThreeStarRebase.colourable_at (T root) (p root ear) (p root root) geometry three
    ((adjacency rotation sphere C side cut root ear root).mpr earRoot)
    (FiveCycleFanDegree.minimum rotation sphere C side cut lower root) _ _ _ _ _
    parent strict.le smaller
  · intro v edge
    rcases port_or_interior rotation sphere C side cut root v with ⟨j,rfl⟩ | ⟨w,_inside,read⟩
    · rw [degree_eq rotation sphere C side cut caps counts]
      exact (portBounds j).2 ((adjacency rotation sphere C side cut root ear j).mp edge)
    · rw [read]
      exact (by decide : 4 ≤ 5).trans (lower w.val)
  · intro v
    rcases port_or_interior rotation sphere C side cut root v with ⟨j,rfl⟩ | ⟨w,inside,read⟩
    · rw [degree_eq rotation sphere C side cut caps counts]
      have bound := (portBounds j).1
      split_ifs at bound <;> omega
    · rw [read]
      exact (upper w.val (fun same =>
        inside (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,same.symm⟩))).trans (by decide)
  · intro v far
    rcases port_or_interior rotation sphere C side cut root v with ⟨j,rfl⟩ | ⟨w,inside,read⟩
    · rw [degree_eq rotation sphere C side cut caps counts]
      have noEdge := fun h => far ((adjacency rotation sphere C side cut root ear j).mpr h)
      simpa only [ite_eq_right noEdge,Nat.add_zero] using (portBounds j).1
    · rw [read]
      exact upper w.val (fun same => inside (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,same.symm⟩))
  · intro v different _ far
    rcases port_or_interior rotation sphere C side cut root v with ⟨j,rfl⟩ | ⟨w,_inside,read⟩
    · have separate : root ≠ j := fun same => different (congrArg (p root) same.symm)
      have edge := FiveCycleFanFillings.root_adjacent rotation sphere C side cut root j separate
      exact (far edge).elim
    · rw [read]
      exact lower w.val
  · exact ⟨p root low,(adjacency rotation sphere C side cut root root low).mpr rootLow,
      fun same => lowKept (port_injective rotation sphere C side cut root same),
      by rwa [degree_eq rotation sphere C side cut caps counts]⟩

end
end FourColor.FiveCycleFanAdmission
