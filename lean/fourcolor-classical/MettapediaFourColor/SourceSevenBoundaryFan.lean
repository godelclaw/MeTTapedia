import MettapediaFourColor.SourceEarAbsorption
import MettapediaFourColor.WheelNeighborhood

/-!
# Six original-source odd neighbours supply a consecutive native fan

An exact degree-seven spherical quotient with five/six exterior degrees
has thirteen odd exterior vertices. The original-source boundary theorem
therefore either colours that source or forces six odd core neighbours.
They are actual degree-five vertices in the cyclic native star, and four
of them are consecutive. Distinct outer hats and admissibility of the
fan quotient remain separate geometric obligations.
-/
namespace FourColor.SourceSevenBoundaryFan

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

theorem cyclic_four (good : Fin 7 → Prop) [DecidablePred good]
    (many : 6 ≤ (Finset.univ.filter good).card) :
    ∃ start : Fin 7, ∀ i : Fin 4, good (start + (i.val : Fin 7)) := by
  classical
  by_cases all : ∀ i, good i
  · exact ⟨0,fun i => all _⟩
  obtain ⟨bad,notGood⟩ := not_forall.mp all
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 7))) good
  have few : (Finset.univ.filter (fun i => ¬ good i)).card ≤ 1 := by
    have total : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega
  have only (j : Fin 7) (different : j ≠ bad) : good j := by
    by_contra absent
    have same := Finset.card_le_one.mp few j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent⟩)
      bad
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,notGood⟩)
    exact different same
  refine ⟨bad+1,fun i => only _ ?_⟩
  intro same
  have zero : (1 : Fin 7) + (i.val : Fin 7) = 0 := by
    apply add_left_cancel (a := bad)
    simpa only [← add_assoc,add_zero] using same
  exact (by decide +kernel : ∀ i : Fin 4, (1 : Fin 7) + (i.val : Fin 7) ≠ 0) i zero

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (simple : NativeSimpleCore.Simple R)
  (seven : degree R core = 7)
  (degrees : ∀ v, v ≠ core → degree R v = 5 ∨ degree R v = 6)

include geometry seven degrees in
theorem odd_thirteen : (NativeCoreParity.oddOutside R core).card = 13 := by
  have noThrees : NativeThreeFringeSupply.threes R core = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    rcases degrees v away with five | six <;> omega
  have account := NativeThreeFringeSupply.curvature_balance R core geometry
    (fun v away => Or.inr (degrees v away))
  rw [noThrees,Finset.card_empty,seven] at account
  omega

include geometry simple seven degrees in
theorem actual_star
    (many : 6 ≤ (SourceParityLocalization.boundaryOdd R core).card) :
    ∃ d : (rotationPrimalGraph R).Dart, d.fst = core ∧
      ∃ start : Fin 7, ∀ i : Fin 4,
        degree R (WheelNeighborhood.neighbor (NativeSimpleRealization.data R simple) d
          (start + (i.val : Fin 7))) = 5 := by
  let H := rotationPrimalGraph R
  let data := NativeSimpleRealization.data R simple
  have coreDegree : H.degree core = 7 :=
    ((rotationPrimalGraph R).degree_instance_independent core _ _).trans
      ((NativeSimpleRealization.degree R simple core).trans seven)
  have positive : (H.neighborFinset core).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < H.degree core
    omega
  obtain ⟨w,edge⟩ := positive
  let d : H.Dart := ⟨(core,w),(H.mem_neighborFinset core w).mp edge⟩
  have atCore : d.fst = core := rfl
  let neighbour : Fin 7 → V := WheelNeighborhood.neighbor data d
  have adjacent (i : Fin 7) : H.Adj core (neighbour i) := WheelNeighborhood.adjacent data d i
  have injective : Function.Injective neighbour :=
    WheelNeighborhood.neighbor_injective data d
      (NativeSimpleRealization.cyclic R simple geometry) coreDegree (by decide)
  let good (i : Fin 7) : Prop := degree R (neighbour i) = 5
  have exactBoundary : (Finset.univ.filter good).image neighbour =
      SourceParityLocalization.boundaryOdd R core := by
    ext v
    constructor
    · rintro member
      obtain ⟨i,inside,rfl⟩ := Finset.mem_image.mp member
      have five := (Finset.mem_filter.mp inside).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(adjacent i).ne.symm,
        adjacent i,by rw [show degree R (neighbour i) = 5 from five]; decide⟩
    · intro member
      obtain ⟨away,near,odd⟩ := (Finset.mem_filter.mp member).2
      have five : degree R v = 5 := by
        rcases degrees v away with five | six
        · exact five
        · rw [six] at odd
          exact (by decide : ¬ Odd 6) odd |>.elim
      obtain ⟨i,same⟩ := WheelNeighborhood.covers data d
        (NativeSimpleRealization.cyclic R simple geometry) coreDegree near
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by
          change degree R (WheelNeighborhood.neighbor data d i) = 5
          rwa [same]⟩,same⟩
  have count : 6 ≤ (Finset.univ.filter good).card := by
    rw [← exactBoundary,Finset.card_image_of_injective _ injective] at many
    exact many
  obtain ⟨start,consecutive⟩ := cyclic_four good count
  exact ⟨d,atCore,start,consecutive⟩

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (q : X → V) (onto : Function.Surjective q)
  (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {v // q v = core})
  (opposite : 7 ≤ Nat.card {v // q v ≠ core})

include sphere originalDegrees geometry simple seven degrees onto observed single fibres
  large opposite in
theorem supplied : G.Colorable 4 ∨
    ∃ d : (rotationPrimalGraph R).Dart, d.fst = core ∧
      ∃ start : Fin 7, ∀ i : Fin 4,
        degree R (WheelNeighborhood.neighbor (NativeSimpleRealization.data R simple) d
          (start + (i.val : Fin 7))) = 5 := by
  rcases SourceBoundaryColouring.colourable_or_bound rotation sphere originalDegrees
      R core geometry simple q onto observed single fibres large opposite with solved | bound
  · exact Or.inl solved
  · apply Or.inr
    apply actual_star R core geometry simple seven degrees
    have full := odd_thirteen R core geometry seven degrees
    omega

end
end FourColor.SourceSevenBoundaryFan
