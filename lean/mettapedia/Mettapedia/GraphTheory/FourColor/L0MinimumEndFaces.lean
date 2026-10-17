import Mettapedia.GraphTheory.FourColor.L0MinimumMarkedRegion
import Mettapedia.GraphTheory.FourColor.L0NativeEndFaces
import Mettapedia.GraphTheory.FourColor.RotationAlternatingFaceParity

/-! # The class minimum contains the original end pentagon

The marked red/blue component meets original ports zero and five only.
This is supplied by the actual marked switch and its proper completion,
not by choosing a boundary matching. Choosing end face two as the base
therefore puts end face five inside every such marked side. Native
endpoint lengths make that actual face a pentagon.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MinimumEndFaces

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open L0PhysicalCircuitCount L0MinimumMarkedRegion PortTangleKempeHistory NestedKempeRegionExchange
open L0SewnCircuitCount (source outside pathColors)
open L0ClosedCycleSourceLift (observedEdge)
open FullereneL0ColourContract FullereneL0Geometry OpenTangleInteriorFaces L0ShoreBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

def sector (p : Fin 6) : OrbitFace (source O) :=
  dartOrbitFace (source O) (composeDartEquiv (.inl (.inr p)))

private theorem path_partial : ∀ after x,
    (oldField (fieldWord (!after)) pathColors).color x =
      (oldField (fieldWord after) pathColors).color x ∨
    (oldField (fieldWord (!after)) pathColors).color x =
      Equiv.swap red blue ((oldField (fieldWord after) pathColors).color x) := by
  decide +kernel

private theorem quiet_reading : ∀ after (p : Fin 6), p≠0 → p≠5 →
    fieldWord (!after) p=fieldWord after p := by decide +kernel

variable (initial : Coloring (outside O)) (base : OrbitFace (source O))
  (sphere : BridgelessSphericalCubicMapData (source O))
  (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
    IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
      (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
  (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))

include sphere noncrossing trapped in
/-- A changed original port forces its entire original source component
to change. The other four port readings stay fixed, so none belongs to it. -/
theorem other_ports_unmarked (w : Witness O initial base) (p : Fin 6)
    (zero : p≠0) (five : p≠5) :
    observedEdge O (.inr p) ∉ w.full.kempeComponentSet red blue w.component := by
  obtain ⟨next,fieldNext,afterNext,_⟩ :=
    marked_partner O initial base sphere noncrossing trapped w
  have partialSwap : ∀ e, next.full e=w.full e ∨
      next.full e=Equiv.swap red blue (w.full e) := by
    apply RotationPartialSwapParity.partialSwap_of_readings _
      (L0ClosedComponentSupply.source_edge_surjective O) w.full next.full _ _ red blue w.read next.read
    apply RotationPartialSwapParity.sum_partialSwap
    · intro d
      rw [fieldNext]
      exact L0ClosedComponentSupply.source_switch_pointwise O
        (L0AffectedClosedComponent.exteriorCubic O sphere) w.field w.proper d
    · intro d
      rw [afterNext]
      exact path_partial w.after d
  have changed : next.full (observedEdge O (.inr 0))≠w.full (observedEdge O (.inr 0)) := by
    rw [next.read (.inl (.inr 0)),w.read (.inl (.inr 0))]
    change word next.field 0≠word w.field 0
    rw [next.shape,w.shape,afterNext]
    cases w.after <;> decide +kernel
  have quiet : next.full (observedEdge O (.inr p))=w.full (observedEdge O (.inr p)) := by
    rw [next.read (.inl (.inr p)),w.read (.inl (.inr p))]
    change word next.field p=word w.field p
    rw [next.shape,w.shape,afterNext]
    exact quiet_reading w.after p zero five
  have entire := w.full.component_changed_of_pointwise_swap next.full red blue
    partialSwap changed w.rootIn.1
  intro member
  exact entire ⟨member.1,member.2.trans w.rootIn.2.symm⟩ quiet

omit initial base sphere noncrossing trapped in
theorem reverse_sector
    (code : L0ShoreBoundary.shoreReturn O (Equiv.refl (Fin 6))=cycle⁻¹) (p : Fin 6) :
    dartOrbitFace (source O) ((source O).alpha (composeDartEquiv (.inl (.inr p))))=
      sector O (p-1) := by
  have localStep : (chart tree cycle⁻¹) (.inr (.inr p))=.inl (p-1) := by
    fin_cases p <;> rfl
  have localCycle : (chart tree cycle⁻¹).SameCycle (.inl (p-1)) (.inr (.inr p)) := by
    have step := Mettapedia.GraphTheory.EquivPermSameCycle.step_right
      (chart tree cycle⁻¹) (.inr (.inr p))
    rw [localStep] at step
    exact step.symm
  have actual := (right_sameCycle O tree (Equiv.refl (Fin 6)) (p-1) (.inr p)).mpr (by
    change (chart tree (L0ShoreBoundary.shoreReturn O (Equiv.refl (Fin 6)))).SameCycle _ _
    rw [code]
    exact localCycle)
  exact (Quotient.sound actual).symm

omit base in
include sphere noncrossing trapped in
/-- All six observations refer to actual quotient faces. With end face
two excluded, the entire original boundary meets the marked side only at
end face five. No selected end face or small marked region is assumed. -/
theorem boundary_face_membership
    (code : L0ShoreBoundary.shoreReturn O (Equiv.refl (Fin 6))=cycle⁻¹)
    (w : Witness O initial (sector O 2)) :
    ∀ p : Fin 6, sector O p∈w.faces ↔ p=5 := by
  have quiet (p : Fin 6) (zero : p≠0) (five : p≠5) :
      sector O p∈w.faces ↔ sector O (p-1)∈w.faces := by
    have absent := other_ports_unmarked O initial (sector O 2) sphere noncrossing trapped w p zero five
    have boundary := w.boundary (composeDartEquiv (.inl (.inr p)))
    change _ ↔ Separates (source O) w.faces _ at boundary
    unfold Separates at boundary
    rw [reverse_sector O code p] at boundary
    change _ ↔ (sector O p∈w.faces ∧ sector O (p-1)∉w.faces) ∨
      (sector O p∉w.faces ∧ sector O (p-1)∈w.faces) at boundary
    tauto
  have no2 := w.baseOutside
  have no1 : sector O 1∉w.faces := fun h => no2 ((quiet 2 (by decide) (by decide)).mpr h)
  have no0 : sector O 0∉w.faces := fun h => no1 ((quiet 1 (by decide) (by decide)).mpr h)
  have no3 : sector O 3∉w.faces := fun h => no2 ((quiet 3 (by decide) (by decide)).mp h)
  have no4 : sector O 4∉w.faces := fun h => no3 ((quiet 4 (by decide) (by decide)).mp h)
  have root := (w.boundary (composeDartEquiv (.inl (.inr 0)))).mp w.rootIn
  unfold Separates at root
  rw [reverse_sector O code 0] at root
  have in5 : sector O 5∈w.faces := by
    change (sector O 0∈w.faces ∧ sector O 5∉w.faces) ∨
      (sector O 0∉w.faces ∧ sector O 5∈w.faces) at root
    tauto
  intro p
  fin_cases p <;> simp_all

omit base in
include sphere noncrossing trapped in
/-- Permanent avoidance and independently admitted native endpoints supply
a whole-class minimum containing the actual first end pentagon. Neither
membership of that face nor a bound on the minimum's size is an input. -/
theorem trapped_class_supplies_end_pentagon_minimum
    (injective : Function.Injective (source O).endpoints)
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, 5≤((source O).faceOrbit d).card)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card≤6) :
    ∃ w : Witness O initial (sector O 2),
      (∀ next : Witness O initial (sector O 2), w.faces.card≤next.faces.card) ∧
      (∀ p : Fin 6, sector O p∈w.faces ↔ p=5) ∧
      (orbitFaceDarts (source O) (sector O 5)).card=5 := by
  have code := (L0NativeShoreGeometry.connected_and_cyclic O (Equiv.refl (Fin 6))
    three sphere oldFaces newFaces).2
  obtain ⟨w,minimal⟩ := trapped_class_supplies_minimum O initial (sector O 2)
    injective sphere two proper noncrossing trapped
  refine ⟨w,minimal,boundary_face_membership O initial sphere noncrossing trapped code w,?_⟩
  rw [sector,orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  exact (L0NativeEndFaces.end_face_sizes O (Equiv.refl (Fin 6)) code oldFaces newFaces
    5 (Or.inr rfl)).1

omit base in
include sphere noncrossing trapped in
/-- The actual class minimum contains two distinct pentagons. The second
is supplied by parity in this very facial side, not chosen elsewhere in
the fullerene or imported from another colouring. -/
theorem trapped_class_supplies_two_pentagon_minimum
    (injective : Function.Injective (source O).endpoints)
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card≤6) :
    ∃ w : Witness O initial (sector O 2),
      (∀ next : Witness O initial (sector O 2), w.faces.card≤next.faces.card) ∧
      (∀ p : Fin 6, sector O p∈w.faces ↔ p=5) ∧
      (orbitFaceDarts (source O) (sector O 5)).card=5 ∧
      Even (w.faces.filter fun f => (orbitFaceDarts (source O) f).card=5).card ∧
      ∃ other∈w.faces, other≠sector O 5 ∧ (orbitFaceDarts (source O) other).card=5 := by
  have lower (d) : 5≤((source O).faceOrbit d).card := by rcases oldFaces d with h|h <;> omega
  obtain ⟨w,minimal,membership,pentagon⟩ := trapped_class_supplies_end_pentagon_minimum O
    initial sphere noncrossing trapped injective two proper three lower newFaces
  have lengths (f : OrbitFace (source O)) (_ : f∈w.faces) :
      (orbitFaceDarts (source O) f).card=5 ∨ (orbitFaceDarts (source O) f).card=6 := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (source O) f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact oldFaces d
  have active (d) (cut : Separates (source O) w.faces d) :
      w.full ((source O).edgeOf d)=red ∨ w.full ((source O).edgeOf d)=blue :=
    w.full.mem_bicoloredSet_of_mem_kempeComponentSet ((w.boundary d).mpr cut)
  exact ⟨w,minimal,membership,pentagon,
    RotationAlternatingFaceParity.even_pentagons (source O) sphere.spherical.cubic w.full w.faces lengths active,
    RotationAlternatingFaceParity.another_pentagon (source O) sphere.spherical.cubic w.full w.faces lengths active
      (sector O 5) ((membership 5).mpr rfl) pentagon⟩

/-- Connectivity of a literal two-face side supplies an oriented shared
dart with the requested two actual face readings. -/
theorem shared_dart_of_two_faces (w : Witness O initial base)
    (f g : OrbitFace (source O)) (insideF : f∈w.faces) (insideG : g∈w.faces)
    (different : f≠g) (small : w.faces.card=2) :
    ∃ root : (source O).D,
      dartOrbitFace (source O) root=f ∧
      dartOrbitFace (source O) ((source O).alpha root)=g ∧
      w.faces={dartOrbitFace (source O) ((source O).rho root),dartOrbitFace (source O) root} := by
  classical
  have subset : ({f,g} : Finset _)⊆w.faces := by
    intro h hh
    rcases Finset.mem_insert.mp hh with same|same
    · exact same ▸ insideF
    · exact (Finset.mem_singleton.mp same) ▸ insideG
  have pairCard : ({f,g} : Finset _).card=2 := by simp [different]
  have pairEquals : ({f,g} : Finset _)=w.faces :=
    Finset.eq_of_subset_of_card_le subset (by rw [small,pairCard])
  have adjacent : (RotationFaceDual.graph (source O)).Adj f g := by
    obtain ⟨walk⟩ := w.inside ⟨f,insideF⟩ ⟨g,insideG⟩
    cases walk with
    | nil => exact (different rfl).elim
    | @cons _ middle _ adjacent _ =>
      change (RotationFaceDual.graph (source O)).Adj f middle.val at adjacent
      have member : middle.val∈w.faces := middle.property
      have cases : middle.val=f ∨ middle.val=g := by
        simpa only [← pairEquals,Finset.mem_insert,Finset.mem_singleton] using member
      rcases cases with same|same
      · exact (adjacent.ne same.symm).elim
      · simpa only [same] using adjacent
  obtain ⟨root,left,right⟩ := RotationFaceDual.dart_of_adj (source O) adjacent
  have rotated : dartOrbitFace (source O) ((source O).rho root)=g :=
    (GoertzelV24FaceDualConnectedness.dartOrbitFace_alpha_eq_dartOrbitFace_rho (source O) root).symm.trans right
  refine ⟨root,left,right,?_⟩
  rw [rotated,left,Finset.pair_comm]
  exact pairEquals.symm

/-- A connected two-face marked side is an actual adjacent pentagon pair.
The shared dart and both facial lengths are reconstructed from its faces. -/
theorem pair_root_of_two_faces (w : Witness O initial base)
    (f g : OrbitFace (source O)) (insideF : f∈w.faces) (insideG : g∈w.faces)
    (different : f≠g) (small : w.faces.card=2)
    (fiveF : (orbitFaceDarts (source O) f).card=5)
    (fiveG : (orbitFaceDarts (source O) g).card=5) :
    ∃ root : (source O).D,
      w.faces={dartOrbitFace (source O) ((source O).rho root),dartOrbitFace (source O) root} ∧
      ((source O).faceOrbit ((source O).rho root)).card=5 ∧
      ((source O).faceOrbit root).card=5 := by
  obtain ⟨root,left,right,pair⟩ := shared_dart_of_two_faces O initial base w
    f g insideF insideG different small
  have rotated : dartOrbitFace (source O) ((source O).rho root)=g :=
    (GoertzelV24FaceDualConnectedness.dartOrbitFace_alpha_eq_dartOrbitFace_rho (source O) root).symm.trans right
  refine ⟨root,pair,?_,?_⟩
  · rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,rotated]
    exact fiveG
  · rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,left]
    exact fiveF

omit base in
include sphere noncrossing trapped in
/-- Native permanent avoidance supplies an actual adjacent marked pair,
or a minimum with at least three faces and two distinct pentagons. The
larger alternative is an explicit unresolved geometric branch. -/
theorem trapped_class_supplies_pair_or_larger_minimum
    (injective : Function.Injective (source O).endpoints)
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card≤6) :
    ∃ w : Witness O initial (sector O 2),
      (∀ next : Witness O initial (sector O 2), w.faces.card≤next.faces.card) ∧
      (∀ p : Fin 6, sector O p∈w.faces ↔ p=5) ∧
      (∃ other∈w.faces, other≠sector O 5 ∧ (orbitFaceDarts (source O) other).card=5) ∧
      ((∃ root : (source O).D,
          w.faces={dartOrbitFace (source O) ((source O).rho root),dartOrbitFace (source O) root} ∧
          ((source O).faceOrbit ((source O).rho root)).card=5 ∧
          ((source O).faceOrbit root).card=5) ∨ 3≤w.faces.card) := by
  classical
  obtain ⟨w,minimal,membership,pentagon,_,otherWitness⟩ :=
    trapped_class_supplies_two_pentagon_minimum O initial sphere noncrossing trapped
      injective two proper three oldFaces newFaces
  refine ⟨w,minimal,membership,otherWitness,?_⟩
  by_cases large : 3≤w.faces.card
  · exact .inr large
  · obtain ⟨other,insideOther,different,fiveOther⟩ := otherWitness
    have insideEnd := (membership 5).mpr rfl
    have subset : ({sector O 5,other} : Finset _)⊆w.faces := by
      intro f member
      rcases Finset.mem_insert.mp member with same|same
      · exact same ▸ insideEnd
      · exact (Finset.mem_singleton.mp same) ▸ insideOther
    have lower := Finset.card_le_card subset
    have pairCard : ({sector O 5,other} : Finset _).card=2 := by simp [different.symm]
    rw [pairCard] at lower
    exact .inl (pair_root_of_two_faces O initial (sector O 2) w (sector O 5) other
      insideEnd insideOther different.symm (by omega) pentagon fiveOther)

end
end Mettapedia.GraphTheory.FourColor.L0MinimumEndFaces
