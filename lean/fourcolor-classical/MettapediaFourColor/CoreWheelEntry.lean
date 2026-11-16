import MettapediaFourColor.CoreQuotientDegreeDrop
import MettapediaFourColor.GeometricMatchedWheel

/-!
# An actual all-six wheel supplies a low fringe in its simple quotient

The free neighbour at position four of each petal meets the petal and
the two actual hats at positions three and five. These three distinct
neighbours enter the same core fibre. Thus the free vertex loses at least
two neighbours in the exact simple quotient, independently of any remote
curvature threshold. Native normalization of quotient digons is separate.
-/
namespace FourColor.CoreWheelEntry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include profile in
theorem empty_profile (i : Index n) :
    G.degree (GeometricWheelIndependentHats.petal rotation d i) =
      if i ∈ (∅ : Finset (Index n)) ∨ i - 1 ∈ (∅ : Finset (Index n)) then 5 else 6 := by
  simpa only [Finset.notMem_empty, or_self, ite_false] using profile i

def occurrence (even : Even (n + 5)) : MatchedWheelOccurrence.Data G :=
  GeometricMatchedWheel.occurrence rotation geometry d degree ∅
    (empty_profile rotation d profile) even (by simp)

abbrev point := EvenWheelAttachmentReading.point rotation d geometry.cyclic degree
  geometry.triangular

abbrev hat := EvenWheelAttachmentReading.hat rotation d geometry.cyclic degree
  geometry.triangular ∅ (empty_profile rotation d profile)

omit [DecidableEq V] [DecidableRel G.Adj] in
include profile in
theorem consecutive (i : Index n) (k : ℕ) (bound : k + 1 < 6) :
    G.Adj (point rotation geometry d degree i k)
      (point rotation geometry d degree i (k + 1)) := by
  let base := EvenWheelBoundaryReading.base rotation d geometry.cyclic degree
    geometry.triangular i
  have six : G.degree base.fst = 6 := profile i
  have corner := WheelNeighborhood.corner rotation base geometry.cyclic six
    (show 0 < 6 by omega) ⟨k,by omega⟩
  have edge := (Corner.rotate rotation geometry.triangular corner).1
  simpa only [point, EvenWheelAttachmentReading.point, WheelNeighborhood.neighbor,
    WheelNeighborhood.next, Nat.mod_eq_of_lt bound] using edge

theorem free_value (even : Even (n + 5)) (i : Index n) :
    (occurrence rotation geometry d degree profile even).free i =
      point rotation geometry d degree i 4 := by
  change EvenWheelAttachmentReading.free rotation d geometry.cyclic degree
    geometry.triangular ∅ i = _
  simp only [EvenWheelAttachmentReading.free, Finset.notMem_empty, ite_false]

theorem hat_member (even : Even (n + 5)) (i : Index n) :
    hat rotation geometry d degree profile i ∈
      (occurrence rotation geometry d degree profile even).hats := by
  let h := hat rotation geometry d degree profile i
  have room := EvenWheelAttachmentReading.room rotation d ∅ (empty_profile rotation d profile)
  have nh : h ≠ d.fst :=
    WheelHatReading.hat_ne_hub rotation d geometry.cyclic degree geometry.triangular room i
  have np : ∀ j : Index n, h ≠ EvenWheelBoundaryReading.petal rotation d j :=
    WheelHatReading.hat_ne_petal rotation d geometry.cyclic degree geometry.triangular room
      geometry.triangle_facial i
  refine ⟨Sum.inl ⟨h,nh,np⟩,?_,rfl⟩
  exact ⟨⟨h,nh,np⟩,⟨i,by simp,rfl⟩,rfl⟩

theorem triple (even : Even (n + 5)) (i : Index n) :
    let P := occurrence rotation geometry d degree profile even
    ∃ a b c : V, G.Adj (P.free i) a ∧ G.Adj (P.free i) b ∧ G.Adj (P.free i) c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ P.cluster ∧ b ∈ P.cluster ∧ c ∈ P.cluster := by
  let P := occurrence rotation geometry d degree profile even
  let a := P.petal i
  let b := point rotation geometry d degree i 3
  let c := point rotation geometry d degree i 5
  have before : hat rotation geometry d degree profile (i - 1) = b :=
    EvenWheelAttachmentReading.before rotation d geometry.cyclic degree geometry.triangular
      ∅ (empty_profile rotation d profile) i
  have after : c = hat rotation geometry d degree profile i := by
    simpa only [profile i] using
      EvenWheelAttachmentReading.after rotation d geometry.cyclic degree geometry.triangular
        ∅ (empty_profile rotation d profile) i
  have ab : a ≠ b := (EvenWheelAttachmentReading.point_adj rotation d geometry.cyclic degree
    geometry.triangular i 3).ne
  have ac : a ≠ c := (EvenWheelAttachmentReading.point_adj rotation d geometry.cyclic degree
    geometry.triangular i 5).ne
  have bc : b ≠ c := by
    intro same
    have equal := EvenWheelAttachmentReading.point_injective rotation d geometry.cyclic degree
      geometry.triangular i (show 3 < G.degree _ by rw [profile]; omega)
      (show 5 < G.degree _ by rw [profile]; omega) same
    omega
  refine ⟨a,b,c,(P.free_adj i).symm,?_,?_,ab,ac,bc,P.petal_mem_cluster i,?_,?_⟩
  · rw [free_value]
    exact (consecutive rotation geometry d degree profile i 3 (by omega)).symm
  · rw [free_value]
    exact consecutive rotation geometry d degree profile i 4 (by omega)
  · rw [← before]
    exact P.hat_mem_cluster (hat_member rotation geometry d degree profile even (i - 1))
  · rw [after]
    exact P.hat_mem_cluster (hat_member rotation geometry d degree profile even i)

local instance (even : Even (n + 5)) :
    Fintype (CoreWheelRemote.Vertex (occurrence rotation geometry d degree profile even)) :=
  Fintype.ofFinite _
local instance (even : Even (n + 5)) :
    DecidableEq (CoreWheelRemote.Vertex (occurrence rotation geometry d degree profile even)) :=
  Classical.decEq _
local instance (even : Even (n + 5)) :
    DecidableRel (CoreWheelRemote.graph (occurrence rotation geometry d degree profile even)).Adj :=
  fun _ _ => Classical.propDecidable _

theorem degree_drop (even : Even (n + 5)) (i : Index n) :
    let P := occurrence rotation geometry d degree profile even
    (CoreWheelRemote.graph P).degree (CoreWheelRemote.quotient P (P.free i)) + 2 ≤
      G.degree (P.free i) := by
  let P := occurrence rotation geometry d degree profile even
  obtain ⟨a,b,c,ea,eb,ec,ab,ac,bc,ha,hb,hc⟩ :=
    triple rotation geometry d degree profile even i
  exact CoreQuotientDegreeDrop.three_neighbours G (CoreWheelRemote.quotient P) P.hub
    (CoreWheelRemote.graph P) rfl (CoreWheelRemote.single_core P)
    (JointWheelQuotient.quotient_free_ne_hub (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P) () i) ea eb ec ab ac bc
    ((JointWheelQuotient.quotient_eq_hub_iff _ _ () a).mpr ha)
    ((JointWheelQuotient.quotient_eq_hub_iff _ _ () b).mpr hb)
    ((JointWheelQuotient.quotient_eq_hub_iff _ _ () c).mpr hc)

theorem supplied_low (even : Even (n + 5))
    (upper : ∀ v, G.degree v ≤ 6) :
    let P := occurrence rotation geometry d degree profile even
    ∃ w, (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P P.hub) w ∧
      (CoreWheelRemote.graph P).degree w ≤ 4 := by
  let P := occurrence rotation geometry d degree profile even
  change ∃ w, (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P P.hub) w ∧
    (CoreWheelRemote.graph P).degree w ≤ 4
  refine ⟨CoreWheelRemote.quotient P (P.free 0),?_,?_⟩
  · have edge := map_adj_apply' (f := CoreWheelRemote.quotient P) (P.free_adj 0)
      (fun same => JointWheelQuotient.quotient_free_ne_hub (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) () 0 (same.symm.trans
          (JointWheelQuotient.quotient_petal _ _ () 0)))
    have same : CoreWheelRemote.quotient P (P.petal 0) = CoreWheelRemote.quotient P P.hub :=
      JointWheelQuotient.quotient_petal (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) () 0
    exact same ▸ edge
  · have drop := degree_drop rotation geometry d degree profile even 0
    change (CoreWheelRemote.graph P).degree (CoreWheelRemote.quotient P (P.free 0)) + 2 ≤
      G.degree (P.free 0) at drop
    have bound := upper (P.free 0)
    omega

end
end FourColor.CoreWheelEntry
