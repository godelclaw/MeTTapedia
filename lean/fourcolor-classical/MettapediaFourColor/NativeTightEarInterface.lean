import MettapediaFourColor.NativeTightEarPacking

/-!
# A tight ear interface either supplies a joint reduction or has distinct vertices

The interface retains every original core dart. Each occurrence is an ear
or one of the two actual connectors of an ear. Repeated connector labels
from different ears supply the shared-six continuation. Otherwise the
whole cyclic core interface is injective on original vertex labels.
-/
namespace FourColor.NativeTightEarInterface

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)

def connector (d : R.D) (right : Bool) : R.D := if right then R.rho d else R.rho.symm d

theorem connector_source (d : R.D) (member : d ∈ marked R core) (right : Bool) :
    R.vertOf (connector R d right) = core := by
  have source := (marked_data R core d member).1
  cases right
  · change R.vertOf (R.rho.symm d) = core
    have same := R.vert_rho (R.rho.symm d)
    rw [R.rho.apply_symm_apply] at same
    exact same.symm.trans source
  · exact (R.vert_rho d).trans source

include geometry in
theorem connector_edge (d : R.D) (right : Bool) :
    (rotationPrimalGraph R).Adj (target R d) (target R (connector R d right)) := by
  cases right
  · have edge := EulerianFourStar.consecutive_neighbour_edge R geometry (R.rho.symm d)
    simpa only [connector,target,Bool.false_eq_true,ite_false,R.rho.apply_symm_apply]
      using edge.symm
  · exact EulerianFourStar.consecutive_neighbour_edge R geometry d

include geometry isolated in
theorem connector_six (d : R.D) (member : d ∈ marked R core) (right : Bool) :
    degree R (target R (connector R d right)) = 6 := by
  obtain ⟨source,three⟩ := marked_data R core d member
  have away : target R d ≠ core := by
    have different := (R.no_self_loops d).symm
    rwa [source] at different
  have otherAway : target R (connector R d right) ≠ core := by
    have different := R.no_self_loops (connector R d right)
    exact fun same => different ((connector_source R core d member right).trans same.symm)
  exact isolated _ away three _ otherAway (connector_edge R geometry d right)

include geometry in
theorem connector_ne (d : R.D) (member : d ∈ marked R core)
    (s t : Bool) (different : s ≠ t) :
    target R (connector R d s) ≠ target R (connector R d t) := by
  have three : degree R (target R (R.rho (R.rho.symm d))) = 3 := by
    simpa only [R.rho.apply_symm_apply] using (marked_data R core d member).2
  have sides := NativeJointEarGeometry.ear_outer_distinct R geometry (R.rho.symm d) three
  have ne : target R (connector R d true) ≠ target R (connector R d false) := by
    simpa only [connector,ite_true,Bool.false_eq_true,ite_false,R.rho.apply_symm_apply] using sides
  cases s <;> cases t
  · exact (different rfl).elim
  · exact ne.symm
  · exact ne
  · exact (different rfl).elim

variable
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)

include geometry degrees remote isolated noPair tight in
theorem covered (x : R.D) (source : R.vertOf x = core) :
    x ∈ marked R core ∨ ∃ d ∈ marked R core, ∃ right : Bool, connector R d right = x := by
  have member : x ∈
      ((marked R core ∪ (marked R core).image R.rho) ∪
        ((marked R core).image R.rho).image R.rho) := by
    rw [NativeTightEarPacking.partition R core geometry degrees remote isolated noPair tight]
    simp [RotationSystem.dartsAt,source]
  rcases Finset.mem_union.mp member with left | right
  · rcases Finset.mem_union.mp left with done | shifted
    · exact Or.inl done
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp shifted
      exact Or.inr ⟨d,hd,true,rfl⟩
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp right
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    refine Or.inr ⟨R.rho (R.rho (R.rho d)),
      NativeTightEarPacking.third_marked R core geometry degrees remote isolated noPair tight d hd,
      false,?_⟩
    exact R.rho.symm_apply_apply _

def Shared : Prop := ∃ d ∈ marked R core, ∃ e ∈ marked R core,
  d ≠ e ∧ ∃ s t : Bool, target R (connector R d s) = target R (connector R e t)

include geometry isolated remote in
theorem shared_colourable
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (smaller : NativeTwoSeamContinuation.Smaller R) (shared : Shared R core) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨d,hd,e,he,different,s,t,same⟩ := shared
  obtain ⟨sourceD,threeD⟩ := marked_data R core d hd
  obtain ⟨sourceE,threeE⟩ := marked_data R core e he
  have awayD : target R d ≠ core := by
    have away := (R.no_self_loops d).symm
    rwa [sourceD] at away
  have awayE : target R e ≠ core := by
    have away := (R.no_self_loops e).symm
    rwa [sourceE] at away
  apply NativeSharedEarContinuation.supplied R geometry core upper remote odd isolated
    (target R d) (target R e) (target R (connector R d s)) awayD awayE threeD threeE
    (fun values => different (marked_target_injective R core geometry d e hd he values))
    (connector_six R core geometry isolated d hd s) (connector_edge R geometry d s)
  · rw [same]
    exact connector_edge R geometry e t
  · exact ⟨connector R d s,connector_source R core d hd s,rfl⟩
  · exact smaller

include geometry degrees remote isolated noPair tight in
theorem supplied : Shared R core ∨ Set.InjOn (target R) {d | R.vertOf d = core} := by
  by_cases shared : Shared R core
  · exact Or.inl shared
  · apply Or.inr
    have distinct (d : R.D) (hd : d ∈ marked R core) (e : R.D) (he : e ∈ marked R core)
        (s t : Bool) (same : target R (connector R d s) = target R (connector R e t)) :
        d = e ∧ s = t := by
      by_cases equal : d = e
      · subst e
        refine ⟨rfl,?_⟩
        by_contra different
        exact connector_ne R core geometry d hd s t different same
      · exact (shared ⟨d,hd,e,he,equal,s,t,same⟩).elim
    intro x hx y hy same
    rcases covered R core geometry isolated degrees remote noPair tight x hx
      with xm | ⟨d,hd,s,rfl⟩
    · rcases covered R core geometry isolated degrees remote noPair tight y hy
        with ym | ⟨e,he,t,rfl⟩
      · exact marked_target_injective R core geometry x y xm ym same
      · have three := (marked_data R core x xm).2
        have six := connector_six R core geometry isolated e he t
        rw [← same,three] at six
        omega
    · rcases covered R core geometry isolated degrees remote noPair tight y hy
        with ym | ⟨e,he,t,rfl⟩
      · have three := (marked_data R core y ym).2
        have six := connector_six R core geometry isolated d hd s
        rw [same,three] at six
        omega
      · obtain ⟨rfl,rfl⟩ := distinct d hd e he s t same
        rfl

include geometry degrees remote isolated noPair tight in
theorem colourable_or_simple
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Set.InjOn (target R) {d | R.vertOf d = core} := by
  rcases supplied R core geometry isolated degrees remote noPair tight with shared | simple
  · exact Or.inl (shared_colourable R core geometry isolated remote upper odd smaller shared)
  · exact Or.inr simple

end
end FourColor.NativeTightEarInterface
