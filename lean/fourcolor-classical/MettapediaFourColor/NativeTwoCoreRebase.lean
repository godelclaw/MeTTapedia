import MettapediaFourColor.NativeCoreParity
import MettapediaFourColor.NativeTriangularMinimum

/-!
# A two-valent marked core can be moved to its neighbour

Both neighbours of the two-star are adjacent. Vertices remote from the
new core are therefore also remote from the old core. The old core is
even, so changing the marker does not add an odd slot. This supplies the
same native deletion contract when the marked core itself is removed.
-/
namespace FourColor.NativeTwoCoreRebase

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry EulerianTwoStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (two : degree R (R.vertOf d) = 2)

local notation "h" => R.vertOf d
local notation "c" => R.vertOf (R.alpha d)

include geometry two

theorem remote_preimage (v : V) (away : v ≠ c)
    (remote : ¬ (rotationPrimalGraph R).Adj c v) :
    v ≠ h ∧ ¬ (rotationPrimalGraph R).Adj h v := by
  constructor
  · intro same
    subst v
    exact remote ⟨R.alpha d,rfl,by rw [R.alpha_involutive]⟩
  · rintro ⟨x,source,target⟩
    have member : x ∈ R.dartsAt h := by simp [RotationSystem.dartsAt,source]
    rw [two_star R geometry d two] at member
    rcases Finset.mem_insert.mp member with first | second
    · have value := target.symm.trans (congrArg (fun e => R.vertOf (R.alpha e)) first)
      exact away value
    · have same := Finset.mem_singleton.mp second
      have value := target.symm.trans (congrArg (fun e => R.vertOf (R.alpha e)) same)
      apply remote
      rw [value]
      exact ⟨R.rho (R.alpha d),R.vert_rho _,outer_edge_target R d geometry two⟩

omit geometry in
theorem upper (old : ∀ v, v ≠ h → degree R v ≤ 6) :
    ∀ v, v ≠ c → degree R v ≤ 6 := by
  intro v _
  by_cases same : v = h
  · rw [same,two]; decide
  · exact old v same

theorem remote_minimum
    (old : ∀ v, v ≠ h → ¬ (rotationPrimalGraph R).Adj h v → 5 ≤ degree R v) :
    ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v := by
  intro v away remote
  obtain ⟨different,far⟩ := remote_preimage R d geometry two v away remote
  exact old v different far

omit geometry in
theorem odd_budget : (NativeCoreParity.oddOutside R c).card ≤
    (NativeCoreParity.oddOutside R h).card := by
  apply Finset.card_le_card
  intro v member
  obtain ⟨_,odd⟩ := (Finset.mem_filter.mp member).2
  have away : v ≠ h := by
    intro same
    rw [same,two] at odd
    exact (by decide : ¬ Odd 2) odd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,odd⟩

variable (nonbase : 3 < Fintype.card V)
local notation "S" => EulerianTwoStar.reduced R d geometry two nonbase
local notation "C" => projectVertex R d geometry two nonbase c

theorem reduction (old : ∀ v, v ≠ h → degree R v ≤ 6)
    (lower : ∀ v, v ≠ h → ¬ (rotationPrimalGraph R).Adj h v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R h).card ≤ 12) :
    Geometry S ∧ Fintype.card (S).D + 6 = Fintype.card R.D ∧
      (∀ v, 2 ≤ degree S v) ∧
      (∀ v, v ≠ C → degree S v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
      (NativeCoreParity.oddOutside S C).card ≤ 12 ∧
      (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) ∧
      (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, full v.val = colour v) := by
  have rebased := (odd_budget R d two).trans odd
  have remoteBudget : (NativeCoreCurvature.remoteFive R c).card ≤ 12 := by
    apply (Finset.card_le_card _).trans rebased
    intro v member
    obtain ⟨away,_,five⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,by rw [five]; decide⟩
  obtain ⟨sphere,strict,higher,remote,_,low,reconstruct⟩ :=
    NativeCoreUpperReduction.two_deletion R d geometry two nonbase
      (upper R d two old) (remote_minimum R d geometry two lower) remoteBudget
  exact ⟨sphere,strict,NativeTriangularMinimum.minimum_two S sphere,higher,remote,
    (NativeCoreParity.two_budget R d geometry two nonbase).trans rebased,low,reconstruct⟩

end
end FourColor.NativeTwoCoreRebase
