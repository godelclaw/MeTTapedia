import MettapediaFourColor.NativeThreeTwoFringe

/-!
# Coordinated deletion and folding at a three-star outside an eight-hub

Two neighbours of the three-star lie on the all-five hub fringe. The
remaining neighbour is geometrically outside that fringe. After deletion,
it lies opposite the hub at the first four-star, so a legal fold absorbs
the only possible low remote exception. Both four-stars pay the odd
budget. Native cleanup and complete reconstruction close the continuation
under the explicit strict parent induction.
-/
namespace FourColor.NativeThreeTwoFringeContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (simple : NativeSimpleCore.Simple R)
  (geometry : Geometry R) (core : V) (hub : degree R core = 8)
  (fringe : ∀ v, (rotationPrimalGraph R).Adj core v → degree R v = 5)
  (d : R.D) (three : degree R (R.vertOf d) = 3)
  (ordinary : ∀ v, v ≠ core → v ≠ R.vertOf d → degree R v = 5 ∨ degree R v = 6)
  (first : (rotationPrimalGraph R).Adj core (neighbour R d 0))
  (j : Fin 3) (different : j ≠ 0)
  (second : (rotationPrimalGraph R).Adj core (neighbour R d j))

local notation "S" => reduced R d geometry three
local notation "P" => project R d geometry three
local notation "C" => P core
local notation "A" => P (neighbour R d 0)

include simple geometry hub fringe three ordinary first different second in
theorem colourable {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨i,notNear⟩ := NativeThreeTwoFringe.outside R simple geometry core hub fringe
    d three ordinary
  have notZero : i ≠ 0 := fun same => notNear (same ▸ first)
  have notSecond : i ≠ j := fun same => notNear (same ▸ second)
  have covers (k : Fin 3) : k = 0 ∨ k = j ∨ k = i := by omega
  have coreValue := project_value R d geometry three core
    (NativeThreeTwoFringe.deleted_away R core hub d three).symm
  have value (k : Fin 3) : (P (neighbour R d k)).val = neighbour R d k :=
    project_value R d geometry three _ (neighbour_away R d k)
  let Y := P (neighbour R d i)
  have sphere := sphere_reduced R d geometry three
  have edge : (rotationPrimalGraph (S)).Adj (A) (C) := by
    apply (induced_adjacency R d geometry three _ _).mpr
    rw [value,coreValue]
    exact first.symm
  obtain ⟨f,source,target⟩ := edge
  have four : degree (S) ((S).vertOf f) = 4 := by
    rw [source]
    exact NativeThreeTwoFringe.four_at R geometry core fringe d three 0 first
  have atCore : EulerianFourStar.neighbour (S) f 0 = C := target
  have adjacent : (rotationPrimalGraph (S)).Adj ((S).vertOf f) Y := by
    rw [source]
    apply (induced_adjacency R d geometry three _ _).mpr
    rw [value,value]
    exact neighbour_adj R d geometry three 0 i (Ne.symm notZero)
  have remote : ¬ (rotationPrimalGraph (S)).Adj (C) Y := by
    intro near
    have old := (induced_adjacency R d geometry three _ _).mp near
    rw [coreValue,value] at old
    exact notNear old
  have yAway : Y ≠ C := by
    intro same
    have equal := congrArg Subtype.val same
    rw [value,coreValue] at equal
    have old : (rotationPrimalGraph R).Adj (R.vertOf d) core :=
      ⟨spoke R d i,spoke_source R d i,equal⟩
    exact NativeThreeTwoFringe.not_near R core fringe d three old.symm
  obtain ⟨opposite,legal⟩ := NativeOppositeRemote.supplied (S) f sphere four Y adjacent
    (by simpa only [atCore] using yAway) (by simpa only [atCore] using remote)
  have minimum (v) : 3 ≤ degree (S) v :=
    (by decide : 3 ≤ 4).trans
      (NativeThreeTwoFringe.minimum R geometry core hub d three ordinary v)
  have upper (v) (away : v ≠ EulerianFourStar.neighbour (S) f 0) :
      degree (S) v ≤ 6 :=
    NativeThreeTwoFringe.upper R geometry core hub d three ordinary v (by
      simpa only [atCore] using away)
  have lower (v) (away : v ≠ EulerianFourStar.neighbour (S) f 0)
      (notOpposite : v ≠ EulerianFourStar.neighbour (S) f 2)
      (far : ¬ (rotationPrimalGraph (S)).Adj (EulerianFourStar.neighbour (S) f 0) v) :
      5 ≤ degree (S) v := by
    have oldAway : v.val ≠ core := by
      intro same
      apply away
      rw [atCore]
      exact Subtype.ext (same.trans coreValue.symm)
    have oldNotX := (retained_vertex_iff R d geometry three v.val).mp v.property
    have oldFar : ¬ (rotationPrimalGraph R).Adj core v.val := by
      intro near
      apply far
      rw [atCore]
      apply (induced_adjacency R d geometry three _ _).mpr
      rwa [coreValue]
    have notDeletedNeighbour : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val := by
      rintro ⟨x,xSource,xTarget⟩
      obtain ⟨k,same⟩ := hub_dart R d geometry three x xSource
      have equal : neighbour R d k = v.val :=
        (congrArg (fun a => R.vertOf (R.alpha a)) same).trans xTarget
      rcases covers k with zero | atSecond | atThird
      · exact oldFar (equal ▸ (zero ▸ first))
      · exact oldFar (equal ▸ (atSecond ▸ second))
      · apply notOpposite
        rw [opposite]
        apply Subtype.ext
        exact equal.symm.trans ((congrArg (neighbour R d) atThird).trans (value i).symm)
    have count := degree_loss R d geometry three v
    rw [ite_eq_right notDeletedNeighbour,Nat.add_zero] at count
    rcases ordinary v.val oldAway oldNotX with five | six <;> omega
  have budget : (NativeCoreParity.oddOutside (S) (EulerianFourStar.neighbour (S) f 0)).card
      ≤ 12 := by
    rw [atCore]
    exact (NativeThreeTwoFringe.odd_budget R geometry core hub fringe d three j different
      first second (NativeThreeTwoFringe.upper R geometry core hub d three ordinary)).trans
        (by decide : 10 ≤ 12)
  have strict : Nat.card (S).D < Nat.card R.D := by
    simpa only [Nat.card_eq_fintype_card] using strict_darts R d geometry three
  have coloured := NativeAbsorbedFourContinuation.colourable (S) f sphere four minimum legal
    upper lower budget parent ((strict.trans_le size).le) smaller
  obtain ⟨full,_⟩ := reconstruct R d geometry three coloured.some
  exact ⟨full⟩

end
end FourColor.NativeThreeTwoFringeContinuation
