import MettapediaFourColor.NativeThreeStarDegrees
import MettapediaFourColor.NativeThreeStarColouring
import MettapediaFourColor.NativeCoreCurvature

/-!
# Native core geometry across three-valent deletion

Every surviving degree weakly decreases. A vertex remote from the marked
core is outside the deleted star and retains its exact native degree.
The remote-five budget is preserved. Another low fringe is not asserted
without a further paid-neighbour hypothesis.
-/
namespace FourColor.NativeCoreThreeStar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three
local notation "c" => neighbour R d 0
local notation "C" => project R d geometry three c

theorem core_value : (C).val = c :=
  project_value R d geometry three c (neighbour_away R d 0)

theorem original_away (v : EulerianDartDeletion.Vertex R (keep R d)) (away : v ≠ C) :
    v.val ≠ c := by
  intro same
  exact away (Subtype.ext (same.trans (core_value R d geometry three).symm))

theorem upper (old : ∀ v, v ≠ c → degree R v ≤ 6) :
    ∀ v, v ≠ C → degree S v ≤ 6 := by
  intro v away
  have bound := old v.val (original_away R d geometry three v away)
  have balance := degree_loss R d geometry three v
  omega

theorem remote_origin (v : EulerianDartDeletion.Vertex R (keep R d))
    (away : v ≠ C) (remote : ¬ (rotationPrimalGraph S).Adj C v) :
    v.val ≠ c ∧ ¬ (rotationPrimalGraph R).Adj c v.val := by
  refine ⟨original_away R d geometry three v away,?_⟩
  intro edge
  apply remote
  apply (induced_adjacency R d geometry three C v).mpr
  simpa only [core_value R d geometry three] using edge

theorem remote_degree (v : EulerianDartDeletion.Vertex R (keep R d))
    (away : v ≠ C) (remote : ¬ (rotationPrimalGraph S).Adj C v) :
    degree S v = degree R v.val := by
  have different := original_away R d geometry three v away
  have notNear : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val := by
    rintro ⟨x,source,target⟩
    obtain ⟨i,same⟩ := hub_dart R d geometry three x source
    have value : neighbour R d i = v.val :=
      (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
    by_cases first : i = 0
    · subst i
      exact different value.symm
    · apply remote
      apply (induced_adjacency R d geometry three C v).mpr
      rw [core_value,← value]
      exact neighbour_adj R d geometry three 0 i (Ne.symm first)
  have balance := degree_loss R d geometry three v
  simpa only [ite_eq_right notNear,Nat.add_zero] using balance

theorem remote_minimum
    (lower : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v) :
    ∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v := by
  intro v away remote
  obtain ⟨different,far⟩ := remote_origin R d geometry three v away remote
  rw [remote_degree R d geometry three v away remote]
  exact lower v.val different far

theorem remote_fives : (NativeCoreCurvature.remoteFive S C).card ≤
    (NativeCoreCurvature.remoteFive R c).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v member
    obtain ⟨away,remote,five⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨different,far⟩ := remote_origin R d geometry three v away remote
    have balance := remote_degree R d geometry three v away remote
    rw [five] at balance
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,far,balance.symm⟩
  · intro a _ b _ same
    exact Subtype.ext same

theorem minimum_two (old : ∀ v, 3 ≤ degree R v) : ∀ v, 2 ≤ degree S v := by
  intro v
  have lower := old v.val
  have balance := degree_loss R d geometry three v
  split_ifs at balance <;> omega

theorem preserves
    (old : ∀ v, v ≠ c → degree R v ≤ 6)
    (lower : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (budget : (NativeCoreCurvature.remoteFive R c).card ≤ 12) :
    Geometry S ∧ Fintype.card (S).D + 6 = Fintype.card R.D ∧
      (∀ v, v ≠ C → degree S v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
      (NativeCoreCurvature.remoteFive S C).card ≤ 12 ∧
      (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v : EulerianDartDeletion.Vertex R (keep R d), full v.val = colour v) :=
  ⟨sphere_reduced R d geometry three,dart_count R d geometry three,
    upper R d geometry three old,remote_minimum R d geometry three lower,
    (remote_fives R d geometry three).trans budget,reconstruct R d geometry three⟩

end
end FourColor.NativeCoreThreeStar
