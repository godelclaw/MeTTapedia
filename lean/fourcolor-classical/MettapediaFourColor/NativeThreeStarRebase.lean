import MettapediaFourColor.NativeCoreThreeStar
import MettapediaFourColor.NativeUpperSixOddBudget
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# Rebase a three-star deletion at a surviving neighbour

If all vertices above degree six touch the deleted ear and have degree
at most seven, the output has maximum degree six. A surviving neighbour
of the ear can serve as the new marker. In particular, a neighbour of
degree five may drop to four without becoming remote from the marker:
the three ear neighbours form an actual triangle.
-/
namespace FourColor.NativeThreeStarRebase

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three
local notation "c" => neighbour R d 0
local notation "C" => project R d geometry three c

theorem admission
    (minimum : ∀ v, 3 ≤ degree R v)
    (nearMinimum : ∀ v, (rotationPrimalGraph R).Adj (R.vertOf d) v → 4 ≤ degree R v)
    (upper : ∀ v, degree R v ≤
      6 + if (rotationPrimalGraph R).Adj (R.vertOf d) v then 1 else 0)
    (remote : ∀ v, v ≠ c → v ≠ R.vertOf d →
      ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (low : ∃ v, (rotationPrimalGraph R).Adj c v ∧ v ≠ R.vertOf d ∧ degree R v ≤ 4) :
    Geometry S ∧ (∀ v, 3 ≤ degree S v) ∧ (∀ v, degree S v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
      (NativeCoreParity.oddOutside S C).card ≤ 12 ∧
      (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) := by
  have sphere := sphere_reduced R d geometry three
  have higher (v : EulerianDartDeletion.Vertex R (keep R d)) : degree S v ≤ 6 := by
    have balance := degree_loss R d geometry three v
    have bound := upper v.val
    omega
  refine ⟨sphere,?_,higher,?_,NativeUpperSixOddBudget.supplied S sphere higher C,?_⟩
  · intro v
    have balance := degree_loss R d geometry three v
    by_cases adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) v.val
    · have bound := nearMinimum v.val adjacent
      simp only [ite_eq_left adjacent] at balance
      omega
    · have bound := minimum v.val
      simp only [ite_eq_right adjacent,Nat.add_zero] at balance
      omega
  · intro v away far
    obtain ⟨different,outside⟩ := NativeCoreThreeStar.remote_origin R d geometry three v away far
    rw [NativeCoreThreeStar.remote_degree R d geometry three v away far]
    exact remote v.val different ((retained_vertex_iff R d geometry three v.val).mp v.property)
      outside
  · obtain ⟨v,edge,kept,small⟩ := low
    let w := project R d geometry three v
    have value : w.val = v := project_value R d geometry three v kept
    refine ⟨w,?_,?_⟩
    · apply (induced_adjacency R d geometry three C w).mpr
      rw [NativeCoreThreeStar.core_value R d geometry three,value]
      exact edge
    · have balance := degree_loss R d geometry three w
      rw [value] at balance
      omega

theorem strict : Nat.card (S).D < Nat.card R.D := by
  have count := dart_count R d geometry three
  simp only [Fintype.card_eq_nat_card] at count
  omega

include geometry three in
theorem colourable
    (minimum : ∀ v, 3 ≤ degree R v)
    (nearMinimum : ∀ v, (rotationPrimalGraph R).Adj (R.vertOf d) v → 4 ≤ degree R v)
    (upper : ∀ v, degree R v ≤
      6 + if (rotationPrimalGraph R).Adj (R.vertOf d) v then 1 else 0)
    (remote : ∀ v, v ≠ c → v ≠ R.vertOf d →
      ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (low : ∃ v, (rotationPrimalGraph R).Adj c v ∧ v ≠ R.vertOf d ∧ degree R v ≤ 4)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨sphere,lower,higher,away,odd,fringe⟩ :=
    admission R d geometry three minimum nearMinimum upper remote low
  have colour := smaller S C sphere lower (fun v _ => higher v) away odd fringe
    ((strict R d geometry three).trans_le size)
  obtain ⟨full,_⟩ := reconstruct R d geometry three colour.some
  exact ⟨full⟩

omit d geometry three in
theorem colourable_at (ear root : V) (geometry : Geometry R) (three : degree R ear = 3)
    (edge : (rotationPrimalGraph R).Adj ear root)
    (minimum : ∀ v, 3 ≤ degree R v)
    (nearMinimum : ∀ v, (rotationPrimalGraph R).Adj ear v → 4 ≤ degree R v)
    (upper : ∀ v, degree R v ≤ 7)
    (awayUpper : ∀ v, ¬ (rotationPrimalGraph R).Adj ear v → degree R v ≤ 6)
    (remote : ∀ v, v ≠ root → v ≠ ear →
      ¬ (rotationPrimalGraph R).Adj root v → 5 ≤ degree R v)
    (low : ∃ v, (rotationPrimalGraph R).Adj root v ∧ v ≠ ear ∧ degree R v ≤ 4)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨dart,source,target⟩ := edge
  have three' : degree R (R.vertOf dart) = 3 := source.symm ▸ three
  have rootAt : neighbour R dart 0 = root := target
  have bound (v : V) : degree R v ≤
      6 + if (rotationPrimalGraph R).Adj ear v then 1 else 0 := by
    by_cases h : (rotationPrimalGraph R).Adj ear v
    · simpa only [ite_eq_left h] using upper v
    · simpa only [ite_eq_right h,Nat.add_zero] using awayUpper v h
  exact colourable R dart geometry three' minimum
    (by simpa only [source] using nearMinimum)
    (by simpa only [source] using bound)
    (by simpa only [source,rootAt] using remote)
    (by simpa only [source,rootAt] using low)
    parent size smaller

end
end FourColor.NativeThreeStarRebase
