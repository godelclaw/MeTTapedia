import MettapediaFourColor.NativeOddPairExclusion
import MettapediaFourColor.NativeHighCoreContinuation
import MettapediaFourColor.NativePaidThreeReduction

/-!
# Adaptive parity payment at an actual triangular cap

The seam consists of an odd three-valent hub, its marked core, and either
other neighbour, preserving both cyclic orientations. Fisk's obstruction supplies an odd vertex
outside that seam. If the second neighbour is even, retaining the hub
costs one odd slot beyond the interior. If it is odd, deleting the hub
costs at most that same one slot. Thus each cap can choose its operation
from its actual parity, without assuming a favourable colouring.

Geometric construction and joint counting for the two caps of an ambient
triangle split are separate obligations.
-/
namespace FourColor.NativeTriangleAdaptiveBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3) (i : Fin 3) (notZero : i ≠ 0)

local notation "c" => neighbour R d 0
local notation "b" => neighbour R d i
local notation "S" => reduced R d geometry three
local notation "C" => project R d geometry three c

def boundary : Finset V := {R.vertOf d,c,b}
def interiorOdd : Finset V :=
  Finset.univ.filter (fun v => v ∉ boundary R d i ∧ Odd (degree R v))

include geometry three notZero in
theorem boundary_clique : (rotationPrimalGraph R).IsClique (boundary R d i : Set V) := by
  intro u hu v hv different
  simp only [boundary,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu hv
  have first : (rotationPrimalGraph R).Adj (R.vertOf d) c :=
    ⟨spoke R d 0,spoke_source R d 0,rfl⟩
  have second : (rotationPrimalGraph R).Adj (R.vertOf d) b :=
    ⟨spoke R d i,spoke_source R d i,rfl⟩
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first
    | exact (different rfl).elim
    | exact first
    | exact second
    | exact first.symm
    | exact second.symm
    | exact neighbour_adj R d geometry three 0 i notZero.symm
    | exact neighbour_adj R d geometry three i 0 notZero

include geometry three notZero in
theorem interior_positive : 1 ≤ (interiorOdd R d i).card := by
  obtain ⟨v,outside,odd⟩ := NativeOddPairExclusion.odd_outside_clique R geometry
    (boundary R d i) (boundary_clique R d geometry three i notZero) Finset.card_le_three
    (R.vertOf d) (by rw [three]; decide)
  exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside,odd⟩⟩

include geometry three notZero in
theorem exact_budget : (NativeCoreParity.oddOutside R c).card =
    (interiorOdd R d i).card + 1 + (if Odd (degree R b) then 1 else 0) := by
  let old := NativeCoreParity.oddOutside R c
  have hubMember : R.vertOf d ∈ old := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(neighbour_away R d 0).symm,by rw [three]; decide⟩
  have erased : (old.erase (R.vertOf d)).erase b = interiorOdd R d i := by
    ext v
    simp only [old,NativeCoreParity.oddOutside,interiorOdd,boundary,
      Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton,not_or]
    tauto
  have first := Finset.card_erase_add_one hubMember
  have different : b ≠ c := (neighbour_injective R d geometry three).ne notZero
  by_cases odd : Odd (degree R b)
  · have member : b ∈ old.erase (R.vertOf d) := Finset.mem_erase.mpr
      ⟨neighbour_away R d i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,odd⟩⟩
    have second := Finset.card_erase_add_one member
    rw [erased] at second
    rw [ite_eq_left odd]
    dsimp only [old] at first second
    omega
  · have absent : b ∉ old.erase (R.vertOf d) := by
      intro member
      exact odd (Finset.mem_filter.mp (Finset.mem_erase.mp member).2).2.2
    have second := congrArg Finset.card (Finset.erase_eq_of_notMem absent)
    rw [erased] at second
    rw [ite_eq_right odd]
    dsimp only [old] at first second
    omega

include geometry three notZero in
theorem retain_bound (even : ¬ Odd (degree R b)) :
    (NativeCoreParity.oddOutside R c).card = (interiorOdd R d i).card + 1 := by
  simpa only [ite_eq_right even,Nat.add_zero] using exact_budget R d geometry three i notZero

include notZero in
theorem delete_bound (odd : Odd (degree R b)) :
    (NativeCoreParity.oddOutside S C).card ≤ (interiorOdd R d i).card + 1 := by
  have paid := NativePaidThreeReduction.paid_budget R d geometry three
    ⟨i,notZero,odd⟩
  have count := exact_budget R d geometry three i notZero
  rw [ite_eq_left odd] at count
  omega

include geometry three notZero in
theorem paired_budgets {W F : Type*} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (T : RotationSystem W F) (e : T.D)
    (otherGeometry : Geometry T) (otherThree : degree T (T.vertOf e) = 3)
    (j : Fin 3) (otherNotZero : j ≠ 0)
    (joint : (interiorOdd R d i).card + (interiorOdd T e j).card ≤ 12) :
    (interiorOdd R d i).card + 1 ≤ 12 ∧ (interiorOdd T e j).card + 1 ≤ 12 := by
  have left := interior_positive R d geometry three i notZero
  have right := interior_positive T e otherGeometry otherThree j otherNotZero
  omega

include geometry three notZero in
theorem normalized
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (budget : (interiorOdd R d i).card + 1 ≤ 12) :
    (rotationPrimalGraph R).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form R) := by
  by_cases odd : Odd (degree R b)
  · have higher := NativeCoreThreeStar.upper R d geometry three upper
    have lower := NativeCoreThreeStar.remote_minimum R d geometry three remote
    have paid := (delete_bound R d geometry three i notZero odd).trans budget
    have low := NativePaidThreeReduction.supplied_low R d geometry three upper ⟨i,notZero,odd⟩
    rcases NativeTwoNormalization.normalize S C (sphere_reduced R d geometry three)
      higher lower paid low with solved | next
    · obtain ⟨full,_⟩ := NativeThreeStar.reconstruct R d geometry three solved.some
      exact Or.inl ⟨full⟩
    · obtain ⟨next⟩ := next
      exact Or.inr ⟨NativeHighCoreContinuation.prepend_three R d geometry three next⟩
  · have count : (NativeCoreParity.oddOutside R c).card ≤ 12 := by
      rw [retain_bound R d geometry three i notZero odd]
      exact budget
    have low : ∃ v, (rotationPrimalGraph R).Adj c v ∧ degree R v ≤ 4 :=
      ⟨R.vertOf d,⟨R.alpha d,rfl,by rw [R.alpha_involutive]⟩,by rw [three]; decide⟩
    exact NativeTwoNormalization.normalize R c geometry upper remote count low

include geometry three notZero in
theorem normalized_pair {W F : Type*} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (T : RotationSystem W F) (e : T.D)
    (otherGeometry : Geometry T) (otherThree : degree T (T.vertOf e) = 3)
    (j : Fin 3) (otherNotZero : j ≠ 0)
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (otherUpper : ∀ v, v ≠ neighbour T e 0 → degree T v ≤ 6)
    (otherRemote : ∀ v, v ≠ neighbour T e 0 →
      ¬ (rotationPrimalGraph T).Adj (neighbour T e 0) v → 5 ≤ degree T v)
    (joint : (interiorOdd R d i).card + (interiorOdd T e j).card ≤ 12) :
    ((rotationPrimalGraph R).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form R)) ∧
      ((rotationPrimalGraph T).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form T)) := by
  obtain ⟨left,right⟩ := paired_budgets R d geometry three i notZero T e
    otherGeometry otherThree j otherNotZero joint
  exact ⟨normalized R d geometry three i notZero upper remote left,
    normalized T e otherGeometry otherThree j otherNotZero otherUpper otherRemote right⟩

end
end FourColor.NativeTriangleAdaptiveBudget
