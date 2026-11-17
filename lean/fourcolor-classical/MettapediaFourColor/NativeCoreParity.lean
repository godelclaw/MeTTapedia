import MettapediaFourColor.NativeCoreUpperReduction
import MettapediaFourColor.EulerianColouring

/-!
# Odd-degree information retained by native core reductions

The budget counts every odd vertex outside the core, including vertices
of degree three. A core fold and degree-two deletion retain this budget.
Ordinary degree-three deletion does not have that property.

The curvature bounds below describe a possible stalled fringe under an
explicit total-odd budget. Supplying that stronger budget from every
normalized source, and supplying a move at a stalled fringe, are separate
obligations.
-/
namespace FourColor.NativeCoreParity

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def oddOutside (core : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ core ∧ Odd (degree R v))

section Four
open EulerianFourStar
variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v) (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

theorem four_parity (v : FoldVertex R d) (away : v ≠ q c) :
    Odd (degree S v) ↔ Odd (degree R v.val) := by
  have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal v away
  simp only [Nat.odd_iff]
  omega

theorem four_budget : (oddOutside S (q c)).card ≤ (oddOutside R c).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      NativeCoreFourUpper.original_away R d legal v away,
      (four_parity R d geometry four minimum legal v away).mp odd⟩
  · intro a _ b _ same
    exact Subtype.ext same

theorem four_budget_exact :
    (oddOutside S (q c)).card + (if Odd (degree R (neighbour R d 2)) then 1 else 0) =
      (oddOutside R c).card := by
  have image : (oddOutside S (q c)).image Subtype.val =
      (oddOutside R c).erase (neighbour R d 2) := by
    ext u
    constructor
    · rintro member
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp member
      obtain ⟨away,odd⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_erase.mpr ⟨v.property.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          NativeCoreFourUpper.original_away R d legal v away,
          (four_parity R d geometry four minimum legal v away).mp odd⟩⟩
    · intro member
      obtain ⟨notTwo,member⟩ := Finset.mem_erase.mp member
      obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
      have notHub : u ≠ R.vertOf d := by
        intro same
        rw [same,four] at odd
        exact (by decide : ¬ Odd 4) odd
      let v : FoldVertex R d := ⟨u,notHub,notTwo⟩
      have different : v ≠ q c := by
        intro same
        have value := congrArg Subtype.val same
        change u = label R d c at value
        rw [label_first] at value
        exact away value
      exact Finset.mem_image.mpr ⟨v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,
          (four_parity R d geometry four minimum legal v different).mpr odd⟩,rfl⟩
  have count := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at count
  by_cases odd : Odd (degree R (neighbour R d 2))
  · have member : neighbour R d 2 ∈ oddOutside R c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,legal.distinct.symm,odd⟩
    have erased := Finset.card_erase_add_one member
    rw [← count] at erased
    simpa only [ite_eq_left odd] using erased
  · have absent : neighbour R d 2 ∉ oddOutside R c := by
      intro member
      exact odd (Finset.mem_filter.mp member).2.2
    rw [Finset.erase_eq_of_notMem absent] at count
    simpa only [ite_eq_right odd,Nat.add_zero] using count

end Four

section Two
open EulerianTwoStar
variable (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
  (nonbase : 3 < Fintype.card V)

local notation "S" => EulerianTwoStar.reduced R d geometry two nonbase
local notation "c" => R.vertOf (R.alpha d)
local notation "C" => projectVertex R d geometry two nonbase c

theorem two_parity (v : EulerianDartDeletion.Vertex R (EulerianTwoStar.keep R d)) :
    Odd (degree S v) ↔ Odd (degree R v.val) := by
  have away := (retained_vertex_iff R d geometry two nonbase v.val).mp v.property
  obtain ⟨k,even⟩ := removed_degree_even R d geometry two v.val away
  have balance := EulerianTwoStar.degree_balance R d geometry two nonbase v
  simp only [Nat.odd_iff]
  omega

theorem two_budget : (oddOutside S C).card ≤ (oddOutside R c).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      NativeCoreTwoUpper.original_away R d geometry two nonbase v away,
      (two_parity R d geometry two nonbase v).mp odd⟩
  · intro a _ b _ same
    exact Subtype.ext same

end Two

theorem zero_budget_even (core : V) (zero : (oddOutside R core).card = 0) :
    EvenDegrees R := by
  have away (v : V) (different : v ≠ core) : Even (degree R v) := by
    apply Nat.not_odd_iff_even.mp
    intro odd
    have member : v ∈ oddOutside R core :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,odd⟩
    rw [Finset.card_eq_zero.mp zero] at member
    exact Finset.notMem_empty v member
  have rest : Even (∑ v ∈ (Finset.univ.erase core), degree R v) := by
    have all (s : Finset V) (different : core ∉ s) : Even (∑ v ∈ s, degree R v) := by
      revert different
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert v s absent ih =>
        intro different
        rw [Finset.sum_insert absent]
        have notCore : v ≠ core := by intro same; subst v; simp at different
        exact (away v notCore).add (ih (fun hit => different (Finset.mem_insert_of_mem hit)))
    exact all _ (Finset.notMem_erase _ _)
  have total : Even (∑ v : V, degree R v) := by
    rw [EulerianSphere.sum_degrees,(R).card_darts_eq_twice_card_edges]
    exact ⟨Fintype.card E,by omega⟩
  have split := Finset.sum_erase_add (s := (Finset.univ : Finset V))
    (f := degree R) (Finset.mem_univ core)
  rw [← split,Nat.even_add] at total
  have atCore := total.mp rest
  intro v
  by_cases same : v = core
  · simpa only [same] using atCore
  · exact away v same

theorem zero_budget_colourable (geometry : Geometry R) (core : V)
    (zero : (oddOutside R core).card = 0) : (rotationPrimalGraph R).Colorable 4 :=
  EulerianColouring.four_colourable R geometry (zero_budget_even R core zero)

theorem no_four_core_bound (geometry : Geometry R) (core : V)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6) :
    degree R core + 6 ≤ 3 * (oddOutside R core).card := by
  have terms (v : V) : (6 - (degree R v : ℤ)) ≤
      (if v = core then 6 - (degree R core : ℤ) else 0) +
        3 * (if v ∈ oddOutside R core then (1 : ℤ) else 0) := by
    by_cases atCore : v = core
    · subst v
      simp [oddOutside]
    · rcases degrees v atCore with h | h | h <;>
        norm_num [oddOutside,atCore,h,Nat.odd_iff]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  rw [EulerianSphere.curvature R geometry] at bound
  simp only [Finset.sum_add_distrib] at bound
  rw [← Finset.mul_sum] at bound
  simp only [Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at bound
  have count : (∑ v : V, if v ∈ oddOutside R core then (1 : ℤ) else 0) =
      ((oddOutside R core).card : ℤ) := by simp
  rw [count] at bound
  omega

theorem twelve_no_four_core_bound (geometry : Geometry R) (core : V)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (budget : (oddOutside R core).card ≤ 12) : degree R core ≤ 30 := by
  have bound := no_four_core_bound R geometry core degrees
  omega

end
end FourColor.NativeCoreParity
