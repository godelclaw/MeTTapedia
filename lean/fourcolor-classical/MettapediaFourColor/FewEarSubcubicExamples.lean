import MettapediaFourColor.FaceCentreRimSupply
import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.NativeEarMidpointContinuation

/-!
# Literal one-ear and three-ear consumers

The one-ear input is the bent face-centre refinement with two restored
spokes. The three-ear input comes from a six-column cylinder with three
restored spokes. Cyclic stars and descending spanning trees represent the
geometry. No assigned four-colouring is stored. Both maps lose their
independent corners and ears in the supplied subcubic reduction.
-/

namespace FourColor.FewEarSubcubicExamples

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open SubcubicRimColouring GoertzelV24FaceDualConnectedness EulerianSphere
open NativeThreeFringeSupply

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev size (three : Bool) := if three then 59 else 33
abbrev V (three : Bool) := Fin (size three)

private def oneRows : ℕ → ByteArray
  | 0 => ByteArray.mk #[12, 2, 28, 32, 24, 5, 20, 16]
  | 1 => ByteArray.mk #[15, 19, 23, 27, 31]
  | 2 => ByteArray.mk #[0, 12, 13, 30, 29, 28]
  | 3 => ByteArray.mk #[12, 16, 17, 14, 13]
  | 4 => ByteArray.mk #[16, 20, 21, 18, 17]
  | 5 => ByteArray.mk #[0, 24, 25, 22, 21, 20]
  | 6 => ByteArray.mk #[24, 28, 29, 26, 25]
  | 7 => ByteArray.mk #[13, 14, 15, 31, 30]
  | 8 => ByteArray.mk #[14, 17, 18, 19, 15]
  | 9 => ByteArray.mk #[18, 21, 22, 23, 19]
  | 10 => ByteArray.mk #[22, 25, 26, 27, 23]
  | 11 => ByteArray.mk #[26, 29, 30, 31, 27]
  | 12 => ByteArray.mk #[0, 16, 3, 13, 2]
  | 13 => ByteArray.mk #[12, 3, 14, 7, 30, 2]
  | 14 => ByteArray.mk #[13, 3, 17, 8, 15, 7]
  | 15 => ByteArray.mk #[1, 31, 7, 14, 8, 19]
  | 16 => ByteArray.mk #[0, 20, 4, 17, 3, 12]
  | 17 => ByteArray.mk #[14, 3, 16, 4, 18, 8]
  | 18 => ByteArray.mk #[17, 4, 21, 9, 19, 8]
  | 19 => ByteArray.mk #[1, 15, 8, 18, 9, 23]
  | 20 => ByteArray.mk #[0, 5, 21, 4, 16]
  | 21 => ByteArray.mk #[18, 4, 20, 5, 22, 9]
  | 22 => ByteArray.mk #[10, 23, 9, 21, 5, 25]
  | 23 => ByteArray.mk #[1, 19, 9, 22, 10, 27]
  | 24 => ByteArray.mk #[0, 32, 28, 6, 25, 5]
  | 25 => ByteArray.mk #[10, 22, 5, 24, 6, 26]
  | 26 => ByteArray.mk #[10, 25, 6, 29, 11, 27]
  | 27 => ByteArray.mk #[1, 23, 10, 26, 11, 31]
  | 28 => ByteArray.mk #[0, 2, 29, 6, 24, 32]
  | 29 => ByteArray.mk #[11, 26, 6, 28, 2, 30]
  | 30 => ByteArray.mk #[11, 29, 2, 13, 7, 31]
  | 31 => ByteArray.mk #[1, 27, 11, 30, 7, 15]
  | 32 => ByteArray.mk #[0, 28, 24]
  | _ => ByteArray.empty

private def threeRows : ℕ → ByteArray
  | 0 => ByteArray.mk #[2, 30, 56, 28, 6, 26, 57, 24, 4, 22, 58, 20]
  | 1 => ByteArray.mk #[21, 23, 25, 27, 29, 31]
  | 2 => ByteArray.mk #[0, 20, 32, 43, 42, 30]
  | 3 => ByteArray.mk #[20, 22, 34, 33, 32]
  | 4 => ByteArray.mk #[0, 24, 36, 35, 34, 22]
  | 5 => ByteArray.mk #[24, 26, 38, 37, 36]
  | 6 => ByteArray.mk #[0, 28, 40, 39, 38, 26]
  | 7 => ByteArray.mk #[28, 30, 42, 41, 40]
  | 8 => ByteArray.mk #[32, 33, 44, 55, 54, 43]
  | 9 => ByteArray.mk #[33, 34, 35, 46, 45, 44]
  | 10 => ByteArray.mk #[35, 36, 37, 48, 47, 46]
  | 11 => ByteArray.mk #[37, 38, 39, 50, 49, 48]
  | 12 => ByteArray.mk #[39, 40, 41, 52, 51, 50]
  | 13 => ByteArray.mk #[41, 42, 43, 54, 53, 52]
  | 14 => ByteArray.mk #[21, 31, 55, 44, 45]
  | 15 => ByteArray.mk #[21, 45, 46, 47, 23]
  | 16 => ByteArray.mk #[23, 47, 48, 49, 25]
  | 17 => ByteArray.mk #[25, 49, 50, 51, 27]
  | 18 => ByteArray.mk #[27, 51, 52, 53, 29]
  | 19 => ByteArray.mk #[29, 53, 54, 55, 31]
  | 20 => ByteArray.mk #[0, 58, 22, 3, 32, 2]
  | 21 => ByteArray.mk #[1, 31, 14, 45, 15, 23]
  | 22 => ByteArray.mk #[0, 4, 34, 3, 20, 58]
  | 23 => ByteArray.mk #[1, 21, 15, 47, 16, 25]
  | 24 => ByteArray.mk #[0, 57, 26, 5, 36, 4]
  | 25 => ByteArray.mk #[1, 23, 16, 49, 17, 27]
  | 26 => ByteArray.mk #[0, 6, 38, 5, 24, 57]
  | 27 => ByteArray.mk #[1, 25, 17, 51, 18, 29]
  | 28 => ByteArray.mk #[0, 56, 30, 7, 40, 6]
  | 29 => ByteArray.mk #[1, 27, 18, 53, 19, 31]
  | 30 => ByteArray.mk #[0, 2, 42, 7, 28, 56]
  | 31 => ByteArray.mk #[1, 29, 19, 55, 14, 21]
  | 32 => ByteArray.mk #[2, 20, 3, 33, 8, 43]
  | 33 => ByteArray.mk #[3, 34, 9, 44, 8, 32]
  | 34 => ByteArray.mk #[22, 4, 35, 9, 33, 3]
  | 35 => ByteArray.mk #[10, 46, 9, 34, 4, 36]
  | 36 => ByteArray.mk #[10, 35, 4, 24, 5, 37]
  | 37 => ByteArray.mk #[10, 36, 5, 38, 11, 48]
  | 38 => ByteArray.mk #[11, 37, 5, 26, 6, 39]
  | 39 => ByteArray.mk #[11, 38, 6, 40, 12, 50]
  | 40 => ByteArray.mk #[12, 39, 6, 28, 7, 41]
  | 41 => ByteArray.mk #[12, 40, 7, 42, 13, 52]
  | 42 => ByteArray.mk #[13, 41, 7, 30, 2, 43]
  | 43 => ByteArray.mk #[13, 42, 2, 32, 8, 54]
  | 44 => ByteArray.mk #[14, 55, 8, 33, 9, 45]
  | 45 => ByteArray.mk #[14, 44, 9, 46, 15, 21]
  | 46 => ByteArray.mk #[10, 47, 15, 45, 9, 35]
  | 47 => ByteArray.mk #[10, 48, 16, 23, 15, 46]
  | 48 => ByteArray.mk #[10, 37, 11, 49, 16, 47]
  | 49 => ByteArray.mk #[11, 50, 17, 25, 16, 48]
  | 50 => ByteArray.mk #[11, 39, 12, 51, 17, 49]
  | 51 => ByteArray.mk #[12, 52, 18, 27, 17, 50]
  | 52 => ByteArray.mk #[12, 41, 13, 53, 18, 51]
  | 53 => ByteArray.mk #[13, 54, 19, 29, 18, 52]
  | 54 => ByteArray.mk #[13, 43, 8, 55, 19, 53]
  | 55 => ByteArray.mk #[14, 31, 19, 54, 8, 44]
  | 56 => ByteArray.mk #[0, 30, 28]
  | 57 => ByteArray.mk #[0, 26, 24]
  | 58 => ByteArray.mk #[0, 22, 20]
  | _ => ByteArray.empty

def bytes : Bool → ℕ → ByteArray
  | false => oneRows
  | true => threeRows

def star (three : Bool) (v : V three) : List (V three) :=
  (bytes three v.val).data.toList.map (fun b =>
    ⟨b.toNat % size three,Nat.mod_lt _ (by cases three <;> decide)⟩)

def mainParentBytes : Bool → ByteArray
  | false => ByteArray.mk #[0, 31, 0, 12, 16, 0, 28, 13, 17, 21, 25, 29, 0, 12, 3, 14, 0, 16, 4,
      18, 0, 20, 5, 22, 0, 24, 6, 26, 0, 28, 2, 30, 0]
  | true => ByteArray.mk #[0, 31, 0, 20, 0, 26, 0, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52,
      54, 0, 45, 0, 47, 0, 49, 0, 51, 0, 53, 0, 55, 20, 3, 4, 4, 24, 38,
      6, 6, 28, 42, 2, 2, 33, 9, 35, 10, 37, 11, 39, 12, 13, 13, 43, 8, 0,
      0, 0]

def mainRankBytes : Bool → ByteArray
  | false => ByteArray.mk #[0, 4, 1, 2, 2, 1, 2, 3, 3, 3, 3, 3, 1, 2, 3, 4, 1, 2, 3,
      4, 1, 2, 2, 3, 1, 2, 3, 4, 1, 2, 2, 3, 1]
  | true => ByteArray.mk #[0, 6, 1, 2, 1, 2, 1, 2, 3, 3, 3, 3, 3, 3, 5, 4, 5, 4, 5,
      4, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 2, 3, 2, 2, 2, 3,
      2, 2, 2, 3, 2, 2, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 3, 4, 1,
      1, 1]

def outsideParentBytes : Bool → ByteArray
  | false => ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 18, 19,
      15, 0, 22, 25, 27, 0, 26, 29, 31, 0, 30, 13, 30, 0]
  | true => ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 31, 0, 21, 0, 27, 0, 29, 0, 53, 0, 55, 0, 0, 35, 46, 37, 38,
      39, 40, 41, 42, 43, 32, 55, 44, 45, 46, 37, 50, 39, 52, 41, 54, 43, 54, 0,
      0, 0]

def outsideRankBytes : Bool → ByteArray
  | false => ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 5,
      4, 0, 6, 5, 4, 0, 4, 3, 3, 0, 2, 1, 2, 0]
  | true => ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 5, 0, 6, 0, 6, 0, 5, 0, 4, 0, 4, 0, 0, 8, 7, 8, 7,
      6, 5, 4, 3, 2, 1, 4, 5, 6, 7, 8, 7, 6, 5, 4, 3, 2, 3, 0,
      0, 0]


private def value (three : Bool) (b : ByteArray) (v : V three) : V three :=
  ⟨(b.data.getD v.val 0).toNat % size three,Nat.mod_lt _ (by cases three <;> decide)⟩

private def mainParent (three : Bool) (v : V three) : V three :=
  value three (mainParentBytes three) v
private def mainRank (three : Bool) (v : V three) : ℕ :=
  (mainRankBytes three).data.getD v.val 0 |>.toNat
private def outsideParent (three : Bool) (v : V three) : V three :=
  value three (outsideParentBytes three) v
private def outsideRank (three : Bool) (v : V three) : ℕ :=
  (outsideRankBytes three).data.getD v.val 0 |>.toNat

def boundaryPort : (three : Bool) → V three
  | false => 12
  | true => 20

def closing : (three : Bool) → V three
  | false => 13
  | true => 32

def seed : (three : Bool) → V three
  | false => 14
  | true => 33

def ears : (three : Bool) → Finset (V three)
  | false => {32}
  | true => {56, 57, 58}

def corners : (three : Bool) → Finset (V three)
  | false => Finset.Icc 1 11
  | true => Finset.Icc 1 19

def phaseOne : (three : Bool) → Finset (V three)
  | false => {12, 20, 24}
  | true => {20, 24, 28}

def discardedDartTarget : (three : Bool) → V three
  | false => 15
  | true => 21

def oneCorner : (three : Bool) → V three
  | false => 1
  | true => 1

instance (three : Bool) : NeZero (size three) := ⟨by cases three <;> decide⟩

def core (three : Bool) : V three := 0
def removed (three : Bool) : Finset (V three) := corners three ∪ ears three

private theorem symmetric (three : Bool) :
    ∀ u v : V three, v ∈ star three u → u ∈ star three v := by
  cases three <;> decide +kernel

private theorem loopless (three : Bool) : ∀ v : V three, v ∉ star three v := by
  cases three <;> decide +kernel

private theorem nodup (three : Bool) : ∀ v : V three, (star three v).Nodup := by
  cases three <;> decide +kernel

def graph (three : Bool) := FiniteStarRotation.graph (star three) (symmetric three) (loopless three)
instance (three : Bool) : DecidableRel (graph three).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ star _ _))

private theorem steps (three : Bool) : FiniteStarRotation.Steps (star three) := by
  cases three <;> unfold FiniteStarRotation.Steps <;> decide +kernel

private theorem root_adj (three : Bool) : (graph three).Adj (core three) (boundaryPort three) := by
  cases three <;> decide +kernel

def outer (three : Bool) : (graph three).Dart := ⟨(core three,boundaryPort three),root_adj three⟩
def rotation (three : Bool) :=
  FiniteStarRotation.rotation (star three) (symmetric three) (loopless three)
    (steps three) (outer three)

private theorem mainDescending (three : Bool) : ∀ v : V three, v ≠ core three →
    mainParent three v ∈ star three v ∧
      mainRank three (mainParent three v) < mainRank three v := by
  cases three <;> decide +kernel

private theorem reaches (three : Bool) : ∀ u : V three, (star three u).all (fun v =>
    (star three u).all (fun w => decide (FiniteStarRotation.walk (star three) u
      (((star three u).idxOf w + (star three u).length - (star three u).idxOf v) %
        (star three u).length) v = w))) = true := by
  cases three <;> decide +kernel

private theorem degree_length (three : Bool) (v : V three) :
    (graph three).degree v = (star three v).length :=
  FiniteStarRotation.degree_eq_length (star three) (symmetric three) (loopless three)
    (nodup three) v

private theorem dart_count (three : Bool) : Fintype.card (graph three).Dart =
    if three then 342 else 186 := by
  rw [(graph three).dart_card_eq_sum_degrees]
  simp only [degree_length]
  cases three <;> decide +kernel

theorem sphere (three : Bool) : SphericalSixStarSupply.Sphere (graph three) (rotation three) :=
  TriangularRotationSphere.of_dart_count (rotation three)
    (by cases three <;> unfold Triangular <;> decide +kernel)
    (FiniteStarRotation.connected (star three) (symmetric three) (loopless three)
      (core three) (mainParent three) (mainRank three) (mainDescending three))
    (FiniteStarRotation.cyclic (star three) (symmetric three) (loopless three) (steps three)
      (outer three) (reaches three))
    (by
      change Fintype.card (graph three).Dart + 12 = 6 * Fintype.card (V three)
      rw [dart_count]
      cases three <;> decide +kernel)

private theorem core_kept (three : Bool) : core three ∉ removed three := by cases three <;> decide
private theorem independent (three : Bool) :
    ∀ x ∈ removed three, ∀ y ∈ removed three, y ∉ star three x := by
  cases three <;> decide +kernel

private theorem degree_six (three : Bool) : ∀ v : V three, v ∉ removed three → v ≠ core three →
    (star three v).length ≤ 6 := by cases three <;> decide +kernel

private theorem face_cover (three : Bool) : ∀ u v : V three, v ∈ star three u →
    u ∉ removed three → u ≠ core three → v ∉ removed three → v ≠ core three →
    FiniteStarRotation.next (star three) u v ∈ removed three ∨
      FiniteStarRotation.next (star three) u v = core three := by cases three <;> decide +kernel

private theorem phase_valid (three : Bool) :
    ∀ u v : V three, u ∉ removed three → v ∉ removed three →
      u ∈ star three (core three) → v ∈ star three (core three) → v ∈ star three u →
      decide (u ∈ phaseOne three) ≠ decide (v ∈ phaseOne three) := by
  cases three <;> decide +kernel

private def outside (three : Bool) (v : V three) : Prop :=
  v ∉ removed three ∧ v ≠ core three ∧ v ∉ star three (core three)

private instance (three : Bool) (v : V three) : Decidable (outside three v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem exteriorDescending (three : Bool) : ∀ v : V three,
    outside three v → v ≠ seed three → v ≠ closing three →
    outside three (outsideParent three v) ∧ outsideParent three v ≠ seed three ∧
    outsideParent three v ∈ star three v ∧
    outsideRank three (outsideParent three v) < outsideRank three v := by
  cases three <;> decide +kernel

private theorem seed_contact (three : Bool) : ∀ v : V three,
    v ∉ removed three → v ≠ core three → v ∈ star three (seed three) →
      v ∉ star three (core three) := by cases three <;> decide +kernel

private theorem outside_seed (three : Bool) : outside three (seed three) := by
  cases three <;> decide +kernel

private theorem outside_closing (three : Bool) : outside three (closing three) := by
  cases three <;> decide +kernel

private theorem boundary_kept (three : Bool) :
    boundaryPort three ∉ removed three ∧ boundaryPort three ≠ core three := by
  cases three <;> decide +kernel

private theorem two_contacts (three : Bool) :
    boundaryPort three ∈ star three (closing three) ∧ seed three ∈ star three (closing three) ∧
      closing three ≠ seed three := by cases three <;> decide +kernel

noncomputable section
attribute [local instance] Classical.propDecidable

variable (three : Bool)

local notation "G" => graph three
local notation "D" => removed three
local notation "c" => core three
local notation "H" => exterior (graph three) (core three) (removed three)
local notation "I" => interior (graph three) (core three) (removed three)

private def a : Retained c D := ⟨boundaryPort three,boundary_kept three⟩
private def b : Retained c D := ⟨seed three,(outside_seed three).1,(outside_seed three).2.1⟩
private def r : Retained c D :=
  ⟨closing three,(outside_closing three).1,(outside_closing three).2.1⟩

private theorem mem_interior (v : Retained c D) : v ∈ I ↔ outside three v.val := by
  change v ∈ Finset.univ.filter (fun w : Retained c D => w ∉ rim G c D) ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (v.val ∉ star three c) ↔ _
  exact ⟨fun h => ⟨v.property.1,v.property.2,h⟩,fun h => h.2.2⟩

private theorem r_ne_b : r three ≠ b three := fun eq =>
  (two_contacts three).2.2 (congrArg Subtype.val eq)

private def exteriorRoot : {v : Retained c D // v ∈ I ∧ v ≠ b three} :=
  ⟨r three,(mem_interior three _).mpr (outside_closing three),r_ne_b three⟩

private theorem exterior_connected :
    ((H).induce {v | v ∈ I ∧ v ≠ b three}).Connected := by
  let W := {v : Retained c D // v ∈ I ∧ v ≠ b three}
  let J := (H).induce {v | v ∈ I ∧ v ≠ b three}
  let up (v : W) : W := if eq : v.val.val = closing three then exteriorRoot three else by
    have away : v.val.val ≠ seed three := fun same => v.property.2 (Subtype.ext same)
    have down := exteriorDescending three v.val.val
      ((mem_interior three v.val).mp v.property.1) away eq
    exact ⟨⟨outsideParent three v.val.val,down.1.1,down.1.2.1⟩,
      (mem_interior three _).mpr down.1,fun same => down.2.1 (congrArg Subtype.val same)⟩
  apply RankedGraphConnectivity.connected J (exteriorRoot three) up
    (fun v => outsideRank three v.val.val)
  intro v diff
  have eq : v.val.val ≠ closing three := fun same => diff (Subtype.ext (Subtype.ext same))
  have away : v.val.val ≠ seed three := fun same => v.property.2 (Subtype.ext same)
  have down := exteriorDescending three v.val.val
    ((mem_interior three v.val).mp v.property.1) away eq
  simp only [up,dite_eq_right eq]
  exact ⟨down.2.2.1,down.2.2.2⟩

def frame : Frame G c D where
  core_kept := core_kept three
  independent := independent three
  deleted_dart := by
    have edge : (G).Adj (oneCorner three) (discardedDartTarget three) := by
      cases three <;> decide +kernel
    refine ⟨⟨(oneCorner three,discardedDartTarget three),edge⟩,?_⟩
    change oneCorner three ∈ removed three
    cases three <;> decide +kernel
  degree_bound := FaceCentreRimSupply.subcubic G (rotation three) c D (by
    intro d source target
    have h := face_cover three d.fst d.snd d.adj source.1 source.2 target.1 target.2
    exact fun no => h.elim no.1 no.2) (by
    intro v retained
    exact ((G).degree_instance_independent v _ _).trans_le
      ((degree_length three v).trans_le (degree_six three v retained.1 retained.2)))
  bipartite := by
    let B := rim G c D
    let tag (v : B) : Fin 2 := if v.val.val ∈ phaseOne three then 1 else 0
    refine ⟨.mk tag ?_⟩
    intro u v edge eq
    apply phase_valid three u.val.val v.val.val u.val.property.1 v.val.property.1
      u.property v.property edge
    by_cases hu : u.val.val ∈ phaseOne three <;> by_cases hv : v.val.val ∈ phaseOne three
    · simp [hu,hv]
    · simp [tag,hu,hv] at eq
    · simp [tag,hu,hv] at eq
    · simp [hu,hv]
  boundaryVertex := a three
  closingVertex := r three
  seed := b three
  boundary_mem := root_adj three
  closing_interior := (mem_interior three _).mpr (outside_closing three)
  seed_interior := (mem_interior three _).mpr (outside_seed three)
  seed_internal v edge := (mem_interior three _).mpr
    ⟨v.property.1,v.property.2,seed_contact three v.val v.property.1 v.property.2 edge⟩
  boundary_edge := (two_contacts three).1
  seed_edge := (two_contacts three).2.1
  connected := exterior_connected three

theorem colourable : (graph three).Colorable 4 := SubcubicRimColouring.colourable (frame three)

theorem reduces :
    Nat.card (keptGraph (graph three) (removed three)).Dart < Nat.card (graph three).Dart ∧
      (keptGraph (graph three) (removed three)).Colorable 3 :=
  ⟨strict_darts (frame three),retained_colouring (frame three)⟩

abbrev map := (rotation three).toRotationSystem

theorem ear_set : threes (map three) c = ears three := by
  have listed : ∀ v : V three, v ≠ c ∧ (star three v).length = 3 ↔ v ∈ ears three := by
    cases three <;> decide +kernel
  ext v
  have same := EulerianSimpleColouring.degree G (rotation three) v
  change degree (map three) v = _ at same
  simp only [threes,Finset.mem_filter,Finset.mem_univ,true_and,same]
  rw [(G).degree_instance_independent v _ _,degree_length]
  exact listed v

theorem ear_deletion : Nonempty (NativeEarBatch.Form (map three) (threes (map three) c)) := by
  have geom := ofSimple (rotation three) (sphere three)
  apply NativeEarBatch.supplied (map three) (threes (map three) c) geom
  · intro v member
    exact (Finset.mem_filter.mp member).2.2
  · rw [ear_set]
    intro u hu v hv
    rw [EulerianSimpleColouring.primal]
    exact independent three u (Finset.mem_union.mpr (Or.inr hu))
      v (Finset.mem_union.mpr (Or.inr hv))

theorem no_midpoint (F : NativeEarBatch.Form (map three) (threes (map three) c)) :
    ¬ NativeEarMidpointContinuation.Restored (map three) c F := by
  intro restored
  have size := NativeEarMidpointContinuation.child_size (map three) c F restored
  have faceCount := MidpointSubdivision.spherical_darts F.map F.geometry
  have loss := F.dart_count
  change Fintype.card F.map.D + 6 * (threes (map three) c).card =
    Fintype.card (graph three).Dart at loss
  have earCount := congrArg Finset.card (ear_set three)
  rw [dart_count] at loss
  cases three
  · have count : (ears false).card = 1 := by decide
    rw [count] at earCount
    change Fintype.card F.map.D + 6 * (threes (map false) (core false)).card = 186 at loss
    omega
  · have count : (ears true).card = 3 := by decide
    rw [count] at earCount
    change Fintype.card F.map.D + 6 * (threes (map true) (core true)).card = 342 at loss
    omega

end
end FourColor.FewEarSubcubicExamples
