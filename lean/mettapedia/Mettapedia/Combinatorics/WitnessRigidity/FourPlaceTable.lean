import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcBorder

/-!
# The 24 permutations and their anchored squares and faces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

abbrev Letter := Fin 4
abbrev Point := Fin 24
abbrev Index := Fin 18

/-- Lexicographic order, with the identity first. -/
def row : Point → Letter → Letter :=
  ![![0,1,2,3],
    ![0,1,3,2],
    ![0,2,1,3],
    ![0,2,3,1],
    ![0,3,1,2],
    ![0,3,2,1],
    ![1,0,2,3],
    ![1,0,3,2],
    ![1,2,0,3],
    ![1,2,3,0],
    ![1,3,0,2],
    ![1,3,2,0],
    ![2,0,1,3],
    ![2,0,3,1],
    ![2,1,0,3],
    ![2,1,3,0],
    ![2,3,0,1],
    ![2,3,1,0],
    ![3,0,1,2],
    ![3,0,2,1],
    ![3,1,0,2],
    ![3,1,2,0],
    ![3,2,0,1],
    ![3,2,1,0]]

def inv : Point → Point := ![0,1,2,4,3,5,6,7,12,18,13,19,8,10,14,20,16,22,9,11,15,21,17,23]

theorem inverses : ∀ i j, row (inv i) (row i j) = j ∧ row i (row (inv i) j) = j := by
  decide +kernel

def perm (i : Point) : Perm Letter where
  toFun := row i
  invFun := row (inv i)
  left_inv j := (inverses i j).1
  right_inv j := (inverses i j).2

theorem anchor : perm 0 = 1 := Equiv.ext (by decide +kernel)

theorem onto : Function.Surjective perm := by
  suffices Function.Bijective perm from this.2
  rw [Fintype.bijective_iff_injective_and_card]
  have sep : ∀ i j, (∀ a, row i a = row j a) → i = j := by decide +kernel
  exact ⟨fun i j eq => sep i j (fun a => DFunLike.congr_fun eq a),by
    rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]; decide⟩

def quad : Index → Point × Point × Point × Point :=
  ![(0,6,1,7),
    (2,12,3,13),
    (4,18,5,19),
    (8,14,9,15),
    (10,20,11,21),
    (16,22,17,23),
    (0,14,5,16),
    (1,20,3,22),
    (2,8,4,10),
    (6,12,11,17),
    (7,18,9,23),
    (13,19,15,21),
    (0,21,2,23),
    (1,15,4,17),
    (3,9,5,11),
    (6,19,8,22),
    (7,13,10,16),
    (12,18,14,20)]

def six : Letter → Point × Point × Point × Point × Point × Point :=
  ![(0,3,4,1,2,5),
    (0,15,20,1,14,21),
    (0,11,19,5,6,21),
    (0,8,12,2,6,14)]

def test (u : Point → Bool) (i : Index) :=
  let (a,b,c,d) := quad i
  Pairs (u a) (u b) (u c) (u d)

def fixed (u : Point → Bool) (i : Letter) :=
  let (a,b,c,d,e,f) := six i
  u a = true ∧ u b = true ∧ u c = true ∧ u d = true ∧ u e = true ∧ u f = true

def Suffices (s : Finset Index) :=
  ∀ u : Point → Bool, u 0 = true → (∀ i ∈ s, test u i) → ∃ j, fixed u j

def chosen : Finset Index := {0,3,4,5,6,7,8,9,12,13,14,15}

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
