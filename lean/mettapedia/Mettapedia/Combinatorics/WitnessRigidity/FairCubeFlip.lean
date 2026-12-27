import Mettapedia.Combinatorics.WitnessRigidity.JointTestEvent

/-!
# Reading a pair of hidden binary vectors one coordinate at a time
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

abbrev Vec (I : Type*) := I → Bool
abbrev Table (I : Type*) := Vec I → Vec I → ℝ

def blank : Vec I := fun _ => false
def diff (x y : Vec I) : Vec I := fun i => xor (x i) (y i)
def flip (i : I) (x : Vec I) : Vec I := fun k => if k = i then !x k else x k

theorem flip_at (i : I) (x : Vec I) : flip i x i = !x i := by simp [flip]
theorem flip_else {i j : I} (h : j ≠ i) (x : Vec I) : flip i x j = x j := ite_eq_right h

@[simp] theorem twice (i : I) (x : Vec I) : flip i (flip i x) = x := by
  ext j
  by_cases h : j = i <;> simp [flip,h]

theorem cancel (x y : Vec I) : diff x (diff x y) = y := by
  ext i
  simp [diff]

theorem exchange (x y : Vec I) : diff x y = diff y x := by
  ext i
  exact Bool.xor_comm _ _

def translate (x : Vec I) : Vec I ≃ Vec I :=
  ⟨diff x,diff x,cancel x,cancel x⟩

def toggle (i : I) : Vec I ≃ Vec I :=
  ⟨flip i,flip i,twice i,twice i⟩

theorem diff_flip (i : I) (x d : Vec I) :
    diff (flip i x) d = flip i (diff x d) := by
  ext j
  by_cases he : j = i
  · subst j
    simp [diff,flip]
  simp [diff,flip,he]

theorem same (i : I) (x y : Vec I) :
    diff (flip i x) (flip i y) = diff x y := by
  rw [diff_flip,exchange x,diff_flip,twice,exchange]

theorem blank_left (x : Vec I) : diff blank x = x := by ext; simp [blank,diff]

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
