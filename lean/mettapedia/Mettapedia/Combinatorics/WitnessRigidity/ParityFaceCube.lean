import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateAllTrees

/-!
# When does naming a dispensable position force the answer?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}

def flip (i : I) (x : I → Bool) (a : I) := if a = i then !(x a) else x a

@[simp] theorem flip_at (i : I) (x : I → Bool) : flip i x i = !(x i) := by
  simp [flip]

theorem flip_away {i a : I} (h : a ≠ i) (x : I → Bool) : flip i x a = x a := by
  simp [flip,h]

@[simp] theorem twice (i : I) (x : I → Bool) : flip i (flip i x) = x := by
  funext a
  by_cases h : a = i <;> simp [flip,h]

theorem commute (i j : I) (x : I → Bool) : flip i (flip j x) = flip j (flip i x) := by
  funext a
  unfold flip
  split_ifs <;> rfl

/-- A position whose reversal preserves the answer. -/
def Safe (f : (I → Bool) → Bool) (x : I → Bool) (i : I) := f x = f (flip i x)

def Value (f : (I → Bool) → Bool) (x : I → Bool) (b : Bool) := f x = b

/-- Two parallel constant edges in a square must have the same color. -/
def Square (f : (I → Bool) → Bool) :=
  ∀ x i j, Safe f x i → Safe f (flip j x) i → Safe f x j

theorem connected [Fintype I] [DecidableEq I] (x : I → Bool) (s : Finset I)
    (h : ∀ y, (∀ a ∈ s, x a = y a) → ∀ i ∉ s, Safe f y i)
    (z : I → Bool) (hz : ∀ a ∈ s, x a = z a) : f x = f z := by
  let D := fun y : I → Bool => univ.filter (fun i => x i ≠ y i)
  suffices hh : ∀ t : Finset I, ∀ y, D y = t → (∀ a ∈ s, x a = y a) → f x = f y from
    hh _ z rfl hz
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro y he _
    have hxy : x = y := by simpa [D,Finset.filter_eq_empty_iff,funext_iff] using he
    rw [hxy]
  | @insert i t hi ih =>
    intro y he hy
    have hn : x i ≠ y i := (mem_filter.mp (show i ∈ D y by simp [he])).2
    have hne : i ∉ s := fun hs => hn (hy i hs)
    have hxi : x i = !(y i) := by cases hx : x i <;> cases hy' : y i <;> simp_all
    have ht : D (flip i y) = t := by
      ext a
      by_cases ha : a = i
      · subst a
        simp [D,hxi,hi]
      have heq : a ∈ D (flip i y) ↔ a ∈ D y := by simp [D,flip_away ha]
      rw [heq,he,mem_insert]
      simp [ha]
    exact (ih _ ht (fun a ha => (hy a ha).trans
      (flip_away (show a ≠ i from fun he => hne (he ▸ ha)) y).symm)).trans (h y hy i hne).symm

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
