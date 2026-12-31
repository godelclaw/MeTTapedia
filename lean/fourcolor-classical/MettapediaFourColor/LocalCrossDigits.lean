import MettapediaFourColor.LocalCrossHooks

/-!
# Six pairs of directed paths up to reversing the permutation

For an involution the earlier alternating paths already suffice. A
nontrivial three-cycle through 0 or a four-cycle is forced along the
listed paths. Reversing a permutation just exchanges the two inputs
after changing names.
-/
namespace FourColor.Augment.Local.Port.Door.Twins
open SimpleGraph
set_option backward.isDefEq.respectTransparency false

def rev (f : C → C) := f = ![2,0,1,3] ∨ f = ![3,0,2,1] ∨ f = ![3,1,0,2] ∨
  f = ![3,0,1,2] ∨ f = ![2,0,3,1] ∨ f = ![3,2,0,1]

private theorem possibilities (a b c d : C) (h : a ≠ b) (j : a ≠ c) (k : a ≠ d)
    (x : b ≠ c) (y : b ≠ d) (z : c ≠ d) :
    let f := ![a,b,c,d]
    a = 0 ∨ (∀ i, f (f i) = i) ∨ six f ∨ rev f := by
  revert a b c d
  unfold six rev
  decide

private theorem back (σ : Perm) {p : C → C} (h : (σ : C → C) = p)
    (q : C → C) (r : ∀ i, p (q i) = i) : (σ.symm : C → C) = q := by
  funext i
  exact σ.symm_apply_eq.mpr (by rw [h]; exact (r i).symm)

theorem possibilities_of (σ : Perm) :
    σ 0 = 0 ∨ Function.Involutive σ ∨ six σ ∨ six σ.symm := by
  have eq : ![σ 0,σ 1,σ 2,σ 3] = (σ : C → C) := by
    funext i
    fin_cases i <;> rfl
  have h := possibilities (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  simp only [eq] at h
  rcases h with m|m|m|m
  · exact .inl m
  · exact .inr (.inl m)
  · exact .inr (.inr (.inl m))
  refine .inr (.inr (.inr ?_))
  rcases m with k|k|k|k|k|k
  · exact .inl (back σ k _ (by decide))
  · exact .inr (.inl (back σ k _ (by decide)))
  · exact .inr (.inr (.inl (back σ k _ (by decide))))
  · exact .inr (.inr (.inr (.inl (back σ k _ (by decide)))))
  · exact .inr (.inr (.inr (.inr (.inl (back σ k _ (by decide))))))
  exact .inr (.inr (.inr (.inr (.inr (back σ k _ (by decide))))))

def first : Reading := ![0,0,1,2,1,2,1,2,0,3,2,1,3,0,3,3]
def other : Reading := ![0,0,1,2,1,3,1,2,0,3,3,1,2,0,2,3]

def Stuck (p : Reading) :=
  ∀ (f : C → C), six f → ∀ r, ApartOn r → Half p r f → r 0 = r 1

theorem stuck₁ : Stuck first := by
  intro f h r ok m
  have a : first 0 = first 1 := rfl
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact confirm ok a m [2,5,1] [6,5,8,2,3,0] (by decide)
  · exact confirm ok a m [2,12,13,11,14,1] [11,14,0] (by decide)
  · exact confirm ok a m [10,14,1] [5,12,13,10,14,0] (by decide)
  · exact confirm ok a m [2,10,14,1] [6,7,9,8,2,10,14,0] (by decide)
  · exact confirm ok a m [2,12,5,1] [6,9,3,0] (by decide)
  exact confirm ok a m [3,4,9,8,5,11,14,1] [5,11,14,0] (by decide)

theorem stuck₂ : Stuck other := by
  intro f h r ok m
  have a : other 0 = other 1 := rfl
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact confirm ok a m [4,7,1] [11,14,0] (by decide)
  · exact confirm ok a m [2,5,1] [6,5,8,2,10,0] (by decide)
  · exact confirm ok a m [14,10,13,12,5,1] [14,10,0] (by decide)
  · exact confirm ok a m [2,12,5,1] [11,12,10,0] (by decide)
  · exact confirm ok a m [4,9,7,1] [6,9,3,0] (by decide)
  exact confirm ok a m [3,2,5,1] [7,6,5,8,3,2,10,0] (by decide)

end FourColor.Augment.Local.Port.Door.Twins
