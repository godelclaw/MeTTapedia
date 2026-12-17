import MettapediaFourColor.LocalHelixRun

/-! # Nine joins with freely repeatable four-step loops -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

private theorem row01 (i j : ℕ) :
    Pieces 0 (0+4*i) (1+4*j) := by
  refine ⟨(0,1),(0,1),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,1,3,2,0,1]) (by decide +kernel))
      (Can.word (u := [0,1]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [0,1,2,3,0,1]) (by decide +kernel))
      (Can.word (u := [0,1,2]) (by decide +kernel)) j

private theorem row03 (i j : ℕ) :
    Pieces 0 (0+4*i) (3+4*j) := by
  refine ⟨(0,2),(0,2),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,2,3,1,0,2]) (by decide +kernel))
      (Can.word (u := [0,2]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [0,2,3,1,0,2]) (by decide +kernel))
      (Can.word (u := [0,2,3,1,0]) (by decide +kernel)) j

private theorem row16 (i j : ℕ) :
    Pieces 1 (1+4*i) (6+4*j) := by
  refine ⟨(0,1),(1,2),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,1,2,3,0,1]) (by decide +kernel))
      (Can.word (u := [0,1,2]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [1,2,0,3,1,2]) (by decide +kernel))
      (Can.word (u := [1,2,0,3,2,0,1,2]) (by decide +kernel)) j

private theorem row52 (i : ℕ) :
    Pieces 1 (5+4*i) 2 := by
  refine ⟨(0,3),(0,2),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,3,2,1,0,3]) (by decide +kernel))
      (Can.word (u := [0,3,2,1,3,0,2]) (by decide +kernel)) i
  exact (Can.word (u := [0,2,1,3]) (by decide +kernel))

private theorem row14 (i j : ℕ) :
    Pieces 1 (1+4*i) (4+4*j) := by
  refine ⟨(0,1),(1,2),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,1,2,3,0,1]) (by decide +kernel))
      (Can.word (u := [0,1,2]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [1,2,0,3,1,2]) (by decide +kernel))
      (Can.word (u := [1,2,0,3,1,2]) (by decide +kernel)) j

private theorem row21 (i j : ℕ) :
    Pieces 0 (2+4*i) (1+4*j) := by
  refine ⟨(0,3),(2,1),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,3,2,1,0,3]) (by decide +kernel))
      (Can.word (u := [0,3,2,1]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [2,1,0,3,2,1]) (by decide +kernel))
      (Can.word (u := [2,1,3]) (by decide +kernel)) j

private theorem row23 (i j : ℕ) :
    Pieces 0 (2+4*i) (3+4*j) := by
  refine ⟨(0,1),(2,0),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,1,2,3,0,1]) (by decide +kernel))
      (Can.word (u := [0,1,2,0]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [2,0,3,1,2,0]) (by decide +kernel))
      (Can.word (u := [2,0,3,1,2]) (by decide +kernel)) j

private theorem row32 (i j : ℕ) :
    Pieces 1 (3+4*i) (2+4*j) := by
  refine ⟨(0,1),(0,3),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,1,2,3,0,1]) (by decide +kernel))
      (Can.word (u := [0,1,2,0,3]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [0,3,1,2,0,3]) (by decide +kernel))
      (Can.word (u := [0,3,1,2]) (by decide +kernel)) j

private theorem row34 (i j : ℕ) :
    Pieces 1 (3+4*i) (4+4*j) := by
  refine ⟨(0,2),(1,0),rfl,by decide,?_,?_⟩
  · exact Can.repeat_four (Can.word (u := [0,2,3,1,0,2]) (by decide +kernel))
      (Can.word (u := [0,2,3,1,0]) (by decide +kernel)) i
  exact Can.repeat_four (Can.word (u := [1,0,2,3,1,0]) (by decide +kernel))
      (Can.word (u := [1,0,2,3,1,0]) (by decide +kernel)) j

theorem nine (odd : (r + s) % 2 = 1) (len : 5 ≤ r + s) (pos : 0 < s) : Pieces (r%2) r s := by
  have move (x y i j : ℕ) (h : Pieces (x%2) (x+4*i) (y+4*j))
      (a : r = x+4*i) (b : s = y+4*j) : Pieces (r%2) r s := by
    rwa [a,b,show (x+4*i)%2=x%2 by omega]
  by_cases a : r%4 = 0
  · by_cases b : s%4 = 1
    · exact move 0 1 (r/4) (s/4) (row01 _ _) (by omega) (by omega)
    exact move 0 3 (r/4) (s/4) (row03 _ _) (by omega) (by omega)
  by_cases b : r%4 = 1
  · by_cases c : s%4 = 0
    · exact move 1 4 (r/4) (s/4-1) (row14 _ _) (by omega) (by omega)
    by_cases k : s = 2
    · exact move 5 2 (r/4-1) 0 (row52 _) (by omega) (by omega)
    exact move 1 6 (r/4) (s/4-1) (row16 _ _) (by omega) (by omega)
  by_cases c : r%4 = 2
  · by_cases q : s%4 = 1
    · exact move 2 1 (r/4) (s/4) (row21 _ _) (by omega) (by omega)
    exact move 2 3 (r/4) (s/4) (row23 _ _) (by omega) (by omega)
  by_cases q : s%4 = 2
  · exact move 3 2 (r/4) (s/4) (row32 _ _) (by omega) (by omega)
  exact move 3 4 (r/4) (s/4-1) (row34 _ _) (by omega) (by omega)

end FourColor.Augment.Local.Helix
