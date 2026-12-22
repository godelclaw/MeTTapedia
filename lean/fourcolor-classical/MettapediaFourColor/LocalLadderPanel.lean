import MettapediaFourColor.LocalLadderWall

/-! The two sides of the rails agree, including at the four tips. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem adjacent_rays {i j : J k} (a : i.val + 1 = j.val) :
    prev (ray false j) = ray false i ∧ prev (ray true i) = ray true j := by
  constructor <;> apply Fin.ext <;>
    simp only [prev,ray,ite_true,Bool.false_eq_true,ite_false] <;> split_ifs <;> omega

theorem ends (k : ℕ) :
    prev (ray false (first k)) = ray true (first k) ∧
    prev (ray true (last k)) = ray false (last k) := by
  have := wide k
  constructor <;> apply Fin.ext <;>
    simp only [prev,ray,ite_true,Bool.false_eq_true,ite_false,first,last] <;>
    first | omega | split_ifs <;> omega

theorem face_centre (b q : Bool) (x : X k) :
    sides (post b q x) 1 = (taken b q x,before b q x) := by
  cases q <;> simp [sides,mark,post,step,clockwise]

theorem face_first (b q : Bool) (x : X k) (v : x.val = 0) :
    sides (post b q x) 0 = (roof b (ray q (first k)),roof b (prev (ray q (first k)))) := by
  have e := adjacent_rays (i := first k) (j := mid x) (by simp only [first,mid]; omega)
  cases q <;>
    simp [sides,mark,post,step,clockwise,panel,before,taken,e.1,e.2,(ends k).1,v,
      -Fin.val_eq_zero_iff]

theorem face_last (b q : Bool) (x : X k) (v : x.val + 3 = m k) :
    sides (post b q x) 2 = (roof b (ray q (last k)),roof b (prev (ray q (last k)))) := by
  have := wide k
  have z : x.val ≠ 0 := by omega
  have e := adjacent_rays (i := mid x) (j := last k) (by simp only [mid,last]; omega)
  cases q <;>
    simp [sides,mark,post,step,clockwise,panel,before,taken,e.1,e.2,(ends k).2,v,z,
      -Fin.val_eq_zero_iff]

theorem face_socket (b q : Bool) (i : J k) :
    sides (post b q (socket i)) (slot i) = (roof b (ray q i),roof b (prev (ray q i))) := by
  have := wide k
  by_cases z : i.val = 0
  · rw [slot,ite_eq_left z,face_first b q _ (by simp only [socket]; omega),
      show i = first k from Fin.ext z]
  by_cases v : i.val+1 = m k
  · rw [slot,ite_eq_right z,ite_eq_left v,face_last b q _ (by simp only [socket]; omega),
      show i = last k from Fin.ext (by simp only [last]; omega)]
  have t : mid (socket i) = i := Fin.ext (by simp only [mid,socket]; omega)
  rw [slot,ite_eq_right z,ite_eq_right v,face_centre,taken,before,t]

theorem face_tie (b q : Bool) (y : Y k) :
    sides (tie b q y) 0 = (sides (post b q (lo y)) 2).swap ∧
    sides (tie b q y) 2 = (sides (post b q (hi y)) 0).swap ∧
    sides (tie b q y) 1 = (sides (tie b (!q) y) 1).swap := by
  have e := adjacent_rays (i := mid (lo y)) (j := mid (hi y)) rfl
  cases q <;>
    simp [sides,mark,post,tie,step,clockwise,before,taken,e.1,e.2]

end
end FourColor.Augment.Local.Ladder
