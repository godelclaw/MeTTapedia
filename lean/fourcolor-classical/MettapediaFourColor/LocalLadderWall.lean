import MettapediaFourColor.LocalLadderMap

/-! The two sides of each meridian follow the most recent rung. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Tag (k : ℕ) := (ℕ × I k) ⊕ (Bool × ℕ)

def gap (t : ℕ) (j : I k) : Tag k :=
  .inl ((if east (t-1) j then t else t-1), j)

theorem gap_silent (t : ℕ) (j : I k) (v : ¬east t j) :
    gap (t+1) j = gap t j := by
  simp only [gap,Nat.add_sub_cancel,v,ite_false]
  congr 2
  split <;> unfold east at * <;> omega

theorem gap_rung (t : ℕ) (j : I k) (v : east t j) :
    gap (t+1) j ≠ gap t j := by
  simp only [gap,Nat.add_sub_cancel,v,ite_true,ne_eq,Sum.inl.injEq,Prod.mk.injEq]
  split <;> omega

theorem gap_index {t u : ℕ} {i j : I k} (e : gap t i = gap u j) : i = j :=
  (Prod.mk.inj (Sum.inl.inj e)).2

def roof (b : Bool) (j : I k) : Tag k :=
  if b then gap (h k+1) (swap (next j)) else gap 0 j

theorem roof_inj (b : Bool) : Function.Injective (roof (k := k) b) := by
  intro i j e
  cases b
  · exact gap_index e
  have a : swap (next i) = swap (next j) := gap_index e
  simpa using congrArg (fun z => prev (swap z)) a

def panel (b : Bool) (x : X k) : Tag k :=
  if x.val = 0 then roof b (ray true (first k))
  else if x.val + 3 = m k then roof b (ray false (last k)) else .inr (b,x.val)

def taken (b q : Bool) (x : X k) := roof b (ray q (mid x))
def before (b q : Bool) (x : X k) := roof b (prev (ray q (mid x)))

def mark : V k → T → Tag k
  | .inl (t,j),i =>
    if i = 0 then gap t (prev j)
    else if i = 1 then
      if east t j then gap t j else gap (t.val+1) (prev j)
    else gap (t.val+1) j
  | .inr (.inl (b,q,x)),i =>
    if i = 0 then (if q then panel b x else before b q x)
    else if i = 1 then taken b q x else (if q then before b q x else panel b x)
  | .inr (.inr (b,q,y)),i =>
    if i = 0 then (if q then panel b (lo y) else taken b q (lo y))
    else if i = 1 then (if q then panel b (hi y) else panel b (lo y))
    else if q then taken b q (hi y) else panel b (hi y)

def sides (u : V k) (i : T) : Tag k × Tag k := (mark u i, mark u (i+step u))

theorem face_up (t : Row k) (j : I k) :
    sides (bar t j) 0 = (gap t (prev j),gap t j) := by
  by_cases a : east t j
  · simp [sides,bar,mark,step,clockwise,a]
  simp [sides,bar,mark,step,clockwise,a,gap_silent _ _ a]

theorem face_down (t : Row k) (j : I k) :
    sides (bar t j) 2 = (gap (t.val+1) j,gap (t.val+1) (prev j)) := by
  by_cases a : east t j
  · have u : ¬ east t (prev j) := by simp [east_prev,a]
    simp [sides,bar,mark,step,clockwise,a,gap_silent _ _ u]
  simp [sides,bar,mark,step,clockwise,a]

theorem face_across (t : Row k) (j : I k) (a : east t j) :
    sides (bar t j) 1 = (gap t j,gap (t.val+1) j) ∧
    sides (bar t (next j)) 1 = (gap (t.val+1) j,gap t j) := by
  simp [sides,bar,mark,step,clockwise,a,east_next]

theorem face_end (b : Bool) (j : I k) :
    sides (bar (endAt k b) j) (endSlot b) =
      (roof b (prev (localAt b j)),roof b (localAt b j)) := by
  cases b
  · exact face_up _ _
  rw [show endSlot true = 2 by rfl,face_down]
  simp [endAt,roof,localAt,reverse_next]

end
end FourColor.Augment.Local.Ladder
