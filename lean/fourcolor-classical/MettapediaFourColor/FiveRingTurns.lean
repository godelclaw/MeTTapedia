import MettapediaFourColor.FiveRingFrames

/-!
# Four moves on the two pairs

Keep only four-colour intermediate rings. The coordinates retain the
starting column, the order of the pairs and the order in each pair.
In these coordinates all four moves are permutations. The first step
out of a three-colour ring has just two options in this subrelation.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

abbrev Position := Column × Frame
def moves (long : Bool) : List Position :=
  if long then [(0,2,3,0,1),(0,3,2,0,1)]
  else [(0,3,2,0,1),(2,1,0,2,3),(2,1,0,3,2),(4,2,3,1,0)]

def act (p q : Position) : Position := (p.1+q.1,repaint p.2 q.2)
def out (p : Position) : Word := readAt (shape false p.2) (-p.1)

def options (p : Position) : List Position := (moves false).map (act p)

def reach (long : Bool) : ℕ → List Position
  | 0 => moves long
  | n+1 => ((reach long n).flatMap options).eraseDups

def target : List Position := (List.finRange 5).flatMap fun j =>
  (orders base).map fun q => (j,q)

theorem six : ∀ t, target ⊆ reach t 5 := by decide +kernel

theorem read_read (a : Word) (j k : Column) :
    readAt (readAt a j) k = readAt a (j+k) := by
  funext i; simp [readAt,add_assoc]

@[simp] theorem read_zero (a : Word) : readAt a 0 = a := by
  funext i; simp [readAt]

theorem local_move {t : Bool} {v : Position} (mem : v ∈ moves t) :
    good v.2 ∧ joins (shape t base) (out v) := by
  have all : ∀ s, ∀ w ∈ moves s, good w.2 ∧ joins (shape s base) (out w) := by
    unfold joins rim; decide +kernel
  exact all t v mem

theorem good_action {p q : Frame} (hp : good p) (hq : good q) : good (repaint p q) :=
  ⟨(faithful hp).ne hq.1,(faithful hp).ne hq.2.1,(faithful hp).ne hq.2.2.1,
    (faithful hp).ne hq.2.2.2.1,(faithful hp).ne hq.2.2.2.2.1,(faithful hp).ne hq.2.2.2.2.2⟩

theorem act_out (p v : Position) :
    out (act p v) = readAt (paint p.2 ∘ out v) (-p.1) := by
  unfold out act
  change readAt (shape false (repaint p.2 v.2)) (-(p.1+v.1)) =
    readAt (readAt (paint p.2 ∘ shape false v.2) (-v.1)) (-p.1)
  rw [repaint_shape,read_read,neg_add_rev]

theorem move_sound {p q : Position} (hp : good p.2) (mem : q ∈ options p) :
    good q.2 ∧ joins (out p) (out q) := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨g,ab⟩ := local_move hv
  refine ⟨good_action hp g,?_⟩
  rw [act_out]
  exact (read_joins _).mpr (by
    have e := repaint_joins hp ab
    rw [repaint_shape] at e
    exact e)

end FourColor.FiveRingReturn
