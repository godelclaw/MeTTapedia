import MettapediaFourColor.AngleCircleRotate

/-!
# Agreement at both ends and both corners of an edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/-- The two centres and the two neighbouring words alongside the
edge must match simultaneously. The side words rotate once when
the same edge is read from the opposite end. -/
def tuple (a b c d : ℕ) := a + radix * (b + radix * (c + radix * d))
def tag (a : ℕ) := tuple (top a) (firstAt a) (lastAt a) (secondAt a)
def mirror (a : ℕ) :=
  tuple (firstAt a) (top a) (next (secondAt a)) (prev (lastAt a))

def across (V : Book) (a : ℕ) := (a,kept V (mirror a))

def borders (D V : Book) : Graph := (allLabels D).map (across V)

variable {D V : Book} {x y : Halo}

theorem shared (g : Good x) (h : Good y) (e : together turnWord x y) :
    mirror (mark x) = tag (mark y) := by
  rw [mirror,tag,top_mark g,top_mark h,first_mark g,first_mark h,
    second_mark g,second_mark h,(last_data g).2,(last_data h).2,
    next_code (here g 1),prev_code (here g (-1)),e.2.2.2,e.2.2.1,e.1,e.2.1]

def indexed (V : Book) (v : ℕ) := (kept V (tag v)).contains v

theorem halos (e : base.extend.pairs x y) :
    Good x ∧ Good y ∧ together turnWord x y :=
  ⟨⟨e.1.1,e.2.1⟩,⟨e.1.2.1,e.2.2⟩,e.1.2.2⟩

theorem border_rep (ok : certified rootMoves D 9 starts)
    (all : (allLabels D).all (indexed V)) :
    Represents travel (borders D V) base.extend mark := by
  constructor
  · intro x y h
    obtain ⟨u,v,both⟩ := halos h
    have mem := List.all_eq_true.mp all _ (v.listed ok)
    refine ⟨_,List.mem_map.mpr ⟨_,u.listed ok,rfl⟩,?_⟩
    rw [shared u v both]
    exact List.contains_iff_mem.mp mem
  · exact fun h => ⟨(ahead_mark (halos h).1).symm,(behind_mark (halos h).1).symm⟩
  · exact fun h => ⟨(ahead_mark (halos h).2.1).symm,(behind_mark (halos h).2.1).symm⟩

namespace Search

def view (xs : List ℕ) : Book :=
  fromRows <| xs.foldl (fun u x =>
    let k := tag x
    let l := u.getD k []
    if l.any (fun p => p.1 == x) then u else u.insert k ((x,0)::l)) ({} : Ledger)

def layers : Book × Book :=
  let D := forecast rootMoves starts 9
  let xs := allLabels D
  let V := view xs
  (V,forecast travel (xs.map (across V)) 19)

end Search

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
