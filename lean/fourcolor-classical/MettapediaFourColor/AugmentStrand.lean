import MettapediaFourColor.AugmentWire

/-!
# Changes of phase on a single suppressed strand

Read the signs along the long strand of the three-wire example. In the
initial remainder they alternate. Equal consecutive signs in a completion
therefore count changes of phase. Each twelve-vertex segment borrows two
vertices from its predecessor and two from its successor, using the caps
at the ends.
-/
namespace FourColor.Augment.Wire

/-- At most one of two incident edges can be selected. -/
def read (x y : Token) : Bool := x.getD (y.getD false)

theorem read_node {x y z} (h : Node x y z) :
    (x = none ∨ x = some (read x y)) ∧ (y = none ∨ y = some (read x y)) ∧
    (z = none ∨ z = some (read x y)) := by
  rcases x with _|x <;> rcases y with _|y <;> rcases z with _|z <;> simp_all [Node, read]

abbrev Pair := Bool × Bool

def Tile.high (t : Tile) : Pair := (read t.left t.top,read t.right (rev t.top))
def Tile.low (t : Tile) : Pair := (read (rev t.left) t.bottom,read (rev t.right) (rev t.bottom))

/-- The two cap signs on wires a,b. The third wire goes to the short loop. -/
def Ends (a b c : Token) (e : Pair) :=
  ∃ x y z, Node (rev a) x (rev z) ∧ Node (rev b) y (rev x) ∧
    Node (rev c) z (rev y) ∧ e = (read (rev a) x, read (rev b) y)

theorem Ends.cap {a b c e} (h : Ends a b c e) : Cap a b c := by
  obtain ⟨x,y,z,k,l,m,_⟩ := h
  exact ⟨x,y,z,k,l,m⟩

/-- A triangle and the facing row of the next square have opposite signs. -/
theorem facing {a b c e} (h : Ends a b c e) : e = (tile a b).low := by
  have r := (cap a b c).mp h.cap
  obtain ⟨x,y,z,k,l,m,rfl⟩ := h
  obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := r <;>
    cases s <;> rcases x with _|(_|_) <;> rcases y with _|(_|_) <;>
      simp_all [Node,rev,read,Tile.low,tile,bar,down]

theorem back {a b c e} (h : Ends (rev a) (rev b) (rev c) e) (r : Ready a b c) :
    e = (tile a b).high := by
  rw [facing h]
  obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := r <;> cases s <;> rfl

/-- Follow the old remainder through the strip. A segment visits the
upper row of 02 in reverse, the lower row of 01, the upper row of 12
and the lower row of 02 in reverse. -/
def segment (l : Pair) (p : Block) (r : Pair) : List Bool :=
  [l.1,l.2,p.ac.high.2,p.ac.high.1,p.ab.low.1,p.ab.low.2,
    p.bc.high.1,p.bc.high.2,p.ac.low.2,p.ac.low.1,r.1,r.2]

def strand (l r : Pair) : List Block → List Bool
  | [] => []
  | p :: ps =>
    let next := (ps.head?.map fun t => t.ab.high).getD r
    segment l p next ++ strand p.bc.low r ps

def changes : Option Bool → List Bool → ℕ
  | _, [] => 0
  | prev, x :: xs => (if prev = some x then 1 else 0) + changes (some x) xs

theorem append (xs ys : List Bool) (start : Option Bool) :
    changes start (xs ++ ys) =
      changes start xs + changes (xs.getLast?.or start) ys := by
  induction xs generalizing start with
  | nil => simp [changes]
  | cons x xs ih =>
    rw [List.cons_append,changes,ih,changes,add_assoc]
    cases xs <;> simp [List.getLast?_eq_some_getLast]

private theorem two {a b c} (r : Ready a b c) (prev : Option Bool)
    (ok : prev = none ∨ prev = some (tile a b).high.2) :
    changes prev (segment (tile b c).low (block a b c) (tile a b).high) = 2 := by
  rcases ok with rfl|rfl <;>
    obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := r <;> cases s <;> rfl

theorem repeat_changes {a b c} (r : Ready a b c) (n : ℕ) (prev : Option Bool)
    (ok : prev = none ∨ prev = some (tile a b).high.2) :
    changes prev (strand (tile b c).low (tile a b).high
      (List.replicate n (block a b c))) = 2 * n := by
  induction n generalizing prev with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, strand]
    have eq : ((List.replicate n (block a b c)).head?.map fun t => t.ab.high).getD
        (tile a b).high = (tile a b).high := by cases n <;> rfl
    simp only [eq]
    rw [append,two r prev ok]
    have step := ih (some (tile a b).high.2) (.inr rfl)
    rw [Nat.mul_succ,add_comm]
    exact congrArg (· + 2) step

/-- Exact, for every solution. The two loops at the ends are excluded
from this count. The middle strand alone has unboundedly many changes. -/
theorem forced_changes {a b c l r ps}
    (left : Ends b c a l) (right : Ends (rev a) (rev b) (rev c) r)
    (sol : Run ps a b c) :
    changes none (strand l r ps) = 2 * ps.length := by
  have ready := (cap b c a).mp left.cap
  have h : Ready a b c := by
    obtain ⟨s,k⟩ := ready
    exact ⟨s,by tauto⟩
  rw [facing left,back right h]
  conv => lhs; rw [(exact_run h ps).mp sol]
  exact repeat_changes h ps.length _ (.inl rfl)

/-- With the two outer ports free in the initial matching, the long
strand begins at wire 0 and ends at wire 2. Only the first and last
readings change. -/
private theorem internal_cost {a b c} (ready : Ready a b c) (n : ℕ) :
    changes (some (tile a b).high.2) (strand (tile b c).low (tile a c).high
      (List.replicate (n+1) (block a b c))) =
    2*n + changes (some (tile a b).high.2)
      (segment (tile b c).low (block a b c) (tile a c).high) := by
  induction n with
  | zero => simp only [Nat.mul_zero,Nat.zero_add]; rfl
  | succ n ih =>
    rw [List.replicate_succ, strand]
    have eq : ((List.replicate (n+1) (block a b c)).head?.map fun t => t.ab.high).getD
        (tile a c).high = (tile a b).high := by rw [List.replicate_succ]; rfl
    simp only [eq]
    rw [append,two ready _ (.inr rfl)]
    change 2 + changes (some (tile a b).high.2)
      (strand (tile b c).low (tile a c).high (List.replicate (n+1) (block a b c))) = _
    rw [ih]
    omega

theorem outer_changes {a b c l r ps}
    (left : Ends a c b l) (right : Ends (rev a) (rev c) (rev b) r)
    (sol : Run ps a b c) (n : ℕ) (len : ps.length = n + 2) :
    changes none (strand l r ps) = 2 * n + (if b = none then 6 else 3) := by
  have ready := (cap a c b).mp left.cap
  have h : Ready a b c := by
    obtain ⟨s,k⟩ := ready
    exact ⟨s,by tauto⟩
  rw [facing left,back right ready,(exact_run h ps).mp sol,len,List.replicate_succ,strand]
  have eq : ((List.replicate (n+1) (block a b c)).head?.map fun t => t.ab.high).getD
      (tile a c).high = (tile a b).high := by rw [List.replicate_succ]; rfl
  simp only [eq]
  rw [append]
  change changes none (segment (tile a c).low (block a b c) (tile a b).high) +
    changes (some (tile a b).high.2)
      (strand (tile b c).low (tile a c).high (List.replicate (n+1) (block a b c))) = _
  rw [internal_cost h n,add_left_comm]
  congr 1
  obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := h <;> cases s <;> rfl

end FourColor.Augment.Wire

namespace FourColor.Augment.Wire

/-- An incoming edge with unequal final signs cannot be one of the
edges cut by the change-of-phase mask. -/
def outsideCut (e : Token) (x y : Bool) : ℕ :=
  if e = none ∧ x ≠ y then 1 else 0

def Block.internal (p : Block) : ℕ :=
  outsideCut p.u p.ab.low.1 p.ac.high.1 +
  outsideCut p.v p.ab.low.2 p.bc.high.1 +
  outsideCut p.w p.ac.low.2 p.bc.high.2

def across (a b c : Token) (l r : Bool × Bool × Bool) : ℕ :=
  outsideCut a l.1 r.1 + outsideCut b l.2.1 r.2.1 + outsideCut c l.2.2 r.2.2

def Block.top (p : Block) := (p.ab.high.1,p.ab.high.2,p.ac.high.2)
def Block.bottom (p : Block) := (p.ac.low.1,p.bc.low.1,p.bc.low.2)

/-- The three edges inside the block and the three to the next block
each contribute exactly one new edge off the phase cut. -/
theorem one_each {a b c} (r : Ready a b c) :
    (block a b c).internal = 1 ∧
    across a b c (block a b c).bottom (block a b c).top = 1 := by
  obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := r <;>
    cases s <;> exact ⟨rfl,rfl⟩

/-- Even a cut with no limit on its complexity misses at least one
selected wire per block. All these wires were outside the old matching. -/
theorem beyond_cut {ps} (h : Solution ps) :
    (ps.map Block.internal).sum = ps.length ∧ (ps.map Block.turns).sum = ps.length := by
  refine ⟨?_, necessary h⟩
  obtain ⟨a,b,c,k,g⟩ := h
  have r := (cap a b c).mp k
  conv => lhs; rw [(exact_run r ps).mp g]
  simp [List.map_replicate,(one_each r).1]

end FourColor.Augment.Wire
