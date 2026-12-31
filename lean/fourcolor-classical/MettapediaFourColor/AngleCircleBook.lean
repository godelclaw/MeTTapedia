import MettapediaFourColor.AngleCircleLink

/-!
# A finite record of tests for completing the two triangular faces
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/-- Number the first round in which a directed pair disappears, or
give it zero if it remains. The search for these numbers is separate
from their verification. -/
abbrev Record := List (ℕ × ℕ)

inductive Book where
  | empty
  | node (key : ℕ) (line : Record) (left right : Book)
  deriving Inhabited

def Book.get : Book → ℕ → Record
  | .empty, _ => []
  | .node k l a b, i => if i < k then a.get i else if k < i then b.get i else l

def alive (t b : ℕ) := b == 0 || decide (t ≤ b)

/-- A clockwise and an anticlockwise step at the source. -/
structure Moves where
  go : ℕ → ℕ
  back : ℕ → ℕ

abbrev Graph := List (ℕ × List ℕ)

/-- For an edge from x to y, try every third corner z at x and
check that the same corner can serve y. -/
def face (g : Moves) (B : Book) (x y t : ℕ) : Bool :=
  let targets := B.get (g.back y)
  (B.get (g.go x)).any fun p =>
    alive t p.2 && targets.any (fun q => q.1 == g.go p.1 && alive t q.2)

/-- A deletion is justified by a missing triangular face at its
numbered round. Bound the total number of rounds by n. -/
def explains (g : Moves) (B : Book) (n x y t : ℕ) :=
  t == 0 || (decide (t ≤ n) && (!face g B x y t || !face g B y x t))

def covers (B : Book) (x : ℕ) (targets : List ℕ) :=
  targets.all fun y => (B.get x).any (fun p => p.1 == y)

def checked (g : Moves) (B : Book) (n x : ℕ) :=
  (B.get x).all fun p => explains g B n x p.1 p.2

def certified (g : Moves) (B : Book) (n : ℕ) (Γ : Graph) :=
  Γ.all fun r => covers B r.1 r.2 && checked g B n r.1

def Listed (Γ : Graph) (x y : ℕ) := ∃ r, (x,r) ∈ Γ ∧ y ∈ r
def Witness (B : Book) (t x y : ℕ) :=
  ∃ k, (y,k) ∈ B.get x ∧ alive t k

variable {g : Moves} {B : Book} {n a b : ℕ} {Γ : Graph}

theorem certify (ok : certified g B n Γ) (seen : Listed Γ a b) :
    Witness B 1 a b ∧ checked g B n a := by
  obtain ⟨r,h,e⟩ := seen
  have b := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (a,r) h)
  obtain ⟨⟨y,k⟩,m,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp b.1 _ e)
  simp only [beq_iff_eq] at q
  exact ⟨⟨k,q ▸ m,by simp [alive];omega⟩,b.2⟩

theorem down {t u b : ℕ} (h : alive u b) (le : t ≤ u) : alive t b := by
  simp [alive] at h ⊢
  omega

theorem present {c t u : ℕ} (s : Witness B u (g.go a) c)
    (r : Witness B u (g.back b) (g.go c)) (le : t ≤ u) : face g B a b t := by
  obtain ⟨k,h,v⟩ := s
  obtain ⟨j,l,w⟩ := r
  exact List.any_eq_true.mpr ⟨(c,k),h,Bool.and_eq_true_iff.mpr ⟨down v le,
    List.any_eq_true.mpr ⟨(_,j),l,Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,down w le⟩⟩⟩⟩

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
