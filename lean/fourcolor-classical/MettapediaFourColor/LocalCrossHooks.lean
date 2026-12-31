import MettapediaFourColor.LocalDoorPath

/-!
# One arbitrary palette round can be too weak

Number the ten vertices of the diamond as before. Use the two upper
rails, the first two sites and the last site on that row, then the
last site on the other row. Those are the only six additional sites
needed to witness failure.
-/
namespace FourColor.Augment.Local.Port.Door.Twins
open SimpleGraph
set_option backward.isDefEq.respectTransparency false

abbrev Hook := Fin 16
abbrev Reading := Hook → C

def wire : List (Hook × Hook) :=
  [(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,3),(3,4),(5,6),(6,7),(2,5),
   (4,7),(8,9),(8,2),(8,3),(8,5),(8,6),(9,3),(9,4),(9,6),(9,7),
   (10,0),(10,2),(11,1),(11,5),(12,2),(12,5),(14,0),(14,1),
   (10,12),(11,12),(10,13),(11,13),(10,14),(11,14),(12,13),(15,0),(15,1)]

def ApartOn (r : Reading) := ∀ g ∈ wire, r g.1 ≠ r g.2

def edge (i j : Hook) := decide ((i,j) ∈ wire ∨ (j,i) ∈ wire)

def lead (p : Reading) (f : C → C) (i j : Hook) : List Hook → Bool
  | [] => decide (i = j)
  | k :: ks => edge i k && (f (p i) == p k) && lead p f k j ks

def Half (p r : Reading) (f : C → C) := ∀ i, r i = p i ∨ r i = f (p i)

theorem force {p r : Reading} {f : C → C} (h : ApartOn r) (m : Half p r f)
    {i j : Hook} {ks : List Hook} (path : lead p f i j ks) (start : r i = f (p i)) :
    r j = f (p j) := by
  induction ks generalizing i with
  | nil =>
    simp only [lead,decide_eq_true_eq] at path
    exact path ▸ start
  | cons k ks ih =>
    simp only [lead,Bool.and_eq_true,beq_iff_eq,edge,decide_eq_true_eq] at path
    obtain ⟨⟨a,b⟩,w⟩ := path
    apply ih w
    refine (m k).resolve_left fun e => ?_
    have t := (start.trans b).trans e.symm
    rcases a with a | a
    · exact h _ a t
    exact h _ a t.symm

def Pairing (p : Reading) (f : C → C) (a b : List Hook) : Bool :=
  lead p f 0 1 a && lead p f 1 0 b

theorem confirm {p r : Reading} {f : C → C} (ok : ApartOn r)
    (same : p 0 = p 1) (m : Half p r f) (a b : List Hook) (pass : Pairing p f a b) :
    r 0 = r 1 := by
  obtain ⟨first,last⟩ := Bool.and_eq_true _ _ |>.mp pass
  rcases m 0 with u|u
  · rcases m 1 with v|v
    · exact (u.trans same).trans v.symm
    exact ((force ok m last v).trans (congrArg f same)).trans v.symm
  exact (u.trans (congrArg f same)).trans (force ok m first u).symm

def six (f : C → C) :=
  f = ![1,2,0,3] ∨ f = ![1,3,2,0] ∨ f = ![2,1,3,0] ∨
  f = ![1,2,3,0] ∨ f = ![1,3,0,2] ∨ f = ![2,3,1,0]

end FourColor.Augment.Local.Port.Door.Twins
