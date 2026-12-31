import Mathlib.Combinatorics.SimpleGraph.Hasse
import MettapediaFourColor.LocalDoorNative

/-!
# An unbounded family of connected examples

Take either one pole or two rails and a path with a positive even
number of edges in each of the two quadrilaterals. There is a locked
starting assignment, obtained by alternating 3 and 0 along the path.
The lock theorem and the five rounds hold for every such start.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
open Node Place
variable {A B V : Type} {D : Panel A} {E : Panel B}

structure Ready (D : Panel A) : Prop extends Cap D where
  start : ∃ p, D 0 0 1 2 p

theorem plain : Ready Pole := ⟨pole,fun _ => 3,by unfold Pole; decide⟩

theorem bipartite {G : SimpleGraph V} {s t : V} (walk : Even G s t) (h : s ≠ t)
    (b : V → Bool) (edges : ∀ ⦃i j⦄, G.Adj i j → b i ≠ b j) (a : b s) (c : b t) :
    Ready (Band G s t) := by
  let p : Place V → C
    | left => 2
    | right => 1
    | peg i => if b i then 3 else 0
  refine ⟨band walk h,p,by simp [p],by simp [p],by simp [p],by simp [p],?_,?_,?_,?_,?_,?_⟩
  · simp [p,a]
  · simp [p,a]
  · simp [p,c]
  · simp [p,c]
  · intro i
    cases z : b i <;> simp [p,z]
  intro i j ij
  have := edges ij
  cases u : b i <;> cases v : b j <;> simp_all [p]

def Strip (n : ℕ) := Band (pathGraph (2 * n + 3)) 0 ⟨2 * n + 2,by omega⟩

theorem walk_even {k m : ℕ} (h : 2 * m < k + 1) :
    Even (pathGraph (k + 1)) 0 ⟨2 * m,h⟩ := by
  induction m with
  | zero => exact .here
  | succ m ih =>
    refine .push (j := ⟨2 * m+1,by omega⟩) (ih (by omega)) ?_ ?_
    · exact pathGraph_adj.mpr (.inl rfl)
    exact pathGraph_adj.mpr (.inl rfl)

theorem strip (n : ℕ) : Ready (Strip n) := by
  apply bipartite (walk_even (k := 2 * n + 2) (m := n+1) (by omega)) (by simp)
    (fun i => decide (i.val % 2 = 0))
  · intro i j h
    rw [pathGraph_adj] at h
    simp
    omega
  · simp
  simp

def strip_net (n : ℕ) : Network (Strip n) :=
  band_net (pathGraph (2 * n + 3)) 0 ⟨2 * n + 2,by omega⟩

def Breaks (H : SimpleGraph V) (x y : V) :=
  (∃ p, Vertex.Proper H p ∧ p x = p y) ∧
  ∀ p, Vertex.Proper H p → p x = p y →
    (∀ q, Vertex.Route H p q → q x = q y) ∧ Rounds H x y 5 p

theorem breaks (d : Network D) (e : Network E) (hd : Ready D) (he : Ready E) :
    Breaks (graph d e) (axis 0) (axis 1) := by
  obtain ⟨u,n⟩ := hd.start
  obtain ⟨v,s⟩ := he.start
  let w : Field A B := ⟨fixed,u,v⟩
  have h : Valid D E w := ⟨by change Core fixed; unfold Core; decide,n,s⟩
  have r : Realised d e := ⟨w.all,(layout_iff d e w.all).mpr h⟩
  exact ⟨⟨w.ink,(read_iff r).mpr (by simpa),rfl⟩,fun p good eq =>
    ⟨fun _ a => locked hd.toCap he.toCap r good eq a,unlock hd.toCap he.toCap r good⟩⟩

theorem two_poles : Breaks (graph pole_net pole_net) (axis 0) (axis 1) :=
  breaks _ _ plain plain

theorem one_strip (n : ℕ) : Breaks (graph (strip_net n) pole_net) (axis 0) (axis 1) :=
  breaks _ _ (strip n) plain

theorem two_strips (m n : ℕ) :
    Breaks (graph (strip_net m) (strip_net n)) (axis 0) (axis 1) :=
  breaks _ _ (strip m) (strip n)

end FourColor.Augment.Local.Port.Door
