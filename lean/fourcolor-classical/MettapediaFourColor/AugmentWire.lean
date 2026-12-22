import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Option

/-!
# Exact matching and sign semantics of a three-wire strip

A token belongs to the arriving end of an edge. A selected edge carries
no bit. Each other edge carries the sign of that vertex. Reading from
the other end reverses a sign. At a cubic vertex exactly one incident
edge is selected and the two other readings agree. Thus these are the
local equations for a perfect matching with bipartite remainder.
-/
namespace FourColor.Augment.Wire

set_option maxSynthPendingDepth 32

abbrev Token := Option Bool

def rev (a : Token) : Token := a.map (!·)

@[simp] theorem reverse (a) : rev (rev a) = a := by cases a <;> simp [rev]

def Node (a b c : Token) : Prop :=
  (a = none ∧ b = c ∧ b ≠ none) ∨ (b = none ∧ a = c ∧ a ≠ none) ∨
    (c = none ∧ a = b ∧ a ≠ none)

def Fits (a b : Token) : Prop :=
  (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none) ∨ (a = b ∧ a ≠ none)

def bar (a b : Token) : Token := if a = none then rev b else if b = none then a else none

def down (a b : Token) : Token := if a = none then rev b else b

/-- Two occupied ports cannot both face the same bar. With two
equal signs, the bar must be occupied. The remaining cases force the
bar to take the unique live sign. -/
theorem row {a b h u v : Token} (fit : Fits a b)
    (l : Node a h u) (r : Node b (rev h) v) :
    h = bar a b ∧ u = down a b ∧ v = down b a := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rcases h with _|(_|_) <;>
    simp_all [Node, Fits, rev, bar, down, eq_comm]

structure Tile where
  top : Token
  bottom : Token
  left : Token
  right : Token

/-- The four actual corners, ordered upper left, upper right, lower
left, lower right. The output readings are taken at the next vertices. -/
def Tile.Legal (t : Tile) (a b c d : Token) : Prop :=
  Node a t.top t.left ∧ Node b (rev t.top) t.right ∧
  Node (rev t.left) t.bottom (rev c) ∧ Node (rev t.right) (rev t.bottom) (rev d)

def tile (a b : Token) : Tile := ⟨bar a b, rev (bar a b), down a b, down b a⟩

theorem construct : ∀ a b, Fits a b → (tile a b).Legal a b a b := by
  unfold Fits Tile.Legal Node
  decide +kernel

theorem force {a b c d : Token} {t : Tile} (f : Fits a b)
    (e : t.Legal a b c d) : c = a ∧ d = b ∧ t = tile a b := by
  obtain ⟨l,r,s,z⟩ := e
  obtain ⟨ht,hl,hr⟩ := row f l r
  rw [hl] at s
  rw [hr] at z
  have next : ∀ x y, Fits x y →
      Fits (rev (down x y)) (rev (down y x)) ∧
      bar (rev (down x y)) (rev (down y x)) = rev (bar x y) ∧
      down (rev (down x y)) (rev (down y x)) = rev x ∧
      down (rev (down y x)) (rev (down x y)) = rev y := by
    unfold Fits
    decide +kernel
  obtain ⟨g,eq,lc,rd⟩ := next a b f
  obtain ⟨hb,hc,hd⟩ := row g s z
  rw [eq] at hb
  rw [lc] at hc
  rw [rd] at hd
  refine ⟨by simpa using congrArg rev hc,by simpa using congrArg rev hd,?_⟩
  cases t
  simp_all [tile]

/-- At the left cap the three internal edges are read cyclically.
At the other cap all three outside readings are reversed. -/
def Cap (a b c : Token) :=
  ∃ x y z, Node (rev a) x (rev z) ∧ Node (rev b) y (rev x) ∧ Node (rev c) z (rev y)

def Ready (a b c : Token) :=
  ∃ s : Bool, (a = none ∧ b = some s ∧ c = some s) ∨
    (a = some s ∧ b = none ∧ c = some s) ∨ (a = some s ∧ b = some s ∧ c = none)

set_option maxHeartbeats 800000 in
-- Expand the three internal cap edges for each boundary reading.
theorem cap : ∀ a b c, Cap a b c ↔ Ready a b c := by
  have cases (p : Token → Prop) : (∃ x, p x) ↔ p none ∨ p (some true) ∨ p (some false) := by
    constructor
    · rintro ⟨_|(_|_),h⟩ <;> tauto
    rintro (h|h|h) <;> exact ⟨_,h⟩
  have lemmaCap : ∀ a b c, Cap a b c ↔ Ready a b c := by
    intro a b c
    unfold Cap Ready
    simp only [cases, Bool.exists_bool]
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rcases c with _|(_|_) <;>
      simp [Node, rev]
  exact lemmaCap

/-- A block uses the wire pairs 01, 02, 12. The intermediate tokens are
actual readings on the three connecting edges. -/
structure Block where
  ab : Tile
  ac : Tile
  bc : Tile
  u : Token
  v : Token
  w : Token

def Block.Legal (p : Block) (a b c d e f : Token) : Prop :=
  p.ab.Legal a b p.u p.v ∧ p.ac.Legal p.u c d p.w ∧ p.bc.Legal p.v p.w e f

def block (a b c : Token) : Block :=
  ⟨tile a b, tile a c, tile b c, a, b, c⟩

theorem pairs {a b c} (r : Ready a b c) : Fits a b ∧ Fits a c ∧ Fits b c := by
  obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := r <;> simp [Fits]

/-- Every solution has the same matching and sign data inside the block. -/
theorem local_iff {p : Block} {a b c d e f} (r : Ready a b c) :
    p.Legal a b c d e f ↔ d = a ∧ e = b ∧ f = c ∧ p = block a b c := by
  obtain ⟨ab,ac,bc⟩ := pairs r
  constructor
  · rintro ⟨h,i,j⟩
    obtain ⟨u,v,x⟩ := force ab h
    rw [u] at i
    obtain ⟨hd,w,y⟩ := force ac i
    rw [v,w] at j
    obtain ⟨he,hf,z⟩ := force bc j
    refine ⟨hd,he,hf,?_⟩
    cases p
    simp_all [block]
  rintro ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨construct _ _ ab,construct _ _ ac,construct _ _ bc⟩

/-- Relative to an initial matching using both verticals, the difference
on this square is the isolated alternating circuit of its four sides.
No edge leaving the tile can occur in either matching. -/
def Tile.turn (t : Tile) : ℕ :=
  if t.top = none ∧ t.bottom = none ∧ t.left ≠ none ∧ t.right ≠ none then 1 else 0

def Block.turns (p : Block) := p.ab.turn + p.ac.turn + p.bc.turn

theorem one_turn {a b c} (r : Ready a b c) : (block a b c).turns = 1 := by
  obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := r <;>
    simp [block, Block.turns, tile, Tile.turn, down, rev, bar]

/-- The two caps face each other. Each step existentially binds the
entire next triple at once. -/
def Run : List Block → Token → Token → Token → Prop
  | [], a, b, c => Cap (rev a) (rev b) (rev c)
  | p :: ps, a, b, c => ∃ d e f, p.Legal a b c d e f ∧ Run ps d e f

theorem exact_run {a b c} (r : Ready a b c) (ps : List Block) :
    Run ps a b c ↔ ps = List.replicate ps.length (block a b c) := by
  induction ps with
  | nil =>
    simp only [Run, cap, List.length_nil, List.replicate_zero, iff_true]
    obtain ⟨s,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := r <;>
      exact ⟨!s, by simp [rev]⟩
  | cons p ps ih =>
    rw [Run, List.length_cons, List.replicate_succ, List.cons.injEq]
    constructor
    · rintro ⟨d,e,f,l,k⟩
      obtain ⟨rfl,rfl,rfl,h⟩ := (local_iff r).mp l
      exact ⟨h,ih.mp k⟩
    rintro ⟨h,k⟩
    exact ⟨_,_,_,(local_iff r).mpr ⟨rfl,rfl,rfl,h⟩,ih.mpr k⟩

def Solution (ps : List Block) := ∃ a b c, Cap a b c ∧ Run ps a b c

theorem fill (n : ℕ) :
    Solution (List.replicate n (block (some false) none (some false))) := by
  have r : Ready (some false) none (some false) := ⟨false,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
  exact ⟨_,_,_,(cap _ _ _).mpr r,(exact_run r _).mpr (by simp)⟩

theorem necessary {ps} (h : Solution ps) : (ps.map Block.turns).sum = ps.length := by
  obtain ⟨a,b,c,k,g⟩ := h
  have r := (cap a b c).mp k
  conv => lhs; rw [(exact_run r ps).mp g]
  simp [List.map_replicate,one_turn r]

theorem unbounded (k : ℕ) : ∃ ps, Solution ps ∧
    ∀ qs, Solution qs → qs.length = ps.length → k < (qs.map Block.turns).sum := by
  refine ⟨_,fill (k+1),fun qs h e => ?_⟩
  rw [necessary h,e,List.length_replicate]
  exact Nat.lt_succ_self _

end FourColor.Augment.Wire
