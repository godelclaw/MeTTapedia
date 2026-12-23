import MettapediaFourColor.LocalPortLock
import MettapediaFourColor.LocalChartTest

/-!
# Verifying complete paths and cycles from local data

Name a root for each active component. Equal names along active edges
prevent a partial swap. A descending path to the named root prevents
combining separate components. The colour at a port is read at the
surviving endpoint, so no extra edge can join two ports at the gap.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} {G : SimpleGraph V} {x y i j u v r : V}
  {f h : Sym2 V → Ink} {a : Ink} {d e : V → Fin 3 → Ink} {tag : V → V} {height : V → ℕ}
  {c : Chart G}

def Shows (c : Chart G) (x y : V) (f : Sym2 V → Ink) (d : V → Fin 3 → Ink) :=
  ∀ i, Interior x y i → ∀ t, f s(i,c.port i t) = d i t

def Partition (c : Chart G) (x y : V) (d : V → Fin 3 → Ink) (a : Ink)
    (tag : V → V) (height : V → ℕ) :=
  ∀ i, Interior x y i →
    (∀ t, Interior x y (c.port i t) → d i t ≠ a → tag i = tag (c.port i t)) ∧
    (i = tag i ∨ ∃ t, Interior x y (c.port i t) ∧ d i t ≠ a ∧ height (c.port i t) < height i)

theorem incident (c : Chart G) (i : V) (t : Fin 3) : G.Adj i (c.port i t) :=
  (c.adj _ _).mpr ⟨t,rfl⟩

theorem Partition.exact (z : Partition c x y d a tag height) (w : Shows c x y f d)
    (hi : Interior x y i) (hj : Interior x y j) :
    (strand G x y f a).Reachable i j ↔ tag i = tag j := by
  have flat (u v) (b : (strand G x y f a).Adj u v) : tag u = tag v := by
    obtain ⟨t,rfl⟩ := (c.adj _ _).mp b.2.2.1
    exact (z _ b.1).1 t b.2.1 ((w _ b.1 t).symm.trans_ne b.2.2.2)
  have path (u) (hu : Interior x y u) : (strand G x y f a).Reachable (tag u) u := by
    induction u using WellFounded.induction (measure height).wf with
    | _ u ih =>
      rcases (z u hu).2 with eq|⟨t,ht,act,lt⟩
      · rw [← eq]
      have b : (strand G x y f a).Adj u (c.port u t) :=
        ⟨hu,ht,incident c _ _,(w _ hu _).trans_ne act⟩
      rw [flat _ _ b]
      exact (ih _ lt ht).trans b.symm.reachable
  constructor
  · intro l
    rw [reachable_iff_reflTransGen] at l
    clear hj
    induction l with
    | refl => rfl
    | tail _ b ih => exact ih.trans (flat _ _ b)
  intro eq
  exact (path _ hi).symm.trans (eq.symm ▸ path _ hj)

variable [DecidableEq V]

def Update (x y : V) (d e : V → Fin 3 → Ink) (a : Ink) (r : V) (tag : V → V) :=
  ∀ i, Interior x y i → ∀ t, e i t =
    if tag r = tag i then exchangeInk a (d i t) else d i t

theorem Partition.read (z : Partition c x y d a tag height)
    (w : Shows c x y f d) (m : Change G x y f h a r) (next : Update x y d e a r tag) :
    Shows c x y h e := by
  intro i hi t
  rw [m.read _ hi _ (incident c i t),w i hi t,next i hi t]
  have v := z.exact w m.start hi
  split
  · exact (ite_eq_left (v.mp ‹_›)).symm
  exact (ite_eq_right (mt v.mpr ‹_›)).symm

theorem initial {m n : V → V} (l : Valid G m) (b : Valid G n)
    (check : ∀ i t, d i t = (if m i = c.port i t then 0 else 1,
      if n i = c.port i t then 0 else 1)) :
    Shows c x y (duet (matching m) (matching n)) d := by
  intro i _ t
  have r {q : V → V} (k : Valid G q) (j) : (matching q).Adj i j ↔ q i = j :=
    ⟨fun h => h.1,fun e => e ▸ k.chosen i⟩
  rw [duet_read,check]
  simp only [r l,r b]

/-- Each column is a colouring after one more exchange. The
output carries the whole exterior colouring in the last column. -/
theorem trace {n : ℕ} (d : Fin (n + 1) → V → Fin 3 → Ink)
    (a : Fin n → Ink) (r : Fin n → V) (tag : Fin n → V → V)
    (height : Fin n → V → ℕ) (s : Single G x y f) (w : Shows c x y f (d 0))
    (start : ∀ t, a t ≠ 0 ∧ Interior x y (r t))
    (part : ∀ t, Partition c x y (d t.castSucc) (a t) (tag t) (height t))
    (step : ∀ t, Update x y (d t.castSucc) (d t.succ) (a t) (r t) (tag t)) :
    ∃ h, Walk G x y f h ∧ Shows c x y h (d (Fin.last n)) := by
  suffices all : ∀ i, ∃ h, Walk G x y f h ∧ Shows c x y h (d i) from all _
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨_,.refl,w⟩
  | succ i ih =>
    obtain ⟨_,before,b⟩ := ih
    have m := turn_change (preserved (entry s) before) (start i).1 (start i).2
    exact ⟨_,before.tail ⟨_,_,m⟩,(part i).read b m (step i)⟩

omit [DecidableEq V] in
theorem Shows.finish [Fintype V] [DecidableRel G.Adj]
    (w : Shows c x y h d) (g : Geometry G) (t : Walk G x y f h)
    (i j : V) (k l : Fin 3) (hi : Interior x y i) (hj : Interior x y j)
    (ix : c.port i k = x) (jx : c.port j l = x) (split : d i k ≠ d j l) :
    ¬Locked G x y f := by
  intro stuck
  have b := stuck _ t
  have eq := b.same g (ix ▸ (incident c i k).symm : G.Adj x i) hi.2
    (jx ▸ (incident c j l).symm : G.Adj x j) hj.2
  apply split
  rw [← w _ hi k,← w _ hj l,ix,jx,Sym2.eq_swap (a := i),Sym2.eq_swap (a := j),eq]

instance (x y i : V) : Decidable (Interior x y i) :=
  inferInstanceAs (Decidable (i ≠ x ∧ i ≠ y))

/-- The two bits are the two coordinates of the Klein group. -/
def tone (z : ℕ) : Ink :=
  (if z.testBit 1 then 1 else 0,if z.testBit 0 then 1 else 0)

def swatch {N : ℕ} (p : ℕ) (i : Fin N) (t : Fin 3) : Ink :=
  tone (p >>> (6*i.val + 2*t.val))

def six {N : ℕ} (p : ℕ) (i : Fin N) := (p >>> (6*i.val)) % 64

def index {N : ℕ} [NeZero N] (p : ℕ) (i : Fin N) : Fin N :=
  ⟨six p i % N,Nat.mod_lt _ (NeZero.pos _)⟩

end FourColor.Augment.Local.Port
