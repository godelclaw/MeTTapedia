import MettapediaFourColor.LocalPortPairedLaw
import MettapediaFourColor.LocalPortMomentMass

/-!
# Realising a chain of pairs in a graph

The two sites of a pair are joined to each other, to a hub and to
a side vertex. Any additional neighbours off the path have the
colour of the hub. The hub and side vertices may be shared across
pairs. The result retains every colour off the path.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Packs (spare avoids)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
structure Tile (W : Type) where
  u : W
  v : W
  h : W
  x : W

variable {W : Type} {G : SimpleGraph W} {I : W → Prop} {p q : W → Ink}
  {a b : W} {t : Tile W} {s : List (Tile W)}

def sites : List (Tile W) → List W
  | [] => []
  | t::ts => t.u :: t.v :: sites ts

def front (b : W) : List (Tile W) → W
  | [] => b
  | t::_ => t.u

def guards (p : W → Ink) (t : Tile W) : Pair := (p t.h,p t.x)
def inks (q : W → Ink) (t : Tile W) : Pair := (q t.u,q t.v)

structure Socket (G : SimpleGraph W) (I : W → Prop) (p : W → Ink)
    (a b : W) (t : Tile W) : Prop where
  start : G.Adj a t.u
  joined : G.Adj t.u t.v
  hu : G.Adj t.u t.h
  hv : G.Adj t.v t.h
  xu : G.Adj t.u t.x
  xv : G.Adj t.v t.x
  hub : ¬ I t.h
  side : ¬ I t.x
  left : ∀ z, G.Adj t.u z → z = a ∨ z = t.v ∨ z = t.x ∨ (¬ I z ∧ p z = p t.h)
  right : ∀ z, G.Adj t.v z → z = t.u ∨ z = b ∨ z = t.x ∨ (¬ I z ∧ p z = p t.h)

inductive Wiring (G : SimpleGraph W) (I : W → Prop) (p : W → Ink) :
    W → List (Tile W) → W → Prop
  | nil {a b : W} : G.Adj a b → Wiring G I p a [] b
  | cons {t : Tile W} {ts : List (Tile W)} {a b : W} : Socket G I p a (front b ts) t →
      Wiring G I p t.v ts b → Wiring G I p a (t::ts) b

def Agrees (I : W → Prop) (p q : W → Ink) := ∀ i, ¬ I i → q i = p i

theorem member (m : t ∈ s) : t.u ∈ sites s ∧ t.v ∈ sites s := by
  induction s with
  | nil => simp at m
  | cons x s ih =>
    rcases List.mem_cons.mp m with rfl|e
    · simp [sites]
    obtain ⟨i,j⟩ := ih e
    exact ⟨.tail _ (.tail _ i),.tail _ (.tail _ j)⟩

theorem write (p : W → Ink) {r : List Pair} (d : (sites s).Nodup)
    (len : s.length = r.length) :
    ∃ q, Agrees (· ∈ sites s) p q ∧ s.map (inks q) = r := by
  induction s generalizing r with
  | nil =>
    have : r = [] := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨p,fun _ _ => rfl,this.symm⟩
  | cons t s ih =>
    cases r with
    | nil => simp at len
    | cons y r =>
      simp only [sites,List.nodup_cons,List.mem_cons,not_or] at d
      obtain ⟨f,g⟩ := d
      obtain ⟨q,h,e⟩ := ih g.2 (Nat.succ.inj len)
      let w := fun i => if i = t.u then y.1 else if i = t.v then y.2 else q i
      have tail : s.map (inks w) = s.map (inks q) := by
        apply List.map_congr_left
        intro j m
        obtain ⟨i,k⟩ := member m
        have z (x) (u : x ∈ sites s) : w x = q x := by
          have a : x ≠ t.u := fun h => f.2 (h ▸ u)
          have b : x ≠ t.v := fun h => g.1 (h ▸ u)
          simp [w,a,b]
        exact Prod.ext (z _ i) (z _ k)
      refine ⟨w,?_,?_⟩
      · intro i hi
        simp only [sites,List.mem_cons,not_or] at hi
        simpa [w,hi.1,hi.2.1] using h i hi.2.2
      · rw [List.map_cons,tail,e]
        simp [inks,w,Ne.symm f.1]

theorem length (a b : Ink) (s : List Pair) : s.length = (paint a s b).length := by
  induction s generalizing a with
  | nil => rfl
  | cons g s ih => exact congrArg Nat.succ (ih (choose g a b).2)

theorem Wiring.read (w : Wiring G I p a s b) (agree : Agrees I p q)
    (proper : Vertex.Proper G q) :
    Paint (q a) (s.map (guards p)) (q b) (s.map (inks q)) := by
  induction w with
  | nil e => exact .nil (proper e)
  | @cons t s a b x _ ih =>
    refine .cons ?_ ih
    simp only [Step,Free,guards,inks,← agree _ x.hub,← agree _ x.side]
    exact ⟨proper x.start,⟨proper x.hu,proper x.xu⟩,proper x.joined,proper x.hv,proper x.xv⟩

theorem Wiring.check (w : Wiring G I p a s b) (agree : Agrees I p q)
    (col : Paint (q a) (s.map (guards p)) (q b) (s.map (inks q))) :
    q a ≠ q (front b s) ∧ ∀ i ∈ sites s, ∀ j, G.Adj i j → q i ≠ q j := by
  induction w with
  | nil e =>
    cases col with
    | nil ne => exact ⟨ne,by simp [sites]⟩
  | @cons t s a b x _ ih =>
    cases col with
    | cons h ht =>
      obtain ⟨next,rest⟩ := ih ht
      change Step (guards p t) (q a) (inks q t) at h
      simp only [Step,Free,guards,inks] at h
      obtain ⟨first,⟨hu,xu⟩,uv,hv,xv⟩ := h
      refine ⟨first,?_⟩
      intro i m j e
      simp only [sites,List.mem_cons] at m
      rcases m with rfl|rfl|m
      · rcases x.left j e with rfl|rfl|rfl|⟨u,v⟩
        · exact first.symm
        · exact uv
        · rwa [agree _ x.side]
        · rwa [agree _ u,v]
      · rcases x.right j e with rfl|rfl|rfl|⟨u,v⟩
        · exact uv.symm
        · exact next
        · rwa [agree _ x.side]
        · rwa [agree _ u,v]
      exact rest i m j e

local notation "E" => (fun i => i ∈ sites s)

/-- Read the two colours of each reconstructed pair directly from the
shared colouring. No exterior colour is changed. -/
theorem fill (w : Wiring G E p a s b) (d : (sites s).Nodup)
    (l : a ∉ sites s) (r : b ∉ sites s) (proper : Vertex.Proper (erase G E) p)
    (pass : Pass (p a) (s.map (guards p)) (p b)) :
    ∃ q, Agrees E p q ∧ Vertex.Proper G q ∧
      s.map (inks q) = paint (p a) (s.map (guards p)) (p b) := by
  obtain ⟨q,agree,e⟩ := write (s := s) p d
    ((show s.length = (s.map (guards p)).length by simp).trans (length (p a) (p b) _))
  have paintQ : Paint (q a) (s.map (guards p)) (q b) (s.map (inks q)) := by
    rw [agree a l,agree b r,e]
    exact construct pass
  have check := (w.check agree paintQ).2
  refine ⟨q,agree,?_,e⟩
  intro i j ij
  by_cases u : i ∈ sites s
  · exact check i u j ij
  by_cases v : j ∈ sites s
  · exact (check j v i ij.symm).symm
  rw [agree _ u,agree _ v]
  exact proper ⟨u,v,ij⟩

theorem reflects (w : Wiring G E p a s b) (d : (sites s).Nodup)
    (l : a ∉ sites s) (r : b ∉ sites s) (proper : Vertex.Proper (erase G E) p)
    (split : ∀ t ∈ s, p t.h ≠ p t.x) :
    (∃ q, Agrees E p q ∧ Vertex.Proper G q) ↔
      (p a ≠ p b ∨ ∃ t ∈ s, p a = p t.h ∨ p a = p t.x) := by
  have apart : ∀ g ∈ s.map (guards p), g.1 ≠ g.2 := by
    intro g m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
    exact split t h
  have rule : Pass (p a) (s.map (guards p)) (p b) ↔
      (p a ≠ p b ∨ ∃ t ∈ s, p a = p t.h ∨ p a = p t.x) := by
    simp [Pass,guards]
  constructor
  · rintro ⟨q,agree,ok⟩
    have read := w.read agree ok
    rw [agree _ l,agree _ r] at read
    exact rule.mp (necessary read apart)
  intro x
  obtain ⟨q,agree,ok,_⟩ := fill w d l r proper (rule.mpr x)
  exact ⟨q,agree,ok⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Paired
