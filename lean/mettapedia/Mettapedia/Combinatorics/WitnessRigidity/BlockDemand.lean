import Mettapedia.Combinatorics.WitnessRigidity.BlockSpectrum

/-!
# Minimal diagrams with prescribed constant outcomes

Require every live outcome and an arbitrary subset of constants.
A child at a branching node must supply the neutral constant.
The absorber is required from that child precisely when demanded
at the parent and unavailable on the other side.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {q : Bool → Prop} {R : D.Out → Prop} {S : E.Out → Prop}

structure Serves (D : Diagram) (q : Bool → Prop) : Prop where
  active : D.Active
  forced : ∀ b, q b → D.Forced b

structure Least (D : Diagram) (T : BlockTree) (q : Bool → Prop) : Prop where
  serves : Serves D q
  lower : ∀ {F}, Induces F T → Serves F q → D.n ≤ F.n

def child (a : Bool) (q : Bool → Prop) (E : Diagram) (b : Bool) :=
  b = !a ∨ (b = a ∧ q a ∧ ¬ E.Forced a)

theorem forced_join {c : Bool} (k : D.Side a) (l : E.Side a) :
    (node a D E).Forced c ↔ (c = a → D.Forced a ∨ E.Forced a) := by
  constructor
  · rintro h rfl
    exact h.absorber
  intro h
  rcases bool_split a c with rfl|rfl
  · rcases h rfl with ⟨x,hx⟩|⟨y,hy⟩
    · obtain ⟨y,_⟩ := l.neutral
      exact ⟨(x,y),(absorb_iff (x := D.cut x) (y := E.cut y)).mpr (.inl hx)⟩
    obtain ⟨x,_⟩ := k.neutral
    exact ⟨(x,y),(absorb_iff (x := D.cut x) (y := E.cut y)).mpr (.inr hy)⟩
  exact (k.join l).neutral

theorem Serves.side (h : Serves D (child a q E)) : D.Side a :=
  ⟨h.active,h.forced _ (.inl rfl)⟩

theorem Serves.supply (h : Serves D (child a q E)) (d : q a) :
    D.Forced a ∨ E.Forced a := by
  by_cases b : E.Forced a
  · exact .inr b
  exact .inl (h.forced _ (.inr ⟨rfl,d,b⟩))

theorem Serves.split (h : Serves (node a D E) q) (t : Induces D T) (u : Induces E U) :
    Serves D (child a q E) ∧ Serves E (child a q D) := by
  obtain ⟨l,r⟩ := h.active.sides t.live u.live
  constructor
  · refine ⟨l.active,?_⟩
    rintro b (rfl|⟨rfl,d,m⟩)
    · exact l.neutral
    exact (h.forced _ d).absorber.resolve_right m
  refine ⟨r.active,?_⟩
  rintro b (rfl|⟨rfl,d,m⟩)
  · exact r.neutral
  exact (h.forced _ d).absorber.resolve_left m

theorem Least.split (h : Least (node a D E) (.fork a T U) q)
    (t : Induces D T) (u : Induces E U) :
    Least D T (child a q E) ∧ Least E U (child a q D) := by
  obtain ⟨l,r⟩ := h.serves.split t u
  constructor
  · refine ⟨l,fun {F} f s => ?_⟩
    apply Nat.le_of_add_le_add_right
    apply h.lower (.branch a f u)
    exact ⟨(s.side.join r.side).active,fun b hb => (forced_join s.side r.side).mpr
      (fun e => s.supply (e ▸ hb))⟩
  refine ⟨r,fun {F} f s => ?_⟩
  apply Nat.le_of_add_le_add_left
  apply h.lower (.branch a t f)
  exact ⟨(l.side.join s.side).active,fun b hb => (forced_join l.side s.side).mpr
    (fun e => (s.supply (e ▸ hb)).symm)⟩

def dropAt (q : Bool → Prop) (a b : Bool) := q b ∧ b = !a

theorem Serves.guard (h : Serves D (dropAt q a)) (t : Induces D T) :
    Serves (node a D (outer false)) q := by
  constructor
  · intro j
    change Branch D.Live Empty at j
    rcases j with i|u|⟨_,u⟩
    · obtain ⟨x,e⟩ := h.active i
      exact ⟨(x,!a),(left_iff (x := D.cut x) (y := (outer false).cut (!a)) i).mpr
        ⟨e,by simp [outer]⟩⟩
    · contradiction
    contradiction
  intro b hb
  rcases bool_split a b with rfl|rfl
  · obtain ⟨i⟩ := t.live
    obtain ⟨x,_⟩ := h.active i
    exact ⟨(x,b),(absorb_iff (x := D.cut x) (y := (outer false).cut b)).mpr
      (.inr (by simp [outer]))⟩
  obtain ⟨x,e⟩ := h.forced (!a) ⟨hb,rfl⟩
  exact ⟨(x,!a),(neutral_iff (x := D.cut x) (y := (outer false).cut (!a))).mpr
    ⟨e,by simp [outer]⟩⟩

theorem Least.guard_cost {G : Diagram} (h : Least G T q) (t : Induces D T)
    (u : Formula E) (z : E.c = 0) (n : G.n = D.n + E.n) (a : Bool)
    (s : Serves D (dropAt q a)) :
    Least D T (dropAt q a) ∧ E.n = 1 ∧ q a ∧ ¬ D.Forced a := by
  have p := u.nonempty
  have le {F} (v : Induces F T) (y : Serves F (dropAt q a)) : G.n ≤ F.n + 1 :=
    h.lower (.left a v (.outer false) rfl) (y.guard v)
  have := le t s
  refine ⟨⟨s,fun {F} v y => by have := le v y; omega⟩,by omega,?_⟩
  by_contra m
  have d : Serves D q := by
    refine ⟨s.active,fun b hb => ?_⟩
    rcases bool_split a b with rfl|rfl
    · exact by_contra (fun bad => m ⟨hb,bad⟩)
    exact s.forced _ ⟨hb,rfl⟩
  have := h.lower t d
  omega

theorem Least.left (h : Least (node a D E) T q)
    (t : Induces D T) (u : Formula E) (z : E.c = 0) :
    Least D T (dropAt q a) ∧ E.n = 1 ∧ q a ∧ ¬ D.Forced a := by
  apply h.guard_cost t u z rfl
  refine ⟨h.serves.active.left,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (h.serves.forced _ k).neutral.1

theorem Least.right (h : Least (node a E D) T q)
    (t : Induces D T) (u : Formula E) (z : E.c = 0) :
    Least D T (dropAt q a) ∧ E.n = 1 ∧ q a ∧ ¬ D.Forced a := by
  apply h.guard_cost t u z (Nat.add_comm _ _)
  refine ⟨h.serves.active.right,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (h.serves.forced _ k).neutral.2

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
