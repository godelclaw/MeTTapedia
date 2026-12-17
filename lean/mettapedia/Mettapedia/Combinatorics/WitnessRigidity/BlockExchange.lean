import Mettapedia.Combinatorics.WitnessRigidity.BlockControlGuard

/-!
# Trading outside occurrences for distinct sources

A one-leaf outside subtree contributes a literal or constant.
A larger one contributes at most one new binary signal, and
costs at least two occurrences. This leaves an explicit budget
for the signals not supplied directly by the original sources.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}
variable {V Y : Finset (X → Bool)} {m n : ℕ}

def Wired (D : Diagram) (p : X → D.Out) (V : Finset (X → Bool)) :=
  ∀ f, Wire D f → Supplied V (f ∘ p)

theorem Wired.left (w : Wired (node a D E) (pairedOut a p q) V) : Wired D p V :=
  fun _ h => w _ (h.left a E)

theorem Wired.right (w : Wired (node a D E) (pairedOut a p q) V) : Wired E q V :=
  fun _ h => w _ (h.right a D)

def Paid (D : Diagram) (T : BlockTree) (p : X → D.Out) (V : Finset (X → Bool)) :=
  ∃ A B : Finset (X → Bool), Controls D T p A ∧ A.card + B.card ≤ D.n ∧
    ∀ f ∈ A, Supplied V f ∨ f ∈ B

theorem Paid.join (d : Paid D T p V) (e : Paid E U q V) (a : Bool) :
    Paid (node a D E) (.fork a T U) (pairedOut a p q) V := by
  classical
  obtain ⟨A,B,l,m,f⟩ := d
  obtain ⟨C,H,r,n,g⟩ := e
  refine ⟨A ∪ C,B ∪ H,?_,?_,?_⟩
  · rw [coe_union]
    exact l.branch r a
  · have := card_union_le A C
    have := card_union_le B H
    change _ ≤ D.n + E.n
    omega
  intro u hu
  rcases mem_union.mp hu with h|h
  · exact (f u h).imp_right (mem_union_left _)
  exact (g u h).imp_right (mem_union_right _)

theorem Paid.add_guard {G : Diagram} {r : X → G.Out}
    (d : Paid D T p V) (t : Formula E) (zero : E.c = 0)
    (w : Wired E q V) (eq : G.n = D.n + E.n)
    (lift : ∀ A, Controls D T p A → Controls G T r (insert (output E ∘ q) A)) :
    Paid G T r V := by
  classical
  obtain ⟨A,B,h,n,pay⟩ := d
  let c := output E ∘ q
  have v : Controls G T r (↑(insert c A) : Set (X → Bool)) := by
    rw [coe_insert]
    exact lift _ h
  have le := card_insert_le c A
  have pos := t.nonempty
  by_cases one : E.n = 1
  · refine ⟨_,B,v,by omega,?_⟩
    intro f m
    rcases mem_insert.mp m with rfl|u
    · exact .inl (w _ (output_wire t zero one))
    exact pay _ u
  have := card_insert_le c B
  refine ⟨_,insert c B,v,by omega,?_⟩
  intro f m
  rcases mem_insert.mp m with rfl|u
  · exact .inr (mem_insert_self _ _)
  exact (pay _ u).imp_right mem_insert_of_mem

theorem Induces.paid (t : Induces D T) (w : Wired D p V) : Paid D T p V := by
  induction t with
  | inner s => exact ⟨∅,∅,by rw [coe_empty]; exact controls_single _ _,le_rfl,by simp⟩
  | @branch a D E T U t u d e =>
    let l := fun x => (p x).1
    let r := fun x => (p x).2
    have k : Wired (node a D E) (pairedOut a (D := D) (E := E) l r) V := w
    exact (d k.left).join (e k.right) a
  | @left a D E T t u z ih =>
    have k : Wired (node a D E) (pairedOut a (D := D) (E := E)
      (fun x => (p x).1) (fun x => (p x).2)) V := w
    exact (ih k.left).add_guard u z k.right rfl (fun _ h => h.left u z a _)
  | @right a D E T t z u ih =>
    have k : Wired (node a D E) (pairedOut a (D := D) (E := E)
      (fun x => (p x).1) (fun x => (p x).2)) V := w
    exact (ih k.right).add_guard t z k.left (Nat.add_comm _ _) (fun _ h => h.right t z a _)

theorem Paid.probes (h : Paid D T p V) (all : ∀ z, Shows D p W z) :
    ∃ A B : Finset (X → Bool), A.card + B.card ≤ D.n ∧
      (∀ f ∈ A, Supplied V f ∨ f ∈ B) ∧ Probes A W (T.size + T.extra) := by
  obtain ⟨A,B,c,n,s⟩ := h
  exact ⟨A,B,n,s,c.full all⟩

theorem Induces.exchange (t : Induces D T) (w : Wired D p V)
    (all : Function.Surjective (D.cut ∘ p)) :
    2 * (T.size + T.extra) ≤ D.n + V.card := by
  classical
  have full : ∀ z, Shows D p Set.univ z := by
    intro z
    obtain ⟨x,e⟩ := all z
    exact ⟨x,Set.mem_univ _,e⟩
  obtain ⟨A,B,n,s,u⟩ := (t.paid w).probes full
  have c := u.card
  have bound : T.size + T.extra ≤ (V ∪ B).card := by
    apply u.sources
    intro f m
    rcases s f m with l|r
    · exact l.mono subset_union_left
    exact .inr ⟨f,mem_union_right _ r,fun _ _ => id⟩
  have := card_union_le V B
  omega

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
