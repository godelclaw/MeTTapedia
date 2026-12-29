import MettapediaFourColor.LocalPortPackInsert

/-!
# Three requested exits at a seven

At an ear insert a colour different from the one requested. At a fold
the duplicated position cannot be used. The folded position and the
two new sites form an interval of length three. All other sites work.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin n → W} {t : Pattern n}

def Live (t : Pattern n) (i : Fin n) : Prop :=
  ∃ w, Proper w ∧ t.permits w ∧ ∀ j, w j = w i → j = i

/-- Use one rotation of a fixed pentagon as the input to the insertion law. -/
def start (k i : Fin 5) : Ink := ![0,(0,1),(1,0),(0,1),(1,1)] (i-k)

theorem build {k : Fin 5} {s : Fin n → Site} (e : t.uses s)
    (once : ∀ i, s i = .base k → i = t.core k) : Live t (t.core k) := by
  obtain ⟨p,h,u⟩ := (show ∀ k, Proper (start k) ∧ Full (start k) ∧
    ∀ i, start k i = start k k → i = k by decide +kernel) k
  obtain ⟨_,g,f,r⟩ := Pattern.extend e p h u
  exact ⟨_,g,f,fun i v => once i ((r i).mp (v.trans ((r _).mpr (e.2.1 k))))⟩

theorem Supplies.exit (s : Supplies H p z t) {i : Fin n} (e : Live t i) :
    ∃ r, Vertex.Route H p r ∧ ∀ j, r (z j) = r (z i) → j = i := by
  obtain ⟨w,h,x,f⟩ := e
  obtain ⟨r,l,u⟩ := s w h x
  exact ⟨r,l,show ∀ j, (r ∘ z) j = (r ∘ z) i → j = i by rw [u]; exact f⟩

namespace Hexagon

def sites : Fin 6 → Fin 6 → Site := ![
  ![.add (.base 4) (.base 0), .base 0, .base 1, .base 2, .base 3, .base 4],
  ![.base 0, .base 1, .base 2, .base 3, .add (.base 3) (.base 4), .base 4],
  ![.base 0, .base 1, .base 2, .add (.base 2) (.base 3), .base 3, .base 4],
  ![.base 0, .base 1, .add (.base 1) (.base 2), .base 2, .base 3, .base 4],
  ![.base 0, .add (.base 0) (.base 1), .base 1, .base 2, .base 3, .base 4],
  ![.base 0, .base 1, .base 2, .base 3, .base 4, .add (.base 4) (.base 0)]]

theorem all_core (i : Fin 6) (k : Fin 5) : Live (pieces i) ((pieces i).core k) :=
  build ((show ∀ i, (pieces i).uses (sites i) by decide +kernel) i)
    ((show ∀ i k j, sites i j = .base k → j = (pieces i).core k by decide +kernel) i k)

end Hexagon

namespace Heptagon

/-- A fold duplicates one core site. Every other core site remains available. -/
def free (t : Pattern 7) (k : Fin 5) : Bool :=
  match t.extra with
  | .fold i j => decide (i ≠ t.core k ∧ j ≠ t.core k)
  | _ => true

def sites : Fin 11 → Fin 7 → Site := ![
  ![.base 0, .add (.base 0) (.base 0), .base 0, .base 1, .base 2, .base 3, .base 4],
  ![.add (.base 4) (.base 4), .base 4, .base 0, .base 1, .base 2, .base 3, .base 4],
  ![.add (.base 4) (.add (.base 0) (.base 4)),
    .add (.base 0) (.base 4), .base 0, .base 1, .base 2, .base 3, .base 4],
  ![.add (.base 4) (.base 0), .add (.add (.base 4) (.base 0)) (.base 0),
    .base 0, .base 1, .base 2, .base 3, .base 4],
  ![.base 4, .base 0, .base 1, .base 2, .base 3, .base 4, .add (.base 4) (.base 4)],
  ![.add (.base 0) (.base 4), .base 0, .base 1,
    .base 2, .base 3, .base 4, .add (.base 4) (.add (.base 0) (.base 4))],
  ![.add (.base 4) (.base 0), .base 0, .base 1,
    .base 2, .base 3, .add (.base 3) (.base 4), .base 4],
  ![.add (.base 4) (.base 0), .base 0, .base 1,
    .base 2, .add (.base 2) (.base 3), .base 3, .base 4],
  ![.add (.base 4) (.base 0), .base 0, .base 1,
    .add (.base 1) (.base 2), .base 2, .base 3, .base 4],
  ![.add (.base 4) (.base 0), .base 0, .add (.base 0) (.base 1),
    .base 1, .base 2, .base 3, .base 4],
  ![.add (.add (.base 4) (.base 0)) (.base 0),
    .base 0, .base 1, .base 2, .base 3, .base 4, .add (.base 4) (.base 0)]]

theorem open_core (i : Fin 11) (k : Fin 5) (ok : free (pieces i) k) :
    Live (pieces i) ((pieces i).core k) :=
  build ((show ∀ i, (pieces i).uses (sites i) by decide +kernel) i)
    ((show ∀ i k, free (pieces i) k → ∀ j, sites i j = .base k → j = (pieces i).core k by
      decide +kernel) i k ok)

/-- A triple containing zero, outside every consecutive run of three. -/
abbrev Spread (a b : Fin 7) :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
  ¬((a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
    (a = 1 ∧ b = 6) ∨ (b = 1 ∧ a = 6) ∨
    (a = 5 ∧ b = 6) ∨ (b = 5 ∧ a = 6))

theorem aim {a b : Fin 7} (e : Spread a b) (i : Fin 11) :
    ∃ j, (j = a ∨ j = b) ∧ Live (pieces i) j := by
  have inside : ∀ a b, Spread a b → ∀ i, ∃ k, free (pieces i) k ∧
      ((pieces i).core k = a ∨ (pieces i).core k = b) := by decide +kernel
  obtain ⟨k,s,u⟩ := inside a b e i
  exact ⟨_,u,open_core i k s⟩

/-- Only the final field must free a colour. Avoid filling the centre
until we know which of the three positions it should replace. -/
theorem three [Finite W] {z : Fin 7 → W} (disk : Divides H z)
    (ok : Vertex.Proper H p) (edges : ∀ i, H.Adj (z i) (z (i + 1)))
    {a b : Fin 7} (e : Spread a b) :
    ∃ r, Vertex.Route H p r ∧ ∃ c i, (i = 0 ∨ i = a ∨ i = b) ∧
      ∀ j, r (z j) = c → j = i := by
  by_contra fail
  have ad (q) (w : Vertex.Route H p q) : Admissible (q ∘ z) := by
    refine ⟨fun i => Vertex.route_proper ok w (edges i),?_,?_⟩
    · intro c
      by_contra h
      push Not at h
      exact fail ⟨q,w,c,0,.inl rfl,fun j g => (h j g).elim⟩
    rw [uniqueAt]
    split
    · rename_i h
      exact (fail ⟨q,w,q (z 0),0,.inl rfl,h⟩).elim
    rfl
  obtain ⟨i,s⟩ := offers disk ok ad
  obtain ⟨j,h,u⟩ := aim e i
  obtain ⟨r,l,c⟩ := s.exit u
  exact fail ⟨r,l,r (z j),j,.inr h,c⟩

end Heptagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
