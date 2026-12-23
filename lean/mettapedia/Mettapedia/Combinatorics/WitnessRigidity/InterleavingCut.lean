import Mettapedia.Combinatorics.WitnessRigidity.InterleavingDual

/-!
# Composition through a shared game

A public move on the middle game can be relayed internally to the other comparison.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {g : Tree X} {h : Tree Y} {k : Tree Z}
variable {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → Z → Prop}
theorem Joint.select {I : Type u} {ha : Nonempty I} {f : I → Tree X}
    (p : Joint R (.reveal ha f) h) (i : I) : Joint R (f i) h := by
  induction h with
  | done _ => cases p with | seeLeft h => exact h i
  | choose a _ ih =>
    cases p with
    | seeLeft h => exact h i
    | right j h => exact .right j (ih j h)
  | reveal a _ ih =>
    cases p with
    | seeLeft h => exact h i
    | seeRight h => exact .seeRight (fun j => ih j (h j))

theorem Joint.cut (p : Joint R g h) (q : Joint S h.dual k)
    (link : ∀ x y z, R x y → S y z → T x z) : Joint T g k := by
  induction p generalizing k with
  | @endAt x y h =>
    have he : k.summary (S y) := row (g := .done y) q (fun hn => hn rfl)
    exact terminal (k.summary.mono (link x y · h) he)
  | left i _ ih => exact .left i (ih q)
  | seeLeft _ ih => exact .seeLeft (fun i => ih i q)
  | right i _ ih => exact ih (Joint.select q i)
  | @seeRight I a f g p ih =>
    rw [Tree.dual] at q
    induction k with
    | done _ => cases q with | left i h => exact ih i h
    | choose _ _ next =>
      cases q with
      | left i h => exact ih i h
      | right j h => exact .right j (next j h)
    | reveal _ _ next =>
      cases q with
      | left i h => exact ih i h
      | seeRight h => exact .seeRight (fun j => next j (h j))

theorem Compares.trans (p : Compares R g h) (q : Compares S h k)
    (link : ∀ x y z, R x y → S y z → T x z) : Compares T g k :=
  Joint.cut p q link

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
