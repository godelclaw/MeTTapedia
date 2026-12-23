import Mettapedia.Combinatorics.WitnessRigidity.InterleavingTree

/-!
# A controller may switch components after any public move
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
/-- Each constructor specifies a legal next move of a joint strategy.
Every response at a reveal node must admit a continuation. -/
inductive Joint (R : X → Y → Prop) : Tree X → Tree Y → Prop
  | endAt {x y} (ok : R x y) : Joint R (.done x) (.done y)
  | left {I : Type u} {a : Nonempty I} {f : I → Tree X} {h : Tree Y}
      (i : I) (rest : Joint R (f i) h) : Joint R (.choose a f) h
  | right {I : Type v} {a : Nonempty I} {f : I → Tree Y} {g : Tree X}
      (i : I) (rest : Joint R g (f i)) : Joint R g (.choose a f)
  | seeLeft {I : Type u} {a : Nonempty I} {f : I → Tree X} {h : Tree Y}
      (rest : ∀ i, Joint R (f i) h) : Joint R (.reveal a f) h
  | seeRight {I : Type v} {a : Nonempty I} {f : I → Tree Y} {g : Tree X}
      (rest : ∀ i, Joint R g (f i)) : Joint R g (.reveal a f)

theorem Joint.swap (p : Joint R g h) : Joint (fun y x => R x y) h g := by
  induction p with
  | endAt ok => exact .endAt ok
  | left i _ ih => exact .right i ih
  | right i _ ih => exact .left i ih
  | seeLeft _ ih => exact .seeRight ih
  | seeRight _ ih => exact .seeLeft ih

theorem Joint.mono {S : X → Y → Prop} (p : Joint R g h) (e : ∀ x y, R x y → S x y) :
    Joint S g h := by
  induction p with
  | endAt ok => exact .endAt (e _ _ ok)
  | left i _ ih => exact .left i ih
  | right i _ ih => exact .right i ih
  | seeLeft _ ih => exact .seeLeft ih
  | seeRight _ ih => exact .seeRight ih

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
