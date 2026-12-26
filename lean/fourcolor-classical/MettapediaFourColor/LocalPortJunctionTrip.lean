import MettapediaFourColor.LocalPortJunctionLink

/-!
# Transport on the reduced graph

A relation permits loops and parallel requests. Each request
means that its two endpoint bits must sum to the given bit.
Only closed walks of odd sum can obstruct the assignment.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

variable {R : U → U → F2 → Prop} {d e : F2}

inductive Trip (R : U → U → F2 → Prop) : U → U → F2 → Prop
  | stay (x : U) : Trip R x x 0
  | useEdge {x y : U} {d : F2} : R x y d → Trip R x y d
  | reverse {x y : U} {d : F2} : Trip R x y d → Trip R y x d
  | append {x y z : U} {d e : F2} : Trip R x y d → Trip R y z e → Trip R x z (d + e)

def Balanced (R : U → U → F2 → Prop) := ∀ ⦃x d⦄, Trip R x x d → d = 0

def Solves (R : U → U → F2 → Prop) (a : U → F2) :=
  ∀ ⦃x y d⦄, R x y d → a x + a y = d

theorem travel (ok : Solves R a) (p : Trip R x y d) : a x + a y = d := by
  induction p with
  | stay => exact (show ∀ x : F2, x + x = 0 by decide +kernel) _
  | useEdge h => exact ok h
  | reverse _ ih => exact (add_comm _ _).trans ih
  | append _ _ ih jh =>
    rw [← ih,← jh]
    exact (show ∀ x y z : F2, x + z = x + y + (y + z) by decide +kernel) _ _ _

theorem unique (ok : Balanced R) (p : Trip R x y d) (q : Trip R x y e) : d = e :=
  (show ∀ i j : F2, i + j = 0 → i = j by decide +kernel) _ _
    (ok (p.append q.reverse))

def orbit (R : U → U → F2 → Prop) (x y : U) := ∃ d, Trip R x y d

theorem nonempty (R : U → U → F2 → Prop) (x : U) : ∃ y, orbit R x y :=
  ⟨x,0,.stay _⟩

def root (R : U → U → F2 → Prop) (x : U) := Classical.choose (nonempty R x)

theorem common (p : Trip R x y d) : root R x = root R y := by
  have h : orbit R x = orbit R y := by
    funext z
    apply propext
    constructor
    · rintro ⟨_,q⟩; exact ⟨_,p.reverse.append q⟩
    rintro ⟨_,q⟩; exact ⟨_,p.append q⟩
  unfold root
  congr 1

theorem trip_value (R : U → U → F2 → Prop) (x : U) : ∃ d, Trip R x (root R x) d :=
  Classical.choose_spec (nonempty R x)

theorem solve : (∃ a, Solves R a) ↔ Balanced R := by
  constructor
  · rintro ⟨a,h⟩ x d p
    rw [← travel h p]
    exact (show ∀ i : F2, i + i = 0 by decide +kernel) _
  intro ok
  choose a ha using trip_value R
  refine ⟨a,?_⟩
  intro i j k e
  have step := Trip.useEdge e
  have hi := ha i
  rw [common step] at hi
  exact unique ok (hi.append (ha j).reverse) step

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
