import Mettapedia.GraphTheory.FourColor.L0WiredCapFinite
import Mettapedia.GraphTheory.FourColor.PortTangleKempeGluing

/-! # The retained cap as a literal cubic tangle

Seven vertices retain a pentagonal cycle and two attached edges. Three
ports face the removed path, and four meet the arbitrary outside piece.
The edge-label observation identifies only the two halves of the same
interior edge. Complete proper colourings, rather than boundary marginals,
are retained through composition.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapTangle

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTangleCommonKempeWeb
open PortTangleKempeGluing L0WiredCapFinite
open GoertzelV24HexagonPairingTargetAwareBoundary

set_option autoImplicit false

abbrev Interior := Fin 7 × Bool
abbrev Ports := Fin 3 ⊕ Fin 4
abbrev D := Interior ⊕ Ports

def start : Fin 7 → Fin 7 := ![0,0,0,1,3,4,5]
def finish : Fin 7 → Fin 7 := ![1,3,6,2,4,5,6]

def cap : PortTangle (Fin 7) Interior Ports where
  vert
    | .inl (e,false) => start e
    | .inl (e,true) => finish e
    | .inr (.inl p) => ![3,4,2] p
    | .inr (.inr p) => ![6,5,2,1] p
  alpha := fun (e,b) => (e,!b)
  alpha_involutive := by rintro ⟨e,b⟩;cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩;cases b <;> simp
  no_self_loops := by decide +kernel

def label : D → Fin 14
  | .inl (e,_) => ![0,1,2,3,8,9,11] e
  | .inr (.inl p) => ![7,10,5] p
  | .inr (.inr p) => ![13,12,6,4] p

def representative : Fin 14 → D :=
  ![.inl (0,false),.inl (1,false),.inl (2,false),.inl (3,false),
    .inr (.inr 3),.inr (.inl 2),.inr (.inr 2),.inr (.inl 0),
    .inl (4,false),.inl (5,false),.inr (.inl 1),.inl (6,false),
    .inr (.inr 1),.inr (.inr 0)]

theorem label_representative : ∀ i : Fin 14, label (representative i) = i := by
  decide +kernel

def starDart : Fin 7 → Fin 3 → D :=
  ![![.inl (0,false),.inl (1,false),.inl (2,false)],
    ![.inl (0,true),.inl (3,false),.inr (.inr 3)],
    ![.inl (3,true),.inr (.inl 2),.inr (.inr 2)],
    ![.inl (1,true),.inr (.inl 0),.inl (4,false)],
    ![.inl (4,true),.inl (5,false),.inr (.inl 1)],
    ![.inl (5,true),.inl (6,false),.inr (.inr 1)],
    ![.inl (2,true),.inl (6,true),.inr (.inr 0)]]

theorem starDart_vert : ∀ v i, cap.vert (starDart v i) = v := by decide +kernel
theorem starDart_label : ∀ v i, label (starDart v i) = star v i := by decide +kernel
theorem starDart_injective : ∀ v, Function.Injective (starDart v) := by
  unfold Function.Injective
  decide +kernel
theorem starDart_exhaustive : ∀ d : D, ∃ i : Fin 3, starDart (cap.vert d) i = d := by
  decide +kernel
theorem cap_cubic : IsCubic cap := by
  unfold IsCubic dartsAt
  decide +kernel

/-- The field at an edge label is the colour of an actual representative. -/
def field (c : Coloring cap) (i : Fin 14) : Color := c.color (representative i)

theorem field_label (c : Coloring cap) (d : D) : field c (label d) = c.color d := by
  rcases d with ⟨e,b⟩ | (p | p)
  · fin_cases e <;> cases b <;> first | rfl | exact c.invariant _ | exact (c.invariant _).symm
  · fin_cases p <;> rfl
  · fin_cases p <;> rfl

theorem field_star (c : Coloring cap) (v : Fin 7) (i : Fin 3) :
    field c (star v i) = c.color (starDart v i) := by
  rw [← starDart_label,field_label]

theorem proper_field (c : Coloring cap) (proper : IsProper c) (v : Fin 7) :
    Function.Injective (fun i => field c (star v i)) := by
  intro i j eq
  by_contra ne
  exact proper.2 _ _ ((starDart_vert v i).trans (starDart_vert v j).symm)
    (fun same => ne (starDart_injective v same))
    (by simpa only [field_star] using eq)

/-- A label-constant, star-saturated mask is a physical region in the cap. -/
theorem field_region (c : Coloring cap) (pair : TaitColorPair)
    (selected : Fin 14 → Prop)
    (active : ∀ i, selected i → pairActiveColor pair (field c i))
    (stars : ∀ v i j, pairActiveColor pair (field c (star v i)) →
      pairActiveColor pair (field c (star v j)) →
        (selected (star v i) ↔ selected (star v j))) :
    KempeRegion cap c pair (selected ∘ label) where
  active d h := by
    change pairActiveColor pair (c.color d)
    rw [← field_label]
    exact active _ h
  alpha_closed := by
    rintro ⟨e,b⟩
    exact Iff.rfl
  vertex_closed d e hd he vertex := by
    obtain ⟨i,hi⟩ := starDart_exhaustive d
    obtain ⟨j,hj⟩ := starDart_exhaustive e
    have hj' : starDart (cap.vert d) j = e := by rwa [vertex]
    have readI := (field_star c (cap.vert d) i).trans (congrArg c.color hi)
    have readJ := (field_star c (cap.vert d) j).trans (congrArg c.color hj')
    have labelsI := (congrArg label hi).symm.trans (starDart_label (cap.vert d) i)
    have labelsJ := (congrArg label hj').symm.trans (starDart_label (cap.vert d) j)
    change selected (label d) ↔ selected (label e)
    rw [labelsI,labelsJ]
    exact stars _ i j (by rwa [readI]) (by rwa [readJ])

end Mettapedia.GraphTheory.FourColor.L0WiredCapTangle
