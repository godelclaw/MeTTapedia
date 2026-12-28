import MettapediaFourColor.LocalPortFlankLower

/-!
# Twelve-site witnesses on actual spherical darts
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open FiniteAntiprism
open Crown (ink)

/-- Decimal digits from the north pole through the two pentagons to the
south pole. A leading zero is implicit. -/
def paint (n : ℕ) : Site → Ink
  | .inr false => ink (n / 10^11 % 10)
  | .inl (false,i) => ink (n / 10^(10-i.val) % 10)
  | .inl (true,i) => ink (n / 10^(5-i.val) % 10)
  | .inr true => ink (n % 10)

theorem check_gap (i : Fin 5) (p : Site → Ink)
    (test : ∀ d : Fin 12 × Fin 5, (src d = north → dst d ≠ top i) →
      (dst d = north → src d ≠ top i) → p (src d) ≠ p (dst d)) :
    Vertex.Proper (gap i) p := by
  rintro _ _ ⟨⟨d,rfl,rfl⟩,s,t⟩
  exact test d s t

theorem check_full (q : Site → Ink)
    (test : ∀ d : Fin 12 × Fin 5, q (src d) ≠ q (dst d)) :
    Vertex.Proper full q := by
  rintro _ _ ⟨d,rfl,rfl⟩
  exact test d

theorem move {i : Fin 5} {p q : Site → Ink} (d : Ink)
    (nz : d ≠ 0) (hp : Vertex.Proper (gap i) p) (hq : Vertex.Proper (gap i) q)
    (test : ∀ x : Site, p x = q x ∨ p x + d = q x) :
    Vertex.Route (gap i) p q :=
  (show Round _ _ _ _ from ⟨nz,hp,hq,test⟩).route

def start : Fin 3 → Site → Ink :=
  ![paint 001212203031, paint 010123323021, paint 012012013032]

abbrev pos (i : Fin 3) : Fin 5 := i.castLE (by decide)

theorem initial (i : Fin 3) : Vertex.Proper (gap (pos i)) (start i) := by
  apply check_gap
  revert i
  decide +kernel

theorem defect (i : Fin 3) : start i north = start i (top (pos i)) := by
  revert i
  decide +kernel

def reaches (i : Fin 3) (q : Site → Ink) := Vertex.Route (gap (pos i)) (start i) q
def pair (i j : Fin 3) := ∃ q, Vertex.Proper full q ∧ reaches i q ∧ reaches j q

end
end FourColor.Augment.Local.Port.Dual.Flank
