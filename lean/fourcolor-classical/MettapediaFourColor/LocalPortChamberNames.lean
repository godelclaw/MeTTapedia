import MettapediaFourColor.LocalPortChamberCells
import MettapediaFourColor.LocalPortPalette

/-!
# Naming two starting words by actual exchanges

Start with minority spokes 0,4 or 2,4. Use the same names
for the two spoke colours in both cases. Calling the missing
spoke colour 2 will let us compare a single binary layer.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}


open Crown (ink)

def seed (i : Bool) : Word 6 :=
  if i then ![0,ink 3,0,ink 1,ink 2,ink 3]
  else ![0,ink 1,ink 2,ink 1,ink 2,ink 3]

def meet : Word 6 := ![0,ink 3,ink 2,ink 1,ink 2,ink 3]

def place (i : Bool) : Fin 6 := if i then 2 else 0
def slot (i : Bool) : Fin 7 := if i then 6 else 0

abbrev Same (w v : Word 6) := ∀ j k, w j = w k ↔ v j = v k

private theorem fixed :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → ¬ Fill w → ∀ i, PairAt w (requests (slot i)).1 (requests (slot i)).2 →
      Same w (seed i) := by
  unfold PairAt
  decide +kernel

theorem same_seed (ok : Proper w) (all : ¬ Fill w) (i : Bool)
    (pat : PairAt w (requests (slot i)).1 (requests (slot i)).2) : Same w (seed i) := by
  refine reduce (fun v => PairAt v (requests (slot i)).1 (requests (slot i)).2 →
      Same v (seed i)) ?_ ?_ ok all pat
  · intro x y v ih h
    simpa only [Same,Function.comp_apply,(fix_inj _ _).eq_iff] using
      ih ((fixed_pair x y _ _).mpr h)
  exact fun x y z t a b => fixed x y z t a b i

private theorem recognize {v : Word 6} (i : Bool) (s : Same v (seed i))
    (a : v 0 = 0) (b : v (place i + 1) = ink 1) (c : v (place i + 2) = ink 2) :
    v = seed i := by
  have name : ∀ i, seed i 0 = 0 ∧ seed i (place i + 1) = ink 1 ∧
      seed i (place i + 2) = ink 2 := by decide +kernel
  obtain ⟨u,v',w⟩ := name i
  have det : ∀ x y : Ink, (x = 0 ↔ y = 0) → (x = ink 1 ↔ y = ink 1) →
      (x = ink 2 ↔ y = ink 2) → x = y := by decide +kernel
  funext j
  exact det _ _ (by simpa only [a,u] using s j 0)
    (by simpa only [b,v'] using s j (place i + 1))
    (by simpa only [c,w] using s j (place i + 2))

theorem start [Finite W] (ok : Vertex.Proper H p) (i : Bool) (s : Same (p ∘ z) (seed i)) :
    ∃ q, Vertex.Route H p q ∧ q ∘ z = seed i := by
  have t : ∀ i, seed i (place i + 1) ≠ seed i 0 ∧ seed i (place i + 2) ≠ seed i 0 ∧
      seed i (place i + 1) ≠ seed i (place i + 2) := by decide +kernel
  obtain ⟨u,v,w⟩ := t i
  let b := p (z (place i + 1))
  let c := p (z (place i + 2))
  obtain ⟨a',b',c',e⟩ := Wheel.labels (p (z 0)) b c (mt (s _ _).mp u)
    (mt (s _ _).mp v) (mt (s _ _).mp w)
  exact ⟨_,Wheel.naming ok (p (z 0)) b c,recognize i
    (fun j k => (e _ _).trans (s j k)) a' b' c'⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
