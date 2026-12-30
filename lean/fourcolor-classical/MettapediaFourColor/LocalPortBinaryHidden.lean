import MettapediaFourColor.LocalPortBinarySector
import MettapediaFourColor.LocalPortBinaryCopies

/-!
# Independent switches away from a fixed rim
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

theorem Flat.along {v : W → Ink} (h : Flat H v) {i j : W} (c : H.Reachable i j) :
    v i = v j := by
  rw [reachable_iff_reflTransGen] at c
  induction c with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h e)

variable {ι J : Type} {z : J → W} {w : ι → W}

/-- The chosen sectors miss the rim but are in the component of a rim
vertex in the full graph. The last condition rules out counting isolated
vacancies as new edge assignments. -/
structure Hidden (H : SimpleGraph W) (z : J → W) (X : W → F2) (w : ι → W) : Prop where
  separate : ∀ i j, (graph H X).Reachable (w i) (w j) → i = j
  miss : ∀ i k, ¬ (graph H X).Reachable (w i) (z k)
  live : ∀ i, ∃ k, H.Reachable (w i) (z k)

attribute [local instance] Classical.propDecidable

namespace Hidden
variable [Fintype ι]

def change (H : SimpleGraph W) (X : W → F2) (w : ι → W) (b : ι → F2) (i : W) : F2 :=
  ∑ j, b j * sector H X (w j) i

theorem read (h : Hidden H z X w) (b : ι → F2) (j : ι) :
    change H X w b (w j) = b j := by
  unfold change
  rw [Finset.sum_eq_single j]
  · rw [sector_refl,mul_one]
  · intro l _ ne
    rw [sector,ite_eq_right (mt (h.separate l j) ne),mul_zero]
  · simp

theorem zero (h : Hidden H z X w) (b : ι → F2) (k : J) :
    change H X w b (z k) = 0 := by
  unfold change
  exact Finset.sum_eq_zero fun j _ => by rw [sector,ite_eq_right (h.miss j k),mul_zero]

theorem flexible (f : Fits H X Y) (w : ι → W) (b : ι → F2) :
    Fits H X (Y + change H X w b) := by
  refine f.shift ?_
  intro r s e
  unfold change
  exact Finset.sum_congr rfl fun j _ => by rw [sector_constant (w j) e]

theorem distinct (h : Hidden H z X w) (Y : W → F2) :
    Function.Injective (record H ∘ fun b => pair X (Y + change H X w b)) := by
  intro b c e
  funext j
  obtain ⟨k,g⟩ := h.live j
  have t := congrArg Prod.snd ((flat_iff.mpr e).along g)
  change Y (w j) + change H X w b (w j) + (Y (w j) + change H X w c (w j)) =
    Y (z k) + change H X w b (z k) + (Y (z k) + change H X w c (z k)) at t
  rw [h.read,h.read,h.zero,h.zero] at t
  exact (show ∀ x y b c : F2, x+b+(x+c) = y+0+(y+0) → b = c by decide +kernel) _ _ _ _ t

omit [Fintype ι] in
theorem switches [Finite ι] [Finite W] (h : Hidden H z X w) (ok : Vertex.Proper H p)
    (a : Has H p X) (f : Fits H X Y) :
    ∃ Q : (ι → F2) → W → Ink,
      (∀ i, Vertex.Route H p (Q i)) ∧ (∀ i, Q i ∘ z = pair X Y ∘ z) ∧
        Function.Injective (record H ∘ Q) := by
  let := Fintype.ofFinite ι
  refine ⟨fun b => pair X (Y + change H X w b),fun b => a.move ok (flexible f w b),?_,
    h.distinct Y⟩
  intro i
  funext k
  exact Prod.ext rfl (show Y (z k) + change H X w i (z k) = Y (z k) by rw [h.zero,add_zero])

theorem many [Fintype W] {z : Fin 6 → W} (h : Hidden H z X w)
    (d : PlanarCuts H z) (ok : Vertex.Proper H p) (trap : Trapped H z p)
    (a : Has H p X) (f : Fits H X Y) (rim : pair X Y ∘ z = pair west hinge) :
    2 ^ Fintype.card ι * 108 ≤ (sheets H p).card := by
  obtain ⟨Q,path,read,inj⟩ := h.switches ok a f
  have bound := trap.lower d ok Q path (fun i => (read i).trans rim) inj
  simpa only [Fintype.card_fun, F2, ZMod.card] using bound

end Hidden

end
end FourColor.Augment.Local.Port.Vertex.Binary
