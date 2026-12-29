import MettapediaFourColor.LocalPortCubeReturn

/-!
# The six possible relative frames of a proper triangle
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

/-- Permutations of the three names, split into the two cyclic orders.
Each of these maps on the palette fixes zero and preserves addition. -/
def rename (s : Bool) (a : Fin 3) (v : Ink) : Ink :=
  let n : Fin 3 := if v = ink 1 then 0 else if v = ink 2 then 1 else 2
  if v = 0 then 0 else ink (((if s then a-n else a+n) : Fin 3).val + 1)

theorem linear : ∀ s a x y, rename s a (x+y) = rename s a x + rename s a y := by decide +kernel

theorem injective (s a) : Function.Injective (rename s a) :=
  fun _ _ e => (show ∀ s a x y, rename s a x = rename s a y → x = y by decide +kernel)
    _ _ _ _ e

def Fits (p q : W → Ink) (s : Bool) (a : Fin 3) (i j k : W) :=
  name p i j = rename s a (name q i j) ∧ name p j k = rename s a (name q j k) ∧
  name p k i = rename s a (name q k i)

def Occurs (H : SimpleGraph W) (p q : W → Ink) (s : Bool) (a : Fin 3) :=
  ∃ i j k, H.Adj i j ∧ H.Adj j k ∧ H.Adj k i ∧ Fits p q s a i j k

theorem unique {i j k : W} {s t : Bool} {a b : Fin 3}
    (finish : Vertex.Proper H q) (x : H.Adj i j) (y : H.Adj j k) (v : H.Adj k i)
    (u : Fits p q s a i j k) (l : Fits p q t b i j k) : s = t ∧ a = b := by
  have ne : name q i j ≠ name q j k := by
    unfold name
    rw [add_comm (q j) (q k)]
    exact fun h => finish v (add_right_cancel h).symm
  have check : ∀ i j : Ink, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ s t a b,
      rename s a i = rename t b i → rename s a j = rename t b j → s = t ∧ a = b := by
    decide +kernel
  exact check _ _ (regular.mpr (finish x)) (regular.mpr (finish y)) ne s t a b
    (u.1.symm.trans l.1) (u.2.1.symm.trans l.2.1)

theorem sum (p : W → Ink) (i j k : W) : name p i j + name p j k = name p k i :=
  (show ∀ x y z : Ink, x+y+(y+z) = z+x by decide +kernel) _ _ _

theorem classify {s : Bool} {a : Fin 3} (ok : Vertex.Proper H p) (finish : Vertex.Proper H q)
    (hit : Turns H p (rename s a ∘ q)) : ∃ b, b ≠ a ∧ Occurs H p q s b := by
  obtain ⟨i,j,k,x,y,t,u,v,w⟩ := hit
  have law : ∀ x y m n : Ink, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → m ≠ 0 → n ≠ 0 → m+n ≠ 0 →
      ∀ s a, x ≠ rename s a m → y ≠ rename s a n → x+y ≠ rename s a (m+n) →
      ∃ b, b ≠ a ∧ x = rename s b m ∧ y = rename s b n := by decide +kernel
  have map (i j) : name (rename s a ∘ q) i j = rename s a (name q i j) :=
    (linear s a _ _).symm
  rw [map] at u v w
  rw [← sum p i j k, ← sum q i j k] at w
  obtain ⟨b,ne,l,r⟩ := law _ _ _ _ (regular.mpr (ok x)) (regular.mpr (ok y))
    (by rw [sum]; exact regular.mpr (ok t)) (regular.mpr (finish x)) (regular.mpr (finish y))
    (by rw [sum]; exact regular.mpr (finish t)) s a u v w
  refine ⟨b,ne,i,j,k,x,y,t,l,r,?_⟩
  rw [← sum p i j k,← sum q i j k,linear,l,r]

end
end FourColor.Augment.Local.Port.Vertex.Cube
