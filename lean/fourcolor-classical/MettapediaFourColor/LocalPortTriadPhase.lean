import MettapediaFourColor.LocalPortTriadCollision
import MettapediaFourColor.LocalPortJunctionTrip

/-!
# How a change on whole components affects the orientation
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x u v w : W} {p q r : W → Ink} {z : Fin 5 → W}
open Moment.Chamber.SideBit.Junction
variable {d : Ink} {b : W → F2} {H : SimpleGraph W}

def step (d a : Ink) (k : F2) := if k = 0 then a else a + d
def adjust (p : W → Ink) (d : Ink) (b : W → F2) : W → Ink := fun i => step d (p i) (b i)

def Steady (H : SimpleGraph W) (p : W → Ink) (d : Ink) (b : W → F2) :=
  ∀ ⦃i j⦄, H.Adj i j → p i + p j = d → b i + b j = 0

theorem steady_move [Finite W] (hp : Vertex.Proper H p) (nz : d ≠ 0)
    (s : Steady H p d b) : Vertex.Route H p (adjust p d b) := by
  apply Vertex.translate hp nz
  · intro j
    unfold adjust step
    split <;> simp
  intro i j e
  exact (show ∀ x y k : Ink, ∀ m n : F2, x ≠ y → (x + y = k → m+n = 0) →
      (x + y = k ↔ step k x m + step k y n = k) by decide +kernel)
    _ _ _ _ _ (hp e) (s e)

theorem signed {p : W → Ink} (hp : Vertex.Proper H p)
    (e : H.Adj u v) (f : H.Adj v w) (g : H.Adj w u) :
    spin p u v w ≠ 0 := (same_three _ _ _ (hp e) (hp f) (hp g)).2

theorem cyclic (hp : Vertex.Proper H p)
    (e : H.Adj u v) (f : H.Adj v w) (g : H.Adj w u) :
    spin p u v w = spin p v w u :=
  (show ∀ x y z : Ink, x ≠ y → y ≠ z → z ≠ x →
    tint (x+y) - tint (y+z) = tint (y+z) - tint (z+x) by decide +kernel)
    _ _ _ (hp e) (hp f) (hp g)

theorem crossing (hp : Vertex.Proper H p) (nz : d ≠ 0) (s : Steady H p d b)
    (e : H.Adj u v) (f : H.Adj v w) (g : H.Adj w u) (off : p u + p v ≠ d) :
    spin (adjust p d b) u v w = spin p u v w ↔ b u + b v = 0 :=
  (show ∀ a i j k : Ink, ∀ l m n : F2, a ≠ 0 → i ≠ j → j ≠ k → k ≠ i →
    i+j ≠ a → (j+k = a → m+n = 0) → (k+i = a → n+l = 0) →
    (tint (step a i l + step a j m) - tint (step a j m + step a k n) =
      tint (i+j) - tint (j+k) ↔ l+m = 0) by decide +kernel)
    _ _ _ _ _ _ _ nz (hp e) (hp f) (hp g) off (s f) (s g)

def target (p q : W → Ink) (u v w : W) : F2 :=
  if spin p u v w = spin q u v w then 1 else 0

theorem request [Finite W] (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (nz : d ≠ 0) (s : Steady H p d b)
    (e : H.Adj u v) (f : H.Adj v w) (g : H.Adj w u) (off : p u + p v ≠ d) :
    spin (adjust p d b) u v w ≠ spin q u v w ↔ b u + b v = target p q u v w := by
  have ht := Vertex.route_proper hp (steady_move hp nz s)
  unfold target
  exact (show ∀ i j k : Trit, ∀ l : F2, i ≠ 0 → j ≠ 0 → k ≠ 0 → (k = i ↔ l = 0) →
    (k ≠ j ↔ l = if i = j then 1 else 0) by decide +kernel)
    _ _ _ _ (signed hp e f g) (signed hq e f g) (signed ht e f g)
    (crossing hp nz s e f g off)


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
