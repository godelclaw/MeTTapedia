import MettapediaFourColor.LocalPortBinaryOpposite

/-!
# A binary label keeps the whole physical exterior in the same Kempe class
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

def pair {V : Type} (X Y : V → F2) (i : V) : Ink := (X i,Y i)

theorem proper_iff : Vertex.Proper H (pair X Y) ↔ Fits H X Y :=
  ⟨fun h _ _ e l r => h e (Prod.ext l r),
    fun h _ _ e c => h e (congrArg Prod.fst c) (congrArg Prod.snd c)⟩

theorem first (X Y : W → F2) : bit (ink 1) ∘ pair X Y = X := by
  funext i
  exact (show ∀ x y : F2, bit (ink 1) (x,y) = x by decide +kernel) _ _

theorem second (X Y : W → F2) : bit (ink 2) ∘ pair X Y = Y := by
  funext i
  exact (show ∀ x y : F2, bit (ink 2) (x,y) = y by decide +kernel) _ _

def Has (H : SimpleGraph W) (p : W → Ink) (X : W → F2) :=
  ∃ q a, Vertex.Route H p q ∧ a ≠ 0 ∧ bit a ∘ q = X

theorem Has.move [Finite W] (ok : Vertex.Proper H p) (h : Has H p X) (f : Fits H X Y) :
    Vertex.Route H p (pair X Y) := by
  obtain ⟨q,a,e,n,s⟩ := h
  refine e.trans ((projections (Vertex.route_proper ok e) (proper_iff.mpr f) n
    (b := ink 2) (by decide +kernel)).mpr ⟨0,?_⟩)
  rw [s,second]
  exact f

theorem Has.next [Finite W] (ok : Vertex.Proper H p) (h : Has H p X) (f : Fits H X Y) :
    Has H p Y :=
  ⟨_,ink 2,h.move ok f,by decide +kernel,second X Y⟩

abbrev Bits := Fin 6 → F2
variable {z : Fin 6 → W} {x y : Bits}

def Trapped (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) :=
  ∀ q, Vertex.Route H p q → ¬ Chamber.Fill (q ∘ z)

def Tight (H : SimpleGraph W) (z : Fin 6 → W) (X : W → F2) :=
  ∀ Y, Fits H X Y → ¬ Chamber.Fill (pair X Y ∘ z)

theorem Has.tight [Finite W] (ok : Vertex.Proper H p) (h : Has H p X) (t : Trapped H z p) :
    Tight H z X :=
  fun _ e => t _ (h.move ok e)

def Offer (H : SimpleGraph W) (z : Fin 6 → W) (X : W → F2) (y : Bits) :=
  ∃ Y, Fits H X Y ∧ Y ∘ z = y

theorem Offer.third (h : Offer H z X y) (e : X ∘ z = x) : Offer H z X (x+y) := by
  obtain ⟨Y,f,rfl⟩ := h
  exact ⟨_,f.third.1,by rw [← e]; rfl⟩

end
end FourColor.Augment.Local.Port.Vertex.Binary
