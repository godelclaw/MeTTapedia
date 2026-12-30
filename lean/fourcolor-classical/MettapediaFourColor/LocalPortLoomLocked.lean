import MettapediaFourColor.LocalPortLoomHexagon

/-!
# Permanent equality at an edge for two independent lengths
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

def letter (x : Colour) : Ink := Port.Dual.Crown.ink x.val

theorem distinct : Function.Injective letter := by
  intro i j
  exact (show ∀ x y, letter x = letter y → x = y by decide +kernel) i j

def paint (k : Fin 6) := letter ∘ row k
def family (p : V → Ink) := ∃ k, Represents (row k) p

theorem proper_rows : ∀ k, Sat body (paint k) ∧
    ∀ i, Sat (support.shortEdges i) (paint k) := by decide +kernel

theorem proper {p : V → Ink} (w : family p) : support.Tight p := by
  obtain ⟨k,g,inj,rfl⟩ := w
  apply Frame.tight.mpr
  have preserve (l : Edges V) (sat : Sat l (paint k)) : Sat l (g ∘ row k) :=
    fun e a h => sat e a (congrArg letter (inj h))
  exact ⟨preserve _ (proper_rows k).1,fun i => preserve _ ((proper_rows k).2 i)⟩

theorem fixed : ∀ k, row k 0 = 0 ∧ row k 1 = 1 ∧ row k 2 = 2 ∧ row k 4 = 3 ∧
    row k 6 = 3 ∧ row k 9 = 0 ∧ row k 10 = 3 ∧ row k 12 = 3 ∧ row k 19 = 3 := by
  decide +kernel

theorem profiles : ∀ k i,
    let K := support.rail i
    row k K.poles.1 = row k K.poles.2 ∧ row k K.start.1 = row k K.stop.2 ∧
    row k K.stop.1 ≠ row k K.start.1 ∧ row k K.stop.1 ≠ row k K.start.2 ∧
    row k K.start.1 ≠ row k K.start.2 ∧ row k K.stop.1 ≠ row k K.poles.1 ∧
    row k K.start.1 ≠ row k K.poles.1 ∧ row k K.start.2 ≠ row k K.poles.1 := by
  decide +kernel

theorem closed : Closed support family := by
  refine ⟨fun _ h => proper h,fun _ _ _ a b => represents_stable certificate
    (proper a).proper b a,?_,?_⟩
  · rintro p ⟨k,g,inj,rfl⟩ i
    obtain ⟨f,w,a,b,c,d,e,t⟩ := profiles k i
    exact ⟨congrArg g f,congrArg g w,fun h => a (inj h),fun h => b (inj h),
      fun h => c (inj h),fun h => d (inj h),fun h => e (inj h),fun h => t (inj h)⟩
  · intro p a i
    change Sat body p at a
    cases i
    · exact ⟨a (0,6) (by decide),a (2,10) (by decide),a (0,2) (by decide)⟩
    · exact ⟨(a (6,13) (by decide)).symm,a (14,19) (by decide),a (13,14) (by decide)⟩

variable (n : Bool → ℕ)

abbrev W := Site V n
def left : W n := .inl 4
def right : W n := .inl 12
def initial := paint 0 ∘ support.fold n
def outside := support.long n

theorem seed (k : Fin 6) : family (paint k) := ⟨k,letter,distinct,rfl⟩

theorem legal : Vertex.Proper (outside n) (initial n) :=
  (closed.extend (seed 0) n).proper

/-- With the edge removed, no number of whole-component exchanges
can separate its ends. There is no bound on either strip length. -/
theorem locked {q : W n → Ink} (path : Vertex.Route (outside n) (initial n) q) :
    q (left n) = q (right n) := by
  obtain ⟨k,g,_,e⟩ := ((closed.route (seed 0)).mp path).2.1
  change (q ∘ Sum.inl : V → Ink) 4 = (q ∘ Sum.inl : V → Ink) 12
  rw [e]
  exact congrArg g ((show ∀ i, row i 4 = row i 12 by decide +kernel) k)

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
