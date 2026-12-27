import MettapediaFourColor.LocalPortDiamondScores
import MettapediaFourColor.LocalPortDiamondRestore

/-!
# Exact amplification in a common class around a diamond
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}

structure Disks (G : SimpleGraph W) (x t y h : W) (b : Fin 8 → W) : Prop where
  outer : Divides (erase G (Core x t y h)) b
  hub : Divides (erase G (· = h)) (hubs x t y b)
  next : Divides (erase G (· = h)) (fun i => hubs x t y b (i + 1))

def Flux (f : Fin 6 → ℤ) :=
  f 1 = 2 * (f 0 + f 2) ∧ f 4 = f 0 + f 2 ∧
  f 3 = f 0 + (f 0 + f 2) ∧ f 5 = f 2 + (f 0 + f 2)

theorem alone : erase G (Core x t y h) ≤ erase G (· = h) := by
  intro i j a
  exact ⟨fun e => a.1 (.inr (.inr (.inr e))),fun e => a.2.1 (.inr (.inr (.inr e))),a.2.2⟩

namespace Rows
attribute [local instance] Classical.propDecidable

variable [G.LocallyFinite] [Fintype W] [DecidableEq W] (geo : WheelGeometricDomain.Data R)
  (f : Rows R x t y h b) (disks : Disks G x t y h b)
  {P : (W → Ink) → Prop}

include geo f disks

omit [Fintype W] [DecidableEq W] in
theorem avoids [Finite W] (s : Stable (erase G (Core x t y h)) P)
    (no : ∀ q, P q → ¬ Vertex.Proper G q)
    (ok : Vertex.Proper (erase G (· = h)) p) (hp : P p) :
    ¬ Trap (p ∘ hubs x t y b) := by
  classical
  let _ := Fintype.ofFinite W
  have edges (i : Fin 8) : (erase G (Core x t y h)).Adj (b i) (b (i + 1)) := by
    obtain ⟨_,_,a⟩ := f.sector i
    exact ⟨f.far geo i,f.far geo _,(Corner.rotate _ geo.triangular a).1.symm⟩
  have out : ∀ q ∈ slice (erase G (Core x t y h)) P, ¬ Fill (q ∘ b) :=
    fun q hq => f.empty geo s no (Finset.mem_filter.mp hq).2
  have hq : p ∈ slice (erase G (Core x t y h)) P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ a => ok (alone a),hp⟩
  have e : p ∘ hubs x t y b = inside (p ∘ b) (p t) (p x) (p y) := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact free disks.outer s.closed edges out (original hq) (f.exterior ok)

theorem flux (s : Stable (erase G (Core x t y h)) P)
    (no : ∀ q, P q → ¬ Vertex.Proper G q) :
    Flux (fun i => count P G h (hubs x t y b i)) := by
  have hs := s.larger alone
  have cl := hs.closed
  have a := equations disks.hub cl (fun p hp i => cl.good p hp ⟨(f.top.spoke i).symm.ne,
    (f.top.spoke _).symm.ne,f.top.edge geo.triangular i⟩)
    (fun p hp => f.top.full hs no (Finset.mem_filter.mp hp).2.2 (cl.good p hp))
    (fun p hp => f.avoids geo disks s no (cl.good p hp) (Finset.mem_filter.mp hp).2.2)
  simp only [f.top.opening_count hs] at a
  have d := f.top.six_counts geo.triangular disks.hub hs no
  have e := (f.top.add 1).six_counts geo.triangular disks.next hs no
  change count P G h (hubs x t y b 1) - count P G h (hubs x t y b 4) =
    count P G h (hubs x t y b 3) - count P G h (hubs x t y b 0) at e
  simp only [Flux]
  omega

end Rows

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
