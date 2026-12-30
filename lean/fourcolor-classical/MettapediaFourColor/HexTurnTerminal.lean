import MettapediaFourColor.HexTurnAlign
import MettapediaFourColor.LocalPortJunctionTrip

/-!
# Test the two palettes independently on the unchanged vertices
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

open Chamber.SideBit.Junction (Solves Trip Balanced solve)

/-- Only edges off the chains and comparisons between their posts are
present in this system. It never uses an interior shade as a variable. -/
inductive Compare (G : SimpleGraph V) (l r w : V → F2) (c : F2) : V → V → F2 → Prop
  | outside {u v : V} : l u = r u → l v = r v → G.Adj u v → r u = c → r v = c →
      Compare G l r w c u v 1
  | middle {x u v : V} : Mark l r x → ¬ Tip G l r x → Posts G l r c x u v →
      Compare G l r w c u v 0
  | tip {x u v : V} : Mark l r x → Tip G l r x → w x = c → Posts G l r c x u v →
      Compare G l r w c u v 0

variable {w : V → F2}

theorem sum_zero {a b : F2} : a + b = 0 ↔ a = b :=
  ⟨fun h => add_right_cancel (h.trans (zmod2_add_self b).symm),
    fun e => e.symm ▸ zmod2_add_self a⟩

theorem solves_ends : Solves (Compare G l r w c) p ↔ KeepsEnds G l r w c p := by
  constructor
  · intro s
    exact ⟨⟨fun _ _ a b e u v => (f2_add_eq_one_iff_ne _ _).mp
      (s (.outside a b e u v)),fun _ m t =>
      posts_iff.mpr fun _ _ z => sum_zero.mp (s (.middle m t z))⟩,
      fun _ m t d => posts_iff.mpr fun _ _ z => sum_zero.mp (s (.tip m t d z))⟩
  rintro ⟨⟨a,b⟩,d⟩ u v j witness
  cases witness with
  | outside e f g k n => exact (f2_add_eq_one_iff_ne _ _).mpr (a e f g k n)
  | middle m t z => exact sum_zero.mpr (posts_iff.mp (b m t) z)
  | tip m t h z => exact sum_zero.mpr (posts_iff.mp (d m t h) z)

theorem Compare.only_exterior {d : F2} (a : Compare G l r w c x y d) :
    l x = r x ∧ l y = r y ∧ r x = c ∧ r y = c := by
  cases a with
  | outside f g _ i j => exact ⟨f,g,i,j⟩
  | middle _ _ p | tip _ _ _ p => exact p.2.2

def InPhase (G : SimpleGraph V) (l r : V → F2) :=
  ∃ p, Proper G p ∧ Aligned G l r (fun x => (p x).1)

def ParityPlan (G : SimpleGraph V) (l r : V → F2) (c : F2) :=
  ∃ w, Aligned G l r w ∧ Balanced (Compare G l r w c)

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Wires G l r)
include geo h

theorem Wires.compare_iff (a : Aligned G l r w) :
    Balanced (Compare G l r w c) ↔ HalfField G w c := by
  rw [← solve]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨q,s,_⟩ := (h.ends_iff geo a.1 a.2).mp (solves_ends.mp hp)
    exact ⟨h.weak_shift geo a,q,s⟩
  rintro ⟨_,p,s⟩
  exact ⟨p,solves_ends.mpr ((h.ends_iff geo a.1 a.2).mpr ⟨p,s,fun _ _ => rfl⟩)⟩

theorem Wires.parity_iff :
    ParityPlan G l r c ↔ ∃ p, Choice G l r c p := by
  constructor
  · rintro ⟨w,a,b⟩
    have d := (h.compare_iff geo a).mp b
    obtain ⟨p,k⟩ := d.shades
    exact ⟨p,(h.choice_iff geo).mpr ⟨w,p,a,d,k,fun _ _ => rfl⟩⟩
  rintro ⟨p,b⟩
  obtain ⟨w,_,a,u,_⟩ := (h.choice_iff geo).mp b
  exact ⟨w,a,(h.compare_iff geo a).mpr u⟩

theorem Wires.plans_iff (disks : DiskCuts R) :
    InPhase G l r ↔ ParityPlan G l r 0 ∧ ParityPlan G l r 1 := by
  constructor
  · rintro ⟨p,a,b⟩
    exact ⟨⟨_,b,(h.compare_iff geo b).mpr (a.half_field 0)⟩,
      ⟨_,b,(h.compare_iff geo b).mpr (a.half_field 1)⟩⟩
  rintro ⟨⟨u,i,t⟩,v,j,s⟩
  obtain ⟨p,a,b,_⟩ := h.arrange geo disks i j
    ((h.compare_iff geo i).mp t) ((h.compare_iff geo j).mp s)
  exact ⟨p,a,b⟩

/-- Each side tests just two comparisons per path, in addition to
the common middle and all its exterior edges. -/
theorem Wires.two_ends (disks : DiskCuts R) :
    InPhase G l r ↔ (∃ p, Choice G l r 0 p) ∧ (∃ q, Choice G l r 1 q) := by
  rw [h.plans_iff geo disks,h.parity_iff geo,h.parity_iff geo]

end
end FourColor.HexTurn
