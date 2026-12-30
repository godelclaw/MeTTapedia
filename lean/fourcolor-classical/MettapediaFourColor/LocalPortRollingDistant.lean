import MettapediaFourColor.LocalPortRollingLength

/-!
# The last two hexagons are reserved at each distant destination
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {geo : WheelGeometricDomain.Data R} {t u v : Flag G}

open Current
namespace Flag

def destination (geo : WheelGeometricDomain.Data R) (s : Starts G) :=
  (atTime geo s.val (length geo s)).z

abbrev Distant (geo : WheelGeometricDomain.Data R) (v : W) :=
  {s : Starts G // 6 ≤ length geo s ∧ destination geo s = v}

abbrev Neighbours (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  {a // G.Adj v a ∧ G.degree a = 6}

variable {h : W}

/-- Site zero is the penultimate hexagon. Site one is the last. -/
def lastPair (s : Distant geo h) (i : Fin 2) : Positions geo :=
  ⟨s.val,⟨length geo s.val - 6 + i.val,by have := s.property.1; omega⟩⟩

theorem last_injective :
    Function.Injective (fun t : Distant geo h × Fin 2 => lastPair t.1 t.2) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ e
  have eq : s.val = t.val := congrArg Sigma.fst e
  have := Subtype.ext eq
  subst t
  have z : length geo s.val - 6 + i.val = length geo s.val - 6 + j.val :=
    congrArg (fun p : Positions geo => p.2.val) e
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel z))

theorem last_adj (s : Distant geo h) (i : Fin 2) :
    G.Adj h (visit geo (lastPair s i)).z := by
  have long := s.property.1
  have e : (atTime geo s.val (length geo s.val)).z = h := s.property.2
  obtain ⟨n,num⟩ : ∃ n, length geo s.val = n+6 := ⟨length geo s.val - 6,by omega⟩
  rw [num,at_succ,at_succ] at e
  change G.Adj h (atTime geo s.val (length geo s.val - 6 + i.val + 4)).z
  rw [num,Nat.add_sub_cancel]
  suffices G.Adj (step geo (step geo (atTime geo s.val (n+4)))).z
      (atTime geo s.val (n + i.val + 4)).z from
    (congrArg (fun x => G.Adj x (atTime geo s.val (n + i.val + 4)).z) e).mp this
  let point := step geo (step geo (atTime geo s.val (n+4)))
  fin_cases i
  · exact point.xz.symm
  change G.Adj point.z (atTime geo s.val (n + 1 + 4)).z
  have eq : n + 1 + 4 = n + 4 + 1 := by omega
  rw [eq,at_succ]
  exact point.yz.symm

theorem distant_bound (geo : WheelGeometricDomain.Data R) (safe : Separated geo)
    (h : W) :
    Nat.card (Distant geo h) * 2 ≤ Nat.card (Neighbours G h) := by
  obtain ⟨f,eq⟩ := positions geo safe
  let g (t : Distant geo h × Fin 2) : Neighbours G h :=
    ⟨(f (lastPair t.1 t.2)).val,by rw [eq]; exact last_adj _ _,(f _).property⟩
  have one : Function.Injective g := fun _ _ e =>
    last_injective (f.injective (Subtype.ext
      (congrArg (fun u : Neighbours G h => u.val) e)))
  have bound := Nat.card_le_card_of_injective g one
  rw [Nat.card_prod,Nat.card_fin] at bound
  exact bound

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
