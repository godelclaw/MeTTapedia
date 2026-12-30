import MettapediaFourColor.LocalPortSpinAxis

/-!
# The lower and upper sets of edges
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {V : Type}

def mapEnds (r : Equiv.Perm V) (e : V × V) := (r e.1,r e.2)

def fifth (r : Equiv.Perm V) := ∀ i, r (r (r (r (r i)))) = i

def spread (r : Equiv.Perm V) (l : Edges V) : Edges V :=
  let f := mapEnds r
  l.flatMap fun e => [e,f e,f (f e),f (f (f e)),f (f (f (f e)))]

def Stable (r : Equiv.Perm V) (l : Edges V) :=
  ∀ e ∈ l, mapEnds r e ∈ l

theorem stable {r : Equiv.Perm V} (h : fifth r) (l : Edges V) :
    Stable r (spread r l) := by
  intro e m
  obtain ⟨a,t,k⟩ := List.mem_flatMap.mp m
  refine List.mem_flatMap.mpr ⟨a,t,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k ⊢
  rcases k with rfl|rfl|rfl|rfl|rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inl (Prod.ext (h _) (h _))

theorem Stable.back {r : Equiv.Perm V} {l : Edges V} (h : Stable r l) (d : fifth r) :
    Stable r.symm l := by
  intro e he
  let f := mapEnds r
  have inv (i : V) : r.symm i = r (r (r (r i))) := by
    apply r.injective
    rw [r.apply_symm_apply,d]
  have e' : mapEnds r.symm e = f (f (f (f e))) := Prod.ext (inv _) (inv _)
  rw [e']
  exact h _ (h _ (h _ (h _ he)))

def core : Edges Base := spread spinA [
  (1,2), (1,7), (1,15), (6,7), (6,15), (6,16), (6,17), (6,30), (7,17), (7,18), (16,17),
  (16,30), (16,31), (16,32), (16,45), (17,18), (17,32), (18,32), (18,33), (31,32),
  (31,45), (31,46), (31,60), (32,33), (32,46), (32,47), (33,47), (33,48), (46,47),
  (46,60), (46,61), (46,62), (46,75), (47,48), (47,62), (47,63), (48,63), (61,62),
  (61,75), (61,76), (61,90), (62,63), (62,76), (62,77), (63,77), (63,78), (76,77),
  (76,90), (77,78)]

def strip : Edges Band := spread spinD [
  (0,15), (0,29), (0,16), (1,16), (1,17), (2,17), (15,16), (15,29), (15,30), (15,44),
  (16,17), (16,30), (16,31), (17,31), (17,32), (30,31), (30,44), (31,32)]

def options : Edges Base := spread spinA [(1,6),(7,9)]

/-- Use the opposite diagonal at the first corner and the radial
diagonal at the other four. -/
def chosen : Edges Base := [
  (2,8), (3,10), (4,12), (5,14), (7,15)]

theorem fifth_base : fifth spinA := by unfold fifth; decide +kernel
theorem fifth_band : fifth spinD := by unfold fifth; decide +kernel
theorem fifth_seam : fifth spinS := by unfold fifth; decide +kernel
theorem core_stable : Stable spinA core := stable fifth_base _
theorem strip_stable : Stable spinD strip := stable fifth_band _
theorem options_stable : Stable spinA options := stable fifth_base _

set_option maxRecDepth 8192 in
theorem chosen_in : ∀ e ∈ chosen, e ∈ options ∨ e.swap ∈ options := by decide +kernel

end
end FourColor.Augment.Local.Port.Vertex.Spin
