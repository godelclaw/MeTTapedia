import MettapediaFourColor.LocalPortMinorityLanes
import MettapediaFourColor.LocalPortPrismOpen

/-!
# Four of the five diameters are available to a stalled field

The centre is put back after the switches. A double opening has
exactly two bad edges, both incident to the centre. Both ends are
chosen in the same exterior field.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

open SimpleGraphDartRotation Moment
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {p q : W → Ink} {z : Fin 10 → W} {x : W}

def Double (H : SimpleGraph W) (x u v : W) (f : W → Ink) :=
  u ≠ v ∧ H.Adj x u ∧ H.Adj x v ∧ Vertex.Proper (erase H (· = x)) f ∧
  ∀ y, H.Adj x y → (f y = f x ↔ y = u ∨ y = v)

variable [DecidableEq W]

theorem put (row : RimAt R x z) (ok : Vertex.Proper (erase H (· = x)) q)
    {i j : Fin 10} (ne : i ≠ j) (zero : PairAt (q ∘ z) i j) :
    Double H x (z i) (z j) (Function.update q x 0) := by
  refine ⟨row.dist.ne ne,row.spoke i,row.spoke j,?_,?_⟩
  · intro a b edge
    rw [Function.update_of_ne edge.1,Function.update_of_ne edge.2.1]
    exact ok edge
  intro y adj
  rw [Function.update_of_ne adj.symm.ne,Function.update_self]
  obtain ⟨l,rfl⟩ := row.covers adj
  rw [row.dist.eq_iff,row.dist.eq_iff]
  exact zero _

def Solved (H : SimpleGraph W) (x : W) (z : Fin 10 → W) (p : W → Ink) :=
  ∃ q, Vertex.Route (erase H (· = x)) p q ∧ ∃ c,
    Vertex.Proper H (Function.update q x c) ∨ ∃ i, Defect H x (z i) (Function.update q x c)

def Can (H : SimpleGraph W) (x : W) (p : W → Ink) (u v : W) :=
  ∃ q, Vertex.Route (erase H (· = x)) p q ∧ Double H x u v (Function.update q x 0)

theorem alternative [Fintype W] (row : RimAt R x z) (disk : PlanarCuts (erase H (· = x)) z)
    (ok : Vertex.Proper (erase H (· = x)) p) (no : ¬ Solved H x z p) :
    Stalled (Measure.ofClass disk p) := by
  intro w pos c
  obtain ⟨q,path,rfl⟩ := (Measure.positive disk ok).mp pos
  have good := Vertex.route_proper ok path
  have full : Moment.Full (q ∘ z) := by
    by_contra miss
    obtain ⟨a,h⟩ := Prism.fill row good miss
    exact no ⟨q,path,a,.inl h⟩
  obtain ⟨i,rfl⟩ := full c
  by_contra none
  refine no ⟨q,path,q (z i),.inr ⟨i,(row.replace _ _ _).mpr ⟨good,fun j e => ?_,rfl⟩⟩⟩
  exact Classical.byContradiction fun ne => none ⟨j,i,ne,e,rfl⟩

variable [Finite W]

theorem route_pairs (row : RimAt R x z) (disk : PlanarCuts (erase H (· = x)) z)
    (ok : Vertex.Proper (erase H (· = x)) p) (no : ¬ Solved H x z p) :
    ∃ k t, Fits t k (p ∘ z) ∧ ∀ i j, Permit t i j →
      Can H x p (z (site k 0 i)) (z (site k 5 j)) := by
  let _ := Fintype.ofFinite W
  obtain ⟨k,t,fit,all⟩ := universal_piece disk ok (alternative row disk ok no)
  refine ⟨k,t,fit,fun i j permit => ?_⟩
  obtain ⟨w,good,zero⟩ := place k permit
  obtain ⟨q,path,rfl⟩ := all w good
  exact ⟨q,path,put row (Vertex.route_proper ok path) (separated k i j) zero⟩

def success (H : SimpleGraph W) (x : W) (z : Fin 10 → W) (p : W → Ink) (i : Id) :=
  Can H x p (z (start i)) (z (start i + 5))

theorem diameters (row : RimAt R x z) (disk : PlanarCuts (erase H (· = x)) z)
    (ok : Vertex.Proper (erase H (· = x)) p) :
    Solved H x z p ∨ ∃ d : Id, ∀ i ≠ d, success H x z p i := by
  by_cases solved : Solved H x z p
  · exact .inl solved
  obtain ⟨k,t,_,all⟩ := route_pairs row disk ok solved
  have positions : ∀ (k : Id) (t : Mode), ∃ d, ∀ i : Id, i ≠ d → ∃ j,
      Permit t j j ∧ ((site k 0 j = start i ∧ site k 5 j = start i + 5) ∨
        (site k 5 j = start i ∧ site k 0 j = start i + 5)) := by decide +kernel
  obtain ⟨d,h⟩ := positions k t
  refine .inr ⟨d,fun i ne => ?_⟩
  obtain ⟨j,perm,e⟩ := h i ne
  obtain ⟨q,path,a,b,c,s,ext⟩ := all j j perm
  unfold success
  rcases e with ⟨l,r⟩|⟨l,r⟩ <;> rw [← r,← l]
  · exact ⟨q,path,a,b,c,s,ext⟩
  exact ⟨q,path,a.symm,c,b,s,fun y adj => (ext y adj).trans or_comm⟩


end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
