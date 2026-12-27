import MettapediaFourColor.LocalPortFloodRimTriangle

/-!
# A private exceptional position supplies the same marked exterior
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5) {L : Layout n k}
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "rim" => L.z geo d deg s ord
local notation "hole" => Wheel.core H d.fst

open PhysicalKempeBoundary

variable {A : Set (Fin k)} {o : Fin k} {v : W}

theorem one_exception (surf : Surface H) (test : Test L A)
    (edge : EdgeOnly k) (single : SinglePetal L)
    (mark : ∀ i ∈ A, Twin L i) (site : ¬Twin L o)
    (small : ExceptBall H v 3 d.fst) (found : rim o = v) :
    OneException H hole rim (· ∈ A) o := by
  have B : Band H hole rim := band geo d deg s ord
  have ind (i j) (e : H.Adj (rim i) (rim j)) : Near i j := by
    rcases L.consecutive geo d deg s ord i j e with f|f
    · exact .inr f.symm
    exact .inl f.symm
  have zone (i) : ExceptBall H v 1 (rim i) := by
    obtain ⟨_,u,e,f⟩ := L.outermost geo d deg s ord i
    exact (small.step e).step f
  refine ⟨surf,connected_core H d.fst,B,ind,edge,rim_triangle geo d deg s ord surf.twice single,
    ?_,?_,fun i h => twin geo d deg s ord (mark i h),?_,?_,?_⟩
  · intro i ne
    exact (zone i).low fun e => ne (B.inj (e.trans found.symm))
  · intro i far w e
    apply ((zone i).step e).low
    rintro rfl
    exact far (ind _ _ (by rwa [found]))
  · intro i
    obtain ⟨_,u,e,f⟩ := L.outermost geo d deg s ord i
    exact ⟨_,.inr e,f.symm⟩
  · intro i c _
    rcases test.early i c with t|⟨j,e,h,t⟩|u
    · exact .inl (twin geo d deg s ord t)
    · exact .inr (.inl ⟨j,e,h,fun f => site (f ▸ t),twin geo d deg s ord t⟩)
    exact .inr (.inr u)
  exact fun i a j b =>
    (L.spaced_layer geo d deg s ord test.gap).independent _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩

theorem OneException.finish (f : OneException H hole rim (· ∈ A) o)
    {order : Fin k → ℕ} (fields : WheelFields H)
    (free : o ∉ A) (pick : Outward (· ∈ A) o order) {a b : Fin k}
    (l : Near o a) (r : Near o b) (ne : a ≠ b)
    (test : Test L A) (solve : L.Strategy A) (divide : Divides (Wheel.puncture H d.fst) rim) :
    Nonempty (H.Coloring Color) := by
  let _ := Fintype.ofFinite W
  obtain ⟨p,h⟩ := fields d
  have field : FieldOn H (Ports hole) :=
    ⟨p,fun _ _ e u w => h e (port_iff.mp u) (port_iff.mp w)⟩
  obtain ⟨col,_⟩ := finish_ties geo d deg s ord
    (f.outward field free pick l r ne) test solve divide
  exact ⟨col⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
