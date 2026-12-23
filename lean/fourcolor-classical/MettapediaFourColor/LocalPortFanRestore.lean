import MettapediaFourColor.LocalPortFanEnds

/-!
# Extending a complete colouring over the fan

The length of the path is arbitrary. No edge outside the wheel changes
colour constraints, and no exterior vertex changes colour. The root
can have any degree. In the even case so can the tip.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n : ℕ}
namespace Fan
variable {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}
open PhysicalKempeBoundary

theorem restore (F : Frame G x P Y) {p : V → Ink}
    (J : Region.Joint G (body x P Y) (endpiece P Y) p)
    (run : ∀ i : Index n, i.val < n + 3 → Thin G x P Y i)
    (tip_thin : (n + 3) % 2 = 1 → Thin G x P Y (tip n)) :
    ∃ c : Index n → Ink, ∀ i, c i ≠ p x ∧ c i ≠ c (i+1) ∧ Clear G x (P i) p (c i) := by
  obtain ⟨v,hv,vu,cv⟩ := ends F J tip_thin
  obtain ⟨f,first,last,step⟩ := thread J vu
  let c (i : Index n) :=
    if i.val < n+3 then f (i.val+1) else if i = tip n then v else p (P (root n))
  have early (i : Index n) (l : i.val < n + 3) : c i = f (i.val+1) := ite_eq_left l
  have ct : c (tip n) = v := by simp [c,tip]
  have cr : c (root n) = p (P (root n)) := by simp [c,root,tip]
  refine ⟨c,fun i => ?_⟩
  by_cases small : i.val < n+3
  · obtain ⟨_,ha,hb,hc⟩ := step i small
    rw [early i small]
    refine ⟨ha,?_,?_⟩
    · have eq := advance i (by omega)
      by_cases next : (i+1).val < n+3
      · rw [early _ next,← eq]
        exact (step _ next).1
      have end_eq : i+1 = tip n := Fin.ext (by rw [eq]; dsimp [tip]; omega)
      rw [end_eq,ct,show i.val + 1 = n + 3 by omega]
      exact last
    intro z off e
    rcases run i small z off e with rfl|rfl
    · exact hb
    exact hc
  rcases (show i = tip n ∨ i = root n by
    rcases (show i.val = n+3 ∨ i.val = n+4 by omega) with a|a
    · exact .inl (Fin.ext a)
    exact .inr (Fin.ext a)) with rfl|rfl
  · rw [tips,ct,cr]
    exact ⟨hv,vu,cv⟩
  rw [wrap,cr,early 0 (by simp)]
  refine ⟨spoke_clear F J (by simp [root]),?_,keep_root F J⟩
  rw [← first]
  exact (step 0 (by simp)).1

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (deg : G.degree d.fst = n + 5)

theorem extend {p : V → Ink} (J : Region.Joint G
    (body d.fst (petal R d) (before geo d deg)) (endpiece (petal R d) (before geo d deg)) p)
    (run : ∀ i : Index n, i.val < n + 3 → G.degree (petal R d i) = 5)
    (tip_five : (n + 3) % 2 = 1 → G.degree (petal R d (tip n)) = 5) :
    ∃ full : G.Coloring Color, ∀ v ∉ core G d.fst, palette (full v) = p v := by
  have F := read geo d deg
  obtain ⟨c,h⟩ := restore F J (fun i l => thin geo d deg i (run i l))
    (fun o => thin geo d deg _ (tip_five o))
  let q := fun v : EvenWheelAmbientModel.Exterior R d (n := n) => p v.val
  have ok : Vertex.Proper (EvenWheelAmbientModel.exterior R d) q :=
    fun {v w} e => exterior F J ⟨Layout.off geo d deg v,Layout.off geo d deg w,e⟩
  have done : Fill (EvenWheelAmbientModel.attach R d (n := n)) q (p d.fst) c :=
    fun i => ⟨(h i).1,(h i).2.1,fun v e => (h i).2.2 _ (Layout.off geo d deg v) e⟩
  obtain ⟨C,agrees,_⟩ := install ok done
  let E := EvenWheelAmbientModel.iso R d geo.cyclic deg geo.triangular geo.triangle_facial
  let full : G.Coloring Color := .mk (fun v => C (E.symm v))
    (fun e => C.valid (E.symm.map_adj_iff.mpr e))
  refine ⟨full,fun v hv => ?_⟩
  let w : EvenWheelAmbientModel.Exterior R d (n := n) :=
    ⟨v,(not_or.mp hv).1,fun i e => (not_or.mp hv).2 (e.symm ▸ petal_adjacent R d i)⟩
  change palette (C (E.symm v)) = _
  rw [show E.symm v = Sum.inl w from E.symm_apply_apply (Sum.inl w)]
  exact agrees w

include geo deg in
theorem colour (con : G.Connected) (smaller : Region.Supply G)
    (run : ∀ i : Index n, i.val < n + 3 → G.degree (petal R d i) = 5)
    (tip_five : (n + 3) % 2 = 1 → G.degree (petal R d (tip n)) = 5) :
    Nonempty (G.Coloring Color) := by
  obtain ⟨_,J⟩ := joint (read geo d deg) geo con smaller
  obtain ⟨full,_⟩ := extend geo d deg J run tip_five
  exact ⟨full⟩

end Fan
end
end FourColor.Augment.Local.Port.Wheel
