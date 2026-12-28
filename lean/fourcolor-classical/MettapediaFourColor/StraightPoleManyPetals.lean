import MettapediaFourColor.StraightPoleWindowsField
import MettapediaFourColor.LocalPortPlateExterior

/-!
# Opening a hub together with two or more petals
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port Port.Wheel Port.Dual Height.Flood RimWord Fin.NatCast

open Parallel.Ternary.Window

variable {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
include geo degree

theorem many_petal_field (surf : Surface G) (clear : ¬CrowdedHigh G)
    {keep : Index n → Bool}
    (two : ∃ i j, i ≠ j ∧ keep i = false ∧ keep j = false) :
    ∃ p, Vertex.Proper (MultiArc.graph keep R d) p := by
  classical
  let _ := Fintype.ofFinite W
  let U := Ports {v | MultiArc.hidden keep R d v}
  have hub : d.fst ∉ U := fun m => port_iff.mp m (.inl rfl)
  have miss (i) (hi : keep i = false) : petal R d (-i) ∉ U :=
    fun m => port_iff.mp m (.inr ⟨i,hi,rfl⟩)
  have ne {i j : Index n} (h : i ≠ j) : petal R d (-i) ≠ petal R d (-j) :=
    fun e => h (neg_injective (petal_injective R d geo.cyclic degree e))
  obtain ⟨i,j,h,hi,hj⟩ := two
  have wide : Broad G U := by
    intro x out
    have mem : MultiArc.hidden keep R d x :=
      Classical.byContradiction fun no => out (port_iff.mpr no)
    rcases mem with rfl | ⟨k,hk,rfl⟩
    · exact ⟨hub,_,miss i hi,petal_adjacent R d (-i),_,miss j hj,
        (petal_adjacent R d (-j)).ne.symm,ne h.symm,.inl (petal_adjacent R d (-j))⟩
    obtain ⟨l,hl,diff⟩ : ∃ l, keep l = false ∧ l ≠ k := by
      by_cases m : i = k
      · exact ⟨j,hj,m ▸ h.symm⟩
      exact ⟨i,hi,m⟩
    exact ⟨out,_,hub,(petal_adjacent R d (-k)).symm,_,miss l hl,ne diff,
      (petal_adjacent R d (-l)).ne.symm,.inr (petal_adjacent R d (-l))⟩
  obtain ⟨p,proper⟩ := exterior_field surf (sides geo) (square geo) wide
    ⟨_,hub⟩ (fun e => clear e.global)
  exact ⟨p,fun _ _ e => proper e.2.2 (port_iff.mpr e.1) (port_iff.mpr e.2.1)⟩

theorem many_route (disk : MultiDisks geo) (surf : Surface G) (clear : ¬CrowdedHigh G)
    {f : Index n → ℕ} (works : Works f)
    (two : ∃ i j, i ≠ j ∧ keeps f i = false ∧ keeps f j = false)
    (hit : Matches f (fun i => G.degree (petal R d (-i)))) :
    ∃ p q, Vertex.Proper (MultiArc.graph (keeps f) R d) p ∧
      Vertex.Route (MultiArc.graph (keeps f) R d) p q ∧ Vertex.Proper G q := by
  obtain ⟨p,ok⟩ := many_petal_field geo d degree surf clear two
  obtain ⟨k,plan,win,_⟩ := works
  have run (i) (h : keeps f i = false) : G.degree (petal R d (-i)) = width f i + 4 := by
    have eq := (hit i).resolve_left (by simpa [keeps] using h)
    have low := geo.minimum_degree (petal R d (-i))
    rw [width,ite_eq_right (by simp [h]),← eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) low)).symm
  obtain ⟨q,r,g⟩ := multi_from geo d degree disk plan win run ok
  exact ⟨p,q,ok,r,g⟩

end
end FourColor.Augment.Local.Straight.Surround
