import MettapediaFourColor.ShoreJoin
import MettapediaFourColor.HexBeltPatches

/-!
# Forcing a repeated name or three distinct names by smaller planar maps

The five-vertex path forces an opposite equality. Two disjoint stars
force the three alternating corner colours to differ. The region
quotient retains all other vertices and all unequal-label darts.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {K : Set W} {X Y : Fin 6 → W}
open Shores

def Available (H : SimpleGraph W) (K : Set W) (X : Fin 6 → W) (x : Rim) :=
  ∃ q, ColourOn H K q ∧ q ∘ X = x

variable (s : Belt H K X Y)
include s

theorem Belt.proper (x : Rim) (h : Available H K X x) : Proper x := by
  obtain ⟨q,ok,rfl⟩ := h
  exact fun i => ok (s.l _) (s.l _) (s.inner i)

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (con : H.Connected)
  (small : Region.Supply H)
include geo con small

theorem Belt.triangle : ∃ x, Available H K X x ∧ Three x := by
  have l : X 0 ∈ first X Y := by simp [first]
  have r : X 4 ∈ last X Y := by simp [last]
  have y : Y 1 ∈ first X Y := by simp [first]
  have z : Y 2 ∈ last X Y := by simp [last]
  obtain ⟨a,b,sep⟩ := s.triangle_patches
  let d : H.Dart := ⟨(X 0,Y 0),(s.across _ _).mpr (by decide)⟩
  obtain ⟨p,h⟩ := Region.pair geo con a b sep d l
    (show Y 0 ∈ first X Y by simp [first]) small
  have left (i) (t : i ∈ first X Y) : i ∉ last X Y := Set.disjoint_left.mp sep t
  have right (i) (t : i ∈ last X Y) : i ∉ first X Y := Set.disjoint_right.mp sep t
  have u : X 2 ∉ first X Y :=
    fun m => s.inj.ne (by decide : (2 : Fin 6) ≠ 0) (s.first_inside (s.l _) m)
  have v : X 2 ∉ last X Y :=
    fun m => s.inj.ne (by decide : (2 : Fin 6) ≠ 4) (s.last_inside (s.l _) m)
  have col : ColourOn H K p := by
    intro i j mi mj e
    exact h.edge e (fun x x' => e.ne ((s.first_inside mi x).trans (s.first_inside mj x').symm))
      (fun x x' => e.ne ((s.last_inside mi x).trans (s.last_inside mj x').symm))
  have g : p (X 0) = p (Y 1) := h.left _ l _ y
  have f : p (X 4) = p (Y 2) := h.right _ r _ z
  have k := h.edge ((s.across 2 1).mpr (by decide)) (fun w => (u w).elim)
    (fun w => (v w).elim)
  have n := h.edge ((s.across 2 2).mpr (by decide)) (fun w => (u w).elim)
    (fun w => (v w).elim)
  have m := h.edge (s.outer 1) (fun _ => right _ z) (fun w => (left _ y w).elim)
  refine ⟨_,⟨p,col,rfl⟩,?_⟩
  simp only [Three,Function.comp_apply,g,f]
  exact ⟨k.symm,m,n⟩

theorem Belt.opposite : ∃ x, Available H K X x ∧ Opp x 0 := by
  have far := s.long geo
  have hit : Region.Patch H (Y 1) (path X Y) :=
    along ((s.across 0 0).mpr (by decide)) (s.outer 0) (s.outer 1)
      ((s.across 3 2).mpr (by decide)).symm far
  have sep : Disjoint (path X Y) {X 1} := by
    rw [Set.disjoint_singleton_right]
    intro m
    rcases s.path_inside (s.l 1) m with h|h
    · exact s.inj.ne (by decide : (1 : Fin 6) ≠ 0) h
    exact s.inj.ne (by decide : (1 : Fin 6) ≠ 3) h
  let d : H.Dart := ⟨(X 0,Y 0),(s.across _ _).mpr (by decide)⟩
  obtain ⟨p,g⟩ := Region.pair geo con hit (Region.singleton _) sep d
    (show X 0 ∈ path X Y by simp [path]) (show Y 0 ∈ path X Y by simp [path]) small
  have col : ColourOn H K p := by
    intro i j mi mj e
    refine g.edge e ?_ (fun u v => e.ne ((show i = X 1 from u).trans (show X 1 = j from
      (show j = X 1 from v).symm)))
    intro u v
    rcases s.path_inside mi u with rfl|rfl <;> rcases s.path_inside mj v with rfl|rfl
    exacts [e.ne rfl,far e,far e.symm,e.ne rfl]
  exact ⟨_,⟨p,col,rfl⟩,g.left _ (by simp [path]) _ (by change X 3 ∈ _; simp [path])⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
