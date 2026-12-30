import MettapediaFourColor.HexTurnSwitchTips

/-!
# Agreement on the direction of every marked edge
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

variable {w a b : V → F2}

theorem Aligned.subset (f : Aligned G l r a) (g : Aligned G l r b) (d : Mark a b x) :
    Mark l r x := by
  intro e
  exact d ((f.1 _ e).trans (g.1 _ e).symm)

theorem Aligned.propagate (f : Aligned G l r a) (g : Aligned G l r b)
    (dx : Mark l r x) (dy : Mark l r y) (e : G.Adj x y) (same : a x = b x) : a y = b y :=
  common_bit (f.2 dx dy e) (same.symm ▸ g.2 dx dy e)

/-- Reorienting entire paths between two choices still respects
every marked edge of the original problem. -/
theorem Aligned.compose (f : Aligned G l r a) (g : Aligned G l r b)
    (h : Aligned G a b w) : Aligned G l r w := by
  refine ⟨fun i e => (h.1 _ ((f.1 _ e).trans (g.1 _ e).symm)).trans (g.1 _ e),?_⟩
  intro i j di dj ij
  by_cases z : a i = b i
  · rw [h.1 _ z,h.1 _ (f.propagate g di dj ij z)]
    exact g.2 di dj ij
  exact h.2 z (fun t => z (f.propagate g dj di ij.symm t)) ij

def BestAligned (G : SimpleGraph V) (l r : V → F2) :=
  HalfField G r 1 ∧ ∀ w, HalfField G w 1 → Closer l r w → AlternatingOn G l r w → False

theorem best_aligned [Finite V] (f : Aligned G l r a) (g : Aligned G l r b)
    (s : HalfField G b 1) :
    ∃ t, Aligned G l r t ∧ BestAligned G a t ∧ ∀ i, a i = b i → t i = a i := by
  classical
  let _ := Fintype.ofFinite V
  let count (t : V → F2) := Finset.univ.filter (Mark a t)
  let A := Finset.univ.filter (fun t => Aligned G l r t ∧ HalfField G t 1 ∧
    ∀ i, a i = b i → t i = a i)
  obtain ⟨t,mt,least⟩ := Finset.exists_min_image A (fun w => (count w).card)
    ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,s,fun _ e => e.symm⟩⟩
  obtain ⟨align,h,fix⟩ := (Finset.mem_filter.mp mt).2
  refine ⟨t,align,⟨h,?_⟩,fix⟩
  intro u hu narrow alt
  have keep (i) (eq : a i = t i) : u i = t i :=
    (show a i = u i from Classical.byContradiction fun n => narrow.1 _ n eq).symm.trans eq
  have mu : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    f.compose align ⟨keep,alt⟩,hu,fun i e => (keep i (fix i e).symm).trans (fix i e)⟩
  apply (not_lt.mpr (least u mu))
  apply Finset.card_lt_card
  refine ⟨fun v d => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,narrow.1 _ (Finset.mem_filter.mp d).2⟩,?_⟩
  intro rev
  obtain ⟨i,di,eq⟩ := narrow.2
  exact (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨Finset.mem_univ _,di⟩))).2 eq

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Wires G l r)
include h

omit [Finite V] in
theorem Wires.nested (f : Aligned G l r a) (g : Aligned G l r b)
    (s : WeakField G a) (t : WeakField G b) : Wires G a b :=
  ⟨s,t,fun _ e => h.deg (f.subset g e),fun _ _ _ i j k =>
    h.thin (f.subset g i) (f.subset g j) (f.subset g k)⟩

include geo
theorem Wires.finish_aligned (disks : DiskCuts R) (s : HalfField G l 0)
    (best : BestAligned G l r) : HalfField G r 0 := by
  let _ := Fintype.ofFinite V
  obtain ⟨_,p⟩ := s.shades
  have free ⦃i⦄ (m : Mark l r i) (z : r i = 0) (t : Tip G l r i) : Freedom G l r 0 i := by
    refine (h.tip_freedom geo disks m t).resolve_right ?_
    intro other
    obtain ⟨u,v⟩ := best.1.shades
    obtain ⟨f,g,b⟩ := other u
    obtain ⟨w,j,k,d⟩ := h.improve_along geo m z t (v.rephase z g) b
    exact best.2 w j k d
  obtain ⟨q,u,v⟩ := h.process_with geo free p Finset.univ
  have alt : AlternatingOn G l r r := fun _ _ i j e => h.stripe geo i j e
  obtain ⟨t,ht,_⟩ := fill_shades u (fun _ _ => rfl) alt (fun i => v i (Finset.mem_univ _))
  exact ⟨h.t,t,ht⟩

/-- Two possibly different path orientations suffice. Keep all common
choices, and reorient only entire paths. -/
theorem Wires.arrange (disks : DiskCuts R) (f : Aligned G l r a) (g : Aligned G l r b)
    (s : HalfField G a 0) (t : HalfField G b 1) :
    ∃ p, Proper G p ∧ Aligned G l r (fun x => (p x).1) ∧
      ∀ i, a i = b i → (p i).1 = a i := by
  obtain ⟨v,j,u,w⟩ := best_aligned f g t
  have hap := h.nested f j s.1 u.1.1
  obtain ⟨p,hp,e⟩ := (hap.finish_aligned geo disks s u).complete u.1
  exact ⟨p,hp,(funext e : (fun x => (p x).1) = v).symm ▸ j,
    fun i a => (e i).trans (w i a)⟩

end
end FourColor.HexTurn
