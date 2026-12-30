import MettapediaFourColor.HexTurnAlign

/-!
# Joining branching components of two transversals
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

open Relation

/-- A gap has neither of the two shade witnesses. An overlap has both. -/
def Gap (l r : V → F2) (x : V) := Mark l r x ∧ r x = 0

def PentagonalGaps (G : SimpleGraph V) [G.LocallyFinite] (l r : V → F2) :=
  ∀ ⦃x⦄, Mark l r x → r x = 0 → G.degree x = 5

/-- Above degree five, a gap is entirely automatic when a common
marked neighbour witnesses each pair of posts of the same colour. -/
def Passages (G : SimpleGraph V) [G.LocallyFinite] (l r : V → F2) :=
  ∀ ⦃x⦄, Gap l r x → G.degree x = 5 ∨ (¬ Tip G l r x ∧ Bridged G l r x)

theorem PentagonalGaps.passages [G.LocallyFinite] (a : PentagonalGaps G l r) :
    Passages G l r := fun _ g => .inl (a g.1 g.2)

/-- Each component has at most one gap at an end. The overlaps can branch. -/
def SingleEnd (G : SimpleGraph V) (l r : V → F2) :=
  ∀ ⦃x y⦄, Gap l r x → Tip G l r x → Along G l r x y → Gap l r y → Tip G l r y → y = x

theorem SingleEnd.sectionAt (h : SingleEnd G l r) (d : Gap l r x) (t : Tip G l r x) :
    SectionOf G l r x (Along G l r x) := by
  have reached ⦃y⦄ (a : Along G l r x y) : Mark l r y := by
    cases a with
    | refl => exact d.1
    | tail _ e => exact e.2.1
  exact ⟨.refl,reached,fun _ _ a e b => a.tail ⟨reached a,b,e⟩,
    fun _ a z u => h d t a ⟨reached a,z⟩ u⟩

variable {w : V → F2}

/-- If some components have already been turned, an end in a remaining
component still has exactly the same marked neighbours. -/
theorem Aligned.residual_tip (a : Aligned G l r l) (b : Aligned G l r w)
    (dx : Mark l w x) (u : Tip G l w x) : Tip G l r x := by
  have old := a.subset b dx
  intro i j e di f dj
  exact u e (fun v => dx (a.propagate b di old e.symm v))
    f (fun v => dx (a.propagate b dj old f.symm v))

theorem Aligned.residual_gap (a : Aligned G l r l) (b : Aligned G l r w)
    (dx : Gap l w x) : Gap l r x := by
  have old := a.subset b dx.1
  exact ⟨old,(common_bit old dx.1).trans dx.2⟩

theorem SingleEnd.residual (h : SingleEnd G l r)
    (a : Aligned G l r l) (b : Aligned G l r w) : SingleEnd G l w := by
  intro i j di t path dj u
  refine h (a.residual_gap b di) (a.residual_tip b di.1 t) ?_
    (a.residual_gap b dj) (a.residual_tip b dj.1 u)
  clear dj u
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨a.subset b e.1,a.subset b e.2.1,e.2.2⟩

theorem Passages.residual [G.LocallyFinite] (h : Passages G l r)
    (a : Aligned G l r l) (b : Aligned G l r w) : Passages G l w := by
  intro i d
  have g := a.residual_gap b d
  rcases h g with k|⟨n,m⟩
  · exact .inl k
  have eq ⦃j⦄ (e : G.Adj i j) (v : l j = w j) : l j = r j :=
    Classical.byContradiction fun z => d.1 (a.propagate b z g.1 e.symm v)
  refine .inr ⟨fun t => n (a.residual_tip b d.1 t),?_⟩
  intro u v e f i' j' same ne
  have u' := eq e i'
  have v' := eq f j'
  have same' : r u = r v :=
    (u'.symm.trans i').trans (same.trans (j'.symm.trans v'))
  obtain ⟨y,k,j,p,q⟩ := m e f u' v' same' ne
  exact ⟨y,k,fun v => d.1 (a.propagate b j g.1 k.symm v),p,q⟩

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Web G l r) (low : Passages G l r) (single : SingleEnd G l r)
include geo h low single

theorem Web.finish (disks : DiskCuts R) (s : HalfField G l 0)
    (best : BestAligned G l r) : HalfField G r 0 := by
  let _ := Fintype.ofFinite V
  have post ⦃i⦄ (d : Mark l r i) (z : r i = 0) (t : ¬ Tip G l r i) :
      Bridged G l r i := by
    rcases low ⟨d,z⟩ with five|pair
    · exact fun _ _ => h.across geo five d t
    exact pair.2
  obtain ⟨_,p⟩ := s.shades
  have free ⦃i⦄ (m : Mark l r i) (z : r i = 0) (t : Tip G l r i) : Freedom G l r 0 i := by
    have five := (low ⟨m,z⟩).resolve_right (fun k => k.1 t)
    refine (h.tip_freedom geo five disks m t).resolve_right ?_
    intro other
    obtain ⟨u,v⟩ := best.1.shades
    obtain ⟨f,g,b⟩ := other u
    have right := v.rephase z g
    obtain ⟨w,j,k,d⟩ := h.improve_along geo (single.sectionAt ⟨m,z⟩ t)
      (fun _ i j k => h.right_middle geo right i j (post i j k)) right b
    exact best.2 w j k d
  obtain ⟨q,u,v⟩ := process_given (fun _ i j k => h.left_middle geo p i j (post i j k))
    free p Finset.univ
  have alt : AlternatingOn G l r r := fun _ _ i j e => h.stripe geo i j e
  obtain ⟨t,ht,_⟩ := fill_shades u (fun _ _ => rfl) alt (fun i => v i (Finset.mem_univ _))
  exact ⟨h.t,t,ht⟩

/-- Reconcile two independently shaded transversals, preserving every
common palette decision. All edges where they differ still alternate. -/
theorem Web.merge (disks : DiskCuts R) (s : HalfField G l 0) (t : HalfField G r 1) :
    ∃ p, Proper G p ∧ Aligned G l r (fun x => (p x).1) := by
  have a : Aligned G l r l := ⟨fun _ e => e,fun _ _ => h.old_stripe geo⟩
  have b : Aligned G l r r := ⟨fun _ _ => rfl,fun _ _ => h.stripe geo⟩
  obtain ⟨v,j,u,_⟩ := best_aligned a b t
  have net : Web G l v := ⟨s.1,u.1.1,fun _ _ _ i k m =>
    h.thin (a.subset j i) (a.subset j k) (a.subset j m)⟩
  have finish := net.finish geo (low.residual a j) (single.residual a j) disks s u
  obtain ⟨p,hp,e⟩ := finish.complete u.1
  exact ⟨p,hp,(funext e : (fun x => (p x).1) = v).symm ▸ j⟩

end
end FourColor.HexTurn
