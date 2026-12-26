import MettapediaFourColor.LocalPortSeamInward

/-!
# Two distinct routes of each bit to a distant reverse change

Start at the only forward change x. On a directed path to a
reverse change y, the last departure from x has only unchanged
interior vertices, all of the arriving bit. Their two colours
disagree. Reversing all high bits in the first field gives
another path where the original two colours agree.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}

def Drive (H : SimpleGraph W) (b c : W → F2) :=
  ∀ ⦃p q⦄, Lift H b p → Lift H c q →
    ∀ ⦃x y⦄, b x ≠ c x → b y ≠ c y → Route H p q x y

theorem drive (l : Tight H z b c) : Drive H b c :=
  fun _ _ hp hq _ _ => force l hp hq

theorem drive_rev (l : Tight H z b c) : Drive H c b :=
  fun _ _ hp hq _ _ dx dy => flip_tight l hq hp dx.symm dy.symm

def Cable (H : SimpleGraph W) (b c : W → F2) (u y : W) :=
  ∃ v, (Common H b c).Reachable u v ∧ H.Adj v y

theorem step (h : Pivot H z a b c x) (hp : Lift H b p) (hq : Lift H c q)
    (path : Route H p q x y) (tag : b y = code (!a)) :
    H.Adj x y ∨
    ∃ u, H.Adj x u ∧ b u = code (!a) ∧ c u = code (!a) ∧
      p u ≠ q u ∧ Cable H b c u y := by
  induction path with
  | refl => exact (distinct a (h.bx.symm.trans tag)).elim
  | @tail i j _ edge ih =>
    by_cases ix : i = x
    · exact .inl (ix ▸ edge.1)
    have ci : c i = code (!a) := (hq.2 _).symm.trans
      ((congrArg (bit (ink 2)) edge.2).trans ((hp.2 _).trans tag))
    have bi := h.rev.stay i ix ci
    right
    rcases ih bi with hit|⟨u,xu,bu,cu,miss,v,path,last⟩
    · exact ⟨i,hit,bi,ci,(missed hp.1 hq.1 edge).1,i,.rfl,edge.1⟩
    have bv := (mono (path.mono inf_le_left)).symm.trans bu
    have cv := (mono (path.mono inf_le_right)).symm.trans cu
    have link : (Common H b c).Adj v i :=
      ⟨⟨last,bv.trans bi.symm⟩,last,cv.trans ci.symm⟩
    exact ⟨u,xu,bu,cu,miss,i,path.trans link.reachable,edge.1⟩

theorem pair (h : Pivot H z a b c x) (use : Drive H b c)
    (hp : Lift H b p) (hq : Lift H c q) (ne : y ≠ x) (dy : b y ≠ c y)
    (far : ¬ H.Adj x y) :
    ∃ u v, H.Adj x u ∧ H.Adj x v ∧ b u = code (!a) ∧ c u = code (!a) ∧
      b v = code (!a) ∧ c v = code (!a) ∧ p u ≠ q u ∧ p v = q v ∧
      Cable H b c u y ∧ Cable H b c v y := by
  have by' := (bits a (b y)).resolve_left fun e => dy (e.trans (h.stay _ ne e).symm)
  have dx : b x ≠ c x := fun e => distinct a (h.bx.symm.trans (e.trans h.cx))
  obtain ⟨u,e,f,g,r,t⟩ := (step h hp hq (use hp hq dx dy) by').resolve_left far
  have ht := switch hp (fun _ => True) (fun _ _ _ _ => trivial)
  obtain ⟨v,i,j,k,s,w⟩ := (step h ht hq (use ht hq dx dy) by').resolve_left far
  have same := (hp.2 v).trans (j.trans (k.symm.trans (hq.2 v).symm))
  exact ⟨u,v,e,i,f,g,j,k,r,(show ∀ x y : Ink, bit (ink 2) x = bit (ink 2) y →
    x + ink 2 ≠ y → x = y by decide +kernel) _ _ same (by simpa only [ite_true] using s),t,w⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
