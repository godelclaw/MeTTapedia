import MettapediaFourColor.LocalPortTandemJoin

/-!
# Conditional completion on the ten-site exterior
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- Four passes of a fixed list of requests. This does not bound
the number of component exchanges in the graph by four. -/
def passes := Ternary.rounds 9 4

set_option maxHeartbeats 800000 in
theorem verified : startMask &&& Ternary.check 9 (Ternary.sweep 9 fillMask passes) = 0 := by
  decide +kernel

theorem reach {w : Word 10} (ok : Proper w) (start : Start w) : Reaches Fill w := by
  intro W finite H z ring p hp h
  let f := Moment.fix (w 0) (w (Fin.last 9))
  let t := f ∘ w
  have good : Proper t := fun i e => ok i (Moment.fix_inj _ _ e)
  have last : w 0 ≠ w (Fin.last 9) := by
    simpa only [Fin.last_add_one,ne_comm] using ok (Fin.last 9)
  have hw : Fixed.Anchored t := ⟨Moment.fix_first _ _, Moment.fix_next last⟩
  have fresh : Start t := by
    obtain ⟨a,b,u,d,c,v,bc,l,r⟩ := start
    have side (i : Fin 10) (a b u : Ink) (k : Wing w i a b u) :
        Wing t i (f a) (f b) (f u) := by
      simpa only [Wing,t,f,ne_eq,Function.comp_apply,(Moment.fix_inj _ _).eq_iff] using k
    exact ⟨_,_,_,_,_,_,fun x => bc (Moment.fix_inj _ _ x),side _ _ _ _ l,side _ _ _ _ r⟩
  have yes : Seen (Ternary.sweep 9 fillMask passes) t := by
    by_contra no
    have contra : Seen (startMask &&& Ternary.check 9 (Ternary.sweep 9 fillMask passes)) t :=
      (Ternary.seen_and t _ _).mpr ⟨start_seen hw good fresh,(Ternary.seen_away t _).mpr
        (fun s => ((Ternary.seen_or t _ _).mp s).elim (last_free hw good) no)⟩
    rw [verified] at contra
    simp [Seen,Ternary.Read] at contra
  have r : Vertex.Route H p (f ∘ p) := Crown.paint hp _ _
  have read : (f ∘ p) ∘ z = t := congrArg (f ∘ ·) h
  obtain ⟨q,path,u⟩ := Ternary.sweep_sound passes fill_sound t hw good yes ring _
    (Vertex.route_proper hp r) read
  exact ⟨q,r.trans path,u⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
