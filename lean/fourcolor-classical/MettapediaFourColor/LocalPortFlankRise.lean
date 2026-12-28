import MettapediaFourColor.LocalPortFlankFan

/-!
# A path across both fans in each colour pair
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {d : Ink}
  {l r s t u v x y a b c e : W}

theorem Fan.hit (h : Fan H l r s t u x a b) (hp : Vertex.Proper H p)
    (same : p l = p r) {z : Ink} (off : z ≠ p l) (miss : z ≠ p x) :
    p a = z ∨ p b = z :=
  either (hp h.lx) (hp h.al) (hp h.ax) (same.symm ▸ hp h.br) (hp h.bx) off miss (hp h.ab)

theorem span (step : Round H p q d) (ad : H.Adj l a) (bd : H.Adj r a)
    (same : p l = p r) (hit : p a = p l + d) : q l = q r := by
  have act : p l + p a = d := by
    rw [hit]
    exact (show ∀ x d : Ink, x + (x+d) = d by decide +kernel) _ _
  apply add_right_cancel (b := q a)
  exact ((step.preserves ad).mp act).trans ((step.preserves bd).mp (same ▸ act)).symm

theorem across (f : Fan H l r s t u x a b) (g : Fan H l r s t v y c e)
    (uv : H.Adj u v) (step : Round H p q d) (same : p l = p r)
    (mid : p l = p u) : q l = q r := by
  have off : p l + d ≠ p l :=
    (show ∀ a d : Ink, d ≠ 0 → a+d ≠ a by decide +kernel) _ _ step.nz
  by_cases hx : p l + d = p x
  · exact span step f.lx f.rx same hx.symm
  by_cases hy : p l + d = p y
  · exact span step g.lx g.rx same hy.symm
  have diff : p l ≠ p v := mid.symm ▸ step.start uv
  have miss : p l + d ≠ p v := by
    rcases g.hit step.start same off hy with h|h
    · exact h ▸ step.start g.au
    · exact h ▸ step.start g.bu
  have st := either diff (step.start f.sl) (step.start g.su)
    (same.symm ▸ step.start f.tr) (step.start g.tu) off miss (g.alternate step.start same diff)
  have link : q l = q u ∧ q u = q r := by
    rcases f.hit step.start same off hx with h|h
    · have ht := st.resolve_left (fun k => step.start f.sa (k.trans h.symm))
      exact ⟨span step f.al.symm f.au.symm mid h,
        span step f.tu.symm f.tr.symm (mid.symm.trans same) (by rwa [← mid])⟩
    · have hs := st.resolve_right (fun k => step.start f.bt (h.trans k.symm))
      exact ⟨span step f.sl.symm f.su.symm mid hs,
        span step f.bu.symm f.br.symm (mid.symm.trans same) (by rwa [← mid])⟩
  exact link.1.trans link.2

end
end FourColor.Augment.Local.Port.Dual.Flank
