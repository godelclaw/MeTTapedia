import MettapediaFourColor.LocalPortTandemWing

/-!
# One shared choice on the middle edge
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem start_seen {w : Word 10} (hw : Fixed.Anchored w) (ok : Proper w)
    (start : Start w) : Seen startMask w := by
  obtain ⟨a,b,t,d,c,r,bc,l,h⟩ := start
  simp only [startMask,entries,seen_some,seen_and,Parallel.next,List.mem_filter,
    decide_eq_true_eq,contains,true_and]
  have ab := l.2.2.2.2.2.2.2.2.1
  have dc := h.2.2.2.2.2.2.2.2.1
  exact ⟨b,c,⟨bc.symm,bc.symm⟩,⟨a,⟨ab,ab⟩,(read_side hw ok _ _ _ ab).mpr ⟨t,l⟩⟩,
    ⟨d,⟨dc,dc⟩,(read_side hw ok _ _ _ dc).mpr ⟨r,h⟩⟩⟩

theorem read_fill {w : Word 10} (hw : Fixed.Anchored w) (ok : Proper w)
    (h : Seen fillMask w) : Fill w := by
  simp only [fillMask,allowed,seen_some,seen_and,read_avoid hw ok,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and] at h
  obtain ⟨p,hp,b,⟨bp,_⟩,c,⟨cp,cb⟩,⟨a,⟨ap,ab⟩,l⟩,d,⟨dp,dc⟩,r⟩ := h
  obtain ⟨t,g⟩ := (read_side hw ok _ _ _ ab).mp l
  obtain ⟨s,f⟩ := (read_side hw ok _ _ _ dc).mp r
  exact ⟨p,a,b,t,d,c,s,hp.symm,cb.symm,g,f,ap.symm,bp.symm,dp.symm,cp.symm⟩

theorem fill_sound : Ternary.Sound (k := 9) Fill fillMask :=
  fun _ hw ok h => stop (read_fill hw ok h)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
