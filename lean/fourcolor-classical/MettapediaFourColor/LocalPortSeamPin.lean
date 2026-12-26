import MettapediaFourColor.LocalPortSeamLeads

/-!
# Two fixed positions for all distant reverse changes

If only four positions are available, all distant changes use
the same two leads. Moreover, a common path from either of
these positions reaches no other position around the pivot.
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

variable {n : ℕ} [NeZero n] {v : Fin n → W} {l m : Fin n}

structure Pin (H : SimpleGraph W) (v : Fin n → W) (b c : W → F2)
    (y w : W) (l : Fin n) : Prop where
  fixed : b (v l) = c (v l)
  only : ∀ i, (Common H b c).Reachable (v l) (v i) → l = i
  first : Cable H b c (v l) y
  second : Cable H b c (v l) w

omit [NeZero n] in
theorem pin_rev (t : Pin H v c b y w l) : Pin H v b c y w l := by
  have eq : Common H b c = Common H c b := inf_comm _ _
  refine ⟨t.fixed.symm,fun i path => t.only i (eq ▸ path),?_,?_⟩
  · rw [Cable,eq]
    exact t.first
  rw [Cable,eq]
  exact t.second

omit [NeZero n] in
theorem turn_leads (t : Leads H v b c a y l m) : Leads H v b c a y m l :=
  ⟨t.second,t.first,t.two,t.one,fun path => t.different path.symm,t.same.symm⟩

theorem pin (h : Pivot H z a b c x) (use : Drive H b c) (ring : Divides H z)
    (wheel : Wheel H x v) (far : Remote H b c x w)
    (t : Leads H v b c a y l m) (cap : (pool v b c a).card ≤ 4) :
    Pin H v b c y w l := by
  obtain ⟨cl,bl⟩ := (Finset.mem_filter.mp t.first).2
  have uniq := (room h ring wheel t).2 cap
  refine ⟨bl.trans cl.symm,fun i path => ?_,t.one,?_⟩
  · by_contra no
    have pb := path.mono (show Common H b c ≤ graph H b from inf_le_left)
    have pc := path.mono (show Common H b c ≤ graph H c from inf_le_right)
    have mem : i ∈ pool v b c a := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(mono pc).symm.trans cl,(mono pb).symm.trans bl⟩
    rcases uniq l t.first i mem no pb with ⟨_,rfl⟩|⟨_,e⟩
    · exact t.different path
    exact no e.symm
  obtain ⟨i,j,r⟩ := leads h use wheel far
  have ne : i ≠ j := by rintro rfl; exact r.different .rfl
  rcases uniq i r.first j r.second ne r.same with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact r.one
  exact r.two

theorem limit (h : Pivot H z a b c x) (use : Drive H b c) (ring : Divides H z)
    (wheel : Wheel H x v) (far : Remote H b c x y) :
    4 ≤ (pool v b c a).card := by
  obtain ⟨_,_,p⟩ := leads h use wheel far
  exact (room h ring wheel p).1

theorem pins (h : Pivot H z a b c x) (use : Drive H b c) (ring : Divides H z)
    (wheel : Wheel H x v) (far : Remote H b c x y) (far' : Remote H b c x w)
    (cap : (pool v b c a).card ≤ 4) :
    ∃ l m, l ≠ m ∧ b (v l) = code (!a) ∧ b (v m) = code (!a) ∧
      Pin H v b c y w l ∧ Pin H v b c y w m := by
  obtain ⟨l,m,t⟩ := leads h use wheel far
  have ne : l ≠ m := by rintro rfl; exact t.different .rfl
  exact ⟨l,m,ne,(Finset.mem_filter.mp t.first).2.2,(Finset.mem_filter.mp t.second).2.2,
    pin h use ring wheel far' t cap,pin h use ring wheel far' (turn_leads t) cap⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
