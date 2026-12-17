import Mettapedia.Combinatorics.WitnessRigidity.PaletteAxes

/-!
# Reconstructing from the centered values on two axes
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F} {v w p : Input I}

def origin (q : Input I → F) (v w p : Input I) := center q v (center q w p)

theorem Axes.middle (a : Axes q v w) (h : Quadratic q) (s : Signs p.1) :
    Core q v w (origin q v w p) := by
  refine ⟨centered_signs (centered_signs s a.wz) a.vz,centered h a.va _,?_⟩
  rw [origin,center,tilt_shift h,a.swap.orth,centered h a.wa]
  ring

theorem origin_repr (q : Input I → F) (v w p : Input I) :
    ∃ t u : F, p = origin q v w p + t • v + u • w := by
  obtain ⟨u,e⟩ := center_back q w p
  obtain ⟨t,d⟩ := center_back q v (center q w p)
  exact ⟨t,u,e.trans (congrArg (· + u • w) d)⟩

theorem plane {f : Input I → F} (h : Quadratic f) (t u : F)
    (fv : tilt f v p = 0) (fw : tilt f w p = 0) :
    f (p+t • v+u • w) = f p + t^2 * sq f v + u^2 * sq f w + u*t*polar f w v := by
  rw [tilt_line h,tilt_line h,tilt_shift h,fv,fw]
  ring

theorem Axes.vanish (a : Axes q v w) (h : Cut q R)
    {s t : Input I} (c : Core q v w s) (d : Core q v w t) (ne : q s ≠ q t)
    (hp : Signs p.1) (j : J) : R j p = 0 := by
  have b := a.middle h.quad hp
  obtain ⟨g,i⟩ := a.constant h c d ne j
  have k := (a.swap.constant h c.swap d.swap ne j).1
  obtain ⟨x,y,e⟩ := origin_repr q v w p
  rw [e,plane (h.row j) x y (a.swap.coeff h b.swap j).1 (a.coeff h b j).1,
    (h.chord b.1 a.vz a.va b.2.1 j).1,g,k,symmetric w v,i]
  ring

theorem Axes.slide (a : Axes q v w) (h : Cut q R)
    (common : ∀ s t, Core q v w s → Core q v w t → q s = q t)
    {z : Input I} (vz : polar q v z = 0) (wz : polar q w z = 0) (zz : z.1 = 0)
    (hp : Signs p.1) :
    q (p+z) = q p ∧ ∀ j, R j (p+z) = R j p := by
  have b := a.middle h.quad hp
  have c : Core q v w (origin q v w p + z) := by
    refine ⟨by simpa [zz] using b.1,?_,?_⟩
    · rw [tilt_move h.quad,b.2.1,vz,add_zero]
    · rw [tilt_move h.quad,b.2.2,wz,add_zero]
  have r := common _ _ c b
  obtain ⟨x,y,e⟩ := origin_repr q v w p
  have f : p+z = origin q v w p + z + x • v + y • w := by
    rw [add_right_comm _ z (x • v),add_right_comm _ z (y • w),← e]
  constructor
  · rw [f,plane h.quad x y c.2.1 c.2.2,r,← plane h.quad x y b.2.1 b.2.2,← e]
  intro j
  have k : R j (origin q v w p + z) = R j (origin q v w p) := by
    rw [(h.chord c.1 a.vz a.va c.2.1 j).1,(h.chord b.1 a.vz a.va b.2.1 j).1,r]
  rw [f,plane (h.row j) x y (a.swap.coeff h c.swap j).1 (a.coeff h c j).1,k,
    ← plane (h.row j) x y (a.swap.coeff h b.swap j).1 (a.coeff h b j).1,← e]

theorem Axes.impossible [Fintype I] (m : 3 ≤ Fintype.card I) (a : Axes q v w)
    (h : Cut q R) : False := by
  by_cases k : ∀ s t, Core q v w s → Core q v w t → q s = q t
  · obtain ⟨z,n,b,c⟩ := transverse m (tint h.quad v) (tint h.quad w)
    apply n
    apply h.at_origin
    · simpa using (shift_extend h.quad (rise z) (fun _ s => (a.slide h k b c rfl s).1) 0).symm
    intro j
    simpa using (shift_extend (h.row j) (rise z) (fun _ s => (a.slide h k b c rfl s).2 j) 0).symm
  push Not at k
  obtain ⟨s,t,b,c,e⟩ := k
  apply no_isolation m h.quad
  intro z l
  apply h.at_origin l
  intro j
  have u : ∀ p : Input I, Signs p.1 → R j (p+rise z) = R j p := by
    intro x g
    rw [a.vanish h b c e g j,a.vanish h b c e _ j]
    simpa [rise] using g
  simpa using (shift_extend (h.row j) _ u 0).symm

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
