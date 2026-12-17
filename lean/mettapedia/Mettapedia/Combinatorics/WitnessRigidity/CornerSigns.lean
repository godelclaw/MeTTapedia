import Mettapedia.Combinatorics.WitnessRigidity.CornerExtension
import Mettapedia.Combinatorics.WitnessRigidity.ZeroSets

/-!
# Normalize corners by a reference sign

Changing the reference sign at an individual point can change the
order of the other three points in a rectangle. Their coefficients
still consist of two plus signs and one minus sign.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}
variable {r s t h : Finset (Option ι)}

theorem decode_spin (i : ι) (s : Finset (Option ι)) :
    spin i (decode s) = spin (some i) s * spin none s := by
  rw [spin_bit,decode_bit]
  ring

theorem homogenize (lin : LinearForm L) :
    LinearForm (fun s => L (decode s) * spin none s) := by
  obtain ⟨e,b,g⟩ := affine_signs lin
  have eq (s : Finset (Option ι)) :
      L (decode s) * spin none s = spin none s * e + ∑ i, spin (some i) s * b i := by
    rw [g,add_mul,mul_comm e,linear,sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [decode_spin,mul_right_comm _ (b i),mul_assoc (spin (some i) s),spin_sq,mul_one]
  simp_rw [eq]
  exact ((spin_linear none).mul_right _).add
    (LinearForm.sum (u := fun i s => spin (some i) s * b i)
      (fun i _ => (spin_linear _).mul_right _))

set_option synthInstance.maxSize 4096 in
theorem Rectangle.decode (rect : Rectangle r s t h) :
    Rectangle (Spin.decode r) (Spin.decode s) (Spin.decode t) (Spin.decode h) ∨
    Rectangle (Spin.decode r) (Spin.decode t) (Spin.decode s) (Spin.decode h) ∨
    Rectangle (Spin.decode t) (Spin.decode s) (Spin.decode r) (Spin.decode h) := by
  have signs : ∀ a b c e : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → e = a+b-c →
      (a = e ∧ b = e ∧ c = e) ∨ (a = e ∧ b = -e ∧ c = -e) ∨
        (a = -e ∧ b = e ∧ c = -e) := by decide
  rcases signs _ _ _ _ (spin_ne none r) (spin_ne none s) (spin_ne none t)
    (spin_ne none h) (rect none) with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · left
    intro i
    simp only [decode_spin,rect (some i),u,v,w]
    ring
  · right; left
    intro i
    simp only [decode_spin,rect (some i),u,v,w]
    ring
  right; right
  intro i
  simp only [decode_spin,rect (some i),u,v,w]
  ring

theorem decode_corner (b : AtPoint (fun s => P (decode s)) h) :
    AtPoint P (decode h) := by
  obtain ⟨e,r,s,t,u,v,w,g⟩ := b
  refine ⟨e,?_⟩
  rcases g.decode with q|q|q
  · exact ⟨_,_,_,u,v,w,q⟩
  · exact ⟨_,_,_,u,w,v,q⟩
  exact ⟨_,_,_,w,v,u,q⟩

theorem lower (g : Stable fun s => P (decode s)) : Stable P := by
  intro x hx b
  let z := encode (false,x)
  have e : decode z = x := decode_encode _
  have ok : Hull (fun s => P (decode s)) z := by
    intro M hM good
    have r : AffineBits F (fun a : Finset ι => encode (false,a)) := by
      intro i
      have g := (fixed_signs (ι := ι) i).sub (LinearForm.const 1)
      simpa only [spin_bit,add_sub_cancel_left] using g
    exact hx _ (hM.comp r) (fun y hy => good _ (by simpa only [decode_encode] using hy))
  obtain ⟨y,hy,live⟩ := g z ok (by simpa only [e] using b)
  refine ⟨decode y,decode_corner hy,?_⟩
  intro L hL nz yes
  exact (mul_ne_zero_iff.mp (live _ (homogenize hL)
    (fun s hs => mul_ne_zero (nz _ hs) (spin_ne _ _))
    (mul_ne_zero (by rwa [e]) (spin_ne _ _)))).1

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
