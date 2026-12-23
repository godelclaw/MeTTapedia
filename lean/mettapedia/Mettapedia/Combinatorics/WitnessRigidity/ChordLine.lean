import Mettapedia.Combinatorics.WitnessRigidity.ChordProbes

/-!
# Normalizing projective classes on an affine line
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

def point (μ : Form Y) (v : Y) := (μ v)⁻¹ • v

def On (μ : Form Y) (u C v : Y) := μ v ≠ 0 ∧ ∃ t : F, point μ v = u + t • C

variable {μ : Form Y} {u C v w : Y}

theorem point_along (n : μ v ≠ 0) : along (point μ v) v :=
  ⟨_,inv_ne_zero n,rfl⟩

theorem point_eq (n : μ v ≠ 0) (m : μ w ≠ 0) :
    point μ v = point μ w ↔ along v w := by
  constructor
  · intro e
    have q := (point_along n).symm
    rw [e] at q
    exact q.trans (point_along m)
  rintro ⟨t,z,rfl⟩
  rw [point,point,map_smul,smul_eq_mul,← mul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ z,mul_one]

theorem On.transfer (a : On μ u C v) (e : along w v) : On μ u C w := by
  have n := read_ne e μ a.1
  exact ⟨n,(point_eq n a.1 |>.mpr e).symm ▸ a.2⟩

theorem shifted (z : μ C = 0) (s : F) (e : w = s • C) :
    point μ (v + w) = point μ v + ((μ v)⁻¹ * s) • C := by
  rw [e,point,point,map_add,map_smul,z,smul_zero,add_zero,smul_add,mul_smul]

theorem On.shift (z : μ C = 0) (s : F) (e : w = s • C) :
    On μ u C (v+w) ↔ On μ u C v := by
  have m : μ (v+w) = μ v := by rw [e,map_add,map_smul,z,smul_zero,add_zero]
  unfold On
  rw [m,shifted z s e]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro ⟨t,h⟩
    exact ⟨t-(μ v)⁻¹*s,by rw [sub_smul,← add_sub_assoc,← h,add_sub_cancel_right]⟩
  rintro ⟨t,h⟩
  exact ⟨t+(μ v)⁻¹*s,by rw [h,add_smul,add_assoc]⟩

theorem factors {f : Form Y} (n : f v ≠ 0) (a : On μ u C v)
    (b : On μ u C w) (g : f w = 0) : f C ≠ 0 := by
  have t := read_ne (point_along a.1) f n
  have r := read_zero (point_along b.1) f g
  obtain ⟨_,c,h⟩ := a
  obtain ⟨_,d,e⟩ := b
  intro z
  rw [h,map_add,map_smul,z,smul_zero,add_zero] at t
  rw [e,map_add,map_smul,z,smul_zero,add_zero] at r
  exact t r

variable {a d : I → Y} {i j k : I}

theorem two_values (p : Probes a d) (x : On μ u C (d i)) (y : On μ u C (d j))
    (z : On μ u C (d k)) :
    point μ (d i) = point μ (d j) ∨ point μ (d i) = point μ (d k) ∨
    point μ (d j) = point μ (d k) := by
  by_contra! h
  obtain ⟨f,n,r⟩ := p.vertical i (fun g => x.1 (by rw [g,map_zero]))
  have b := r j (fun g => h.1 ((point_eq x.1 y.1).mpr g.symm))
  have c := r k (fun g => h.2.1 ((point_eq x.1 z.1).mpr g.symm))
  have live := factors n x y b
  have t := read_zero (point_along y.1) f b
  have w := read_zero (point_along z.1) f c
  obtain ⟨s,e⟩ := y.2
  obtain ⟨m,g⟩ := z.2
  rw [e,map_add,map_smul,smul_eq_mul] at t
  rw [g,map_add,map_smul,smul_eq_mul] at w
  exact h.2.2 (by rw [e,g,mul_right_cancel₀ live (add_left_cancel (t.trans w.symm))])

theorem disjoint (p : Probes a d) (x : On μ u C (d i)) (y : On μ u C (d j))
    (e : point μ (d i) ≠ point μ (d j)) (n : a i ≠ 0) : a i + a i ≠ C := by
  obtain ⟨f,t,r⟩ := p.radial i n
  have b := read_zero (point_along x.1) f (r i)
  have c := read_zero (point_along y.1) f (r j)
  obtain ⟨s,g⟩ := x.2
  obtain ⟨m,h⟩ := y.2
  rw [g,map_add,map_smul,smul_eq_mul] at b
  rw [h,map_add,map_smul,smul_eq_mul] at c
  intro eq
  have live : f C ≠ 0 := by rw [← eq,map_add,twice]; exact neg_ne_zero.mpr t
  exact e (by rw [g,h,mul_right_cancel₀ live (add_left_cancel (b.trans c.symm))])

end Mettapedia.Combinatorics.WitnessRigidity.Chord
