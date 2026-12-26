import MettapediaFourColor.LocalPortSeamPin

/-!
# Four common paths visible around an octagon

One distant reverse change uses at least eight stable slots at the
crossing. On an octagon every neighbour is then stable. Two distant changes
would give four distinct stable components, each touching both.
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

theorem parity (h : Pivot H z false b c x) (wheel : Wheel H x v)
    (empty : (changes v b c).card = 0) : Even n := by
  have dx : b x ≠ c x := fun e => distinct false (h.bx.symm.trans (e.trans h.cx))
  have no : ¬Opposite H b c x := by
    rintro ⟨y,e,d,k⟩
    obtain ⟨i,rfl⟩ := wheel.cover y e
    have pos := Finset.card_pos.mpr (show (changes v b c).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => dx (k.symm.trans (j.symm.trans d))⟩⟩)
    omega
  exact even_ring (b ∘ v) (fun i => alternating h.before.1 h.after.1 dx no
    (wheel.base i) (wheel.base _) (wheel.next i))

theorem full (h : Pivot H z false b c x) (l : Tight H z b c) (ring : Divides H z)
    (wheel : Wheel H x v) (far : Remote H b c x y) (cap : n ≤ 9) :
    n = 8 + (changes v b c).card ∧ (pool v b c false).card ≤ 4 ∧ (pool v c b true).card ≤ 4 ∧
      (n = 8 → ∀ u, H.Adj x u → b u = c u) := by
  have count : (pool v c b true).card + (pool v b c false).card +
      (changes v b c).card ≤ n := budget v false b c
  have left := limit h (drive l) ring wheel far
  have right : 4 ≤ (pool v c b true).card :=
    limit h.rev (drive_rev l) ring wheel (swap_remote far)
  have enough : 9 ≤ n → 0 < (changes v b c).card := by
    intro hn
    by_contra! no
    obtain ⟨k,eq⟩ := parity h wheel (by omega)
    omega
  refine ⟨by omega,by omega,by omega,fun _ u e => ?_⟩
  obtain ⟨i,rfl⟩ := wheel.cover u e
  by_contra diff
  have pos := Finset.card_pos.mpr (show (changes v b c).Nonempty from
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff⟩⟩)
  omega

theorem ordered_pins (h : Pivot H z false b c x) (l : Tight H z b c)
    (ring : Divides H z) (wheel : Wheel H x v) (far : Remote H b c x y)
    (far' : Remote H b c x w) (cap : n ≤ 9) :
    ∃ r : Fin 4 ↪o Fin n, ∀ i, Pin H v b c y w (r i) := by
  obtain ⟨_,cap1,cap2,_⟩ := full h l ring wheel far cap
  obtain ⟨i,j,ij,a1,a2,pi,pj⟩ := pins h (drive l) ring wheel far far' cap1
  obtain ⟨r,s,rs,a3,a4,pr,ps⟩ := pins h.rev (drive_rev l) ring wheel
    (swap_remote far) (swap_remote far') cap2
  have ei : c (v i) = 1 := pi.fixed.symm.trans a1
  have ej : c (v j) = 1 := pj.fixed.symm.trans a2
  have er : c (v r) = 0 := a3
  have es : c (v s) = 0 := a4
  have ne {i j : Fin n} (u : c (v i) = 1) (t : c (v j) = 0) : i ≠ j :=
    fun e => one_ne_zero (u.symm.trans ((congrArg (c ∘ v) e).trans t))
  let A : Finset (Fin n) := {i,j,r,s}
  have size : A.card = 4 := by
    simp [A,ij,rs,ne ei er,ne ei es,ne ej er,ne ej es]
  refine ⟨A.orderEmbOfFin size,fun k => ?_⟩
  have mem := A.orderEmbOfFin_mem size k
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with e|e|e|e <;> rw [e]
  · exact pi
  · exact pj
  · exact pin_rev pr
  exact pin_rev ps


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
