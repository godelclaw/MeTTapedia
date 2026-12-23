import MettapediaFourColor.LocalPortHingeLimit
import MettapediaFourColor.LocalPortTripleCount

/-!
# An offer cannot land on a four-colour path

The four retained spokes must avoid the old colour. Since they
also include one unique occurrence of the new colour, the other
three use at most two colours. This locates the image inside a
specified two-thirds slice at each exit.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open Hinge (ready)
open Triple.Frame (ticket)
variable [DecidableEq W]

namespace Seven
variable (f : Seven G x y u z v s)
  (st : Stable (common G x y u (z 0)) P) (no : ∀ p, P p → ¬Vertex.Proper G p)

private theorem repeated {old h l m r : Ink} (hl : h ≠ l) (hm : h ≠ m) (hr : h ≠ r)
    (il : old ≠ l) (ih : old ≠ h) (im : old ≠ m) (ir : old ≠ r) (diff : m ≠ r) :
    l = m ∨ l = r :=
  (show ∀ i j x y z : Ink, j ≠ x → j ≠ y → j ≠ z → i ≠ x → i ≠ j →
    i ≠ y → i ≠ z → y ≠ z → x = y ∨ x = z by decide +kernel) _ _ _ _ _ hl hm hr il ih im ir diff

include f st no

theorem repeated_exit {i : Ink} (e : previous P G x y u z q i) :
    ready P G (z 0) v (z 1) s (z 6) q ∨ ready P G (z 0) s (z 6) v (z 1) q := by
  have dl : z 1 ≠ z 0 := f.dist.ne (by decide)
  have dr : z 6 ≠ z 0 := f.dist.ne (by decide)
  have dv := f.hv.symm.ne
  have ds := f.hs.symm.ne
  have li := f.legal e
  have l := e.1 ⟨f.far _,f.farV,f.uv⟩
  have m := e.1 ⟨f.farV,f.farS,f.vs⟩
  have r := e.1 ⟨f.farS,f.far _,f.sz⟩
  have a := e.2.2.2.1
  have b := e.2.2.2.2.1
  simp only [Function.comp_apply,Function.update_self,Function.update_of_ne dl,
    Function.update_of_ne dr,Function.update_of_ne dv,Function.update_of_ne ds] at li l m r a b
  obtain ⟨il,iv,is,ir⟩ := li
  obtain ⟨t,d|d⟩ := f.back st no e
  · exact .inl ⟨⟨d,t⟩,repeated l.symm m (d.1 ▸ b) il iv is ir r⟩
  exact .inr ⟨⟨d,t⟩,repeated r m.symm (d.1 ▸ a) ir is iv il l.symm⟩

theorem restricted (q : W → Ink) :
    (∑ i : Ink, if previous P G x y u z q i then (1:ℤ) else 0) ≤
      (if ready P G (z 0) v (z 1) s (z 6) q then (1:ℤ) else 0) +
      (if ready P G (z 0) s (z 6) v (z 1) q then (1:ℤ) else 0) := by
  by_cases hit : ∃ i, previous P G x y u z q i
  · obtain ⟨i,e⟩ := hit
    have low (j) (_ : j ∈ (Finset.univ : Finset Ink)) (ne : j ≠ i) :
        (if previous P G x y u z q j then (1:ℤ) else 0) = 0 :=
      ite_eq_right fun h => ne (f.unique st no h e)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) low,ite_eq_left e]
    rcases f.repeated_exit st no e with d|d
    all_goals rw [ite_eq_left d]; split <;> decide
  rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (not_exists.mp hit i))]
  split_ifs <;> decide

theorem strong [Fintype W] {R : SimpleGraphDartRotation.Data G}
    (disk : PlanarCuts (off G x y u) z)
    (left : Hinge.Sides R (z 0) v (z 1) s) (right : Hinge.Sides R (z 0) s (z 6) v) :
    9 * count P G y (z 0) ≤ 2 * (count P G (z 0) v + count P G (z 0) s) := by
  have small : common G x y u (z 0) ≤ off G x y u :=
    fun _ _ e => ⟨fun a => e.1 (.inl a),fun a => e.2.1 (.inl a),e.2.2⟩
  have hs : common G x y u (z 0) ≤ erase G (· = z 0) :=
    fun _ _ e => ⟨fun a => e.1 (.inr a),fun a => e.2.1 (.inr a),e.2.2⟩
  have t := f.toFrame.budget disk f.dist (st.larger small) no
  let swap (r : (W → Ink) × Ink) :=
    (Function.update r.1 (z 0) r.2,r.1 (z 0))
  have inv : Function.Involutive swap := by
    rintro ⟨p,h⟩
    simp [swap]
  let e : (W → Ink) × Ink ≃ (W → Ink) × Ink := ⟨swap,swap,inv,inv⟩
  have reindex := Equiv.sum_comp e (fun r =>
    if ticket P G x y u z r.1 r.2 then (1:ℤ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at reindex
  rw [← reindex] at t
  have g := t.trans (Finset.sum_le_sum fun q _ => f.restricted st no q)
  rw [Finset.sum_add_distrib] at g
  have l := Hinge.limit left f.sz (st.larger hs) no
  have r := Hinge.limit right f.uv.symm (st.larger hs) no
  omega

end Seven
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
