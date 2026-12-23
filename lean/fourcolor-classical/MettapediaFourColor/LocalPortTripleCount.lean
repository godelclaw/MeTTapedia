import MettapediaFourColor.LocalPortTripleSeven

/-!
# Counting each destination at most once

Swap the colour held at the hub with the proposed alternative.
In the reverse direction, one of the two opposite sites now
agrees with the hub. That forces at least three distinct colours
on the four retained neighbours, so there is at most one possible
old colour.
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
open Triple.Frame (ticket)
variable [DecidableEq W]

namespace Seven

private theorem omit_three {a b c i j : Ink}
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c)
    (ja : j ≠ a) (jb : j ≠ b) (jc : j ≠ c) : i = j :=
  (show ∀ a b c i j : Ink, a ≠ b → b ≠ c → a ≠ c → i ≠ a → i ≠ b → i ≠ c →
    j ≠ a → j ≠ b → j ≠ c → i = j by decide +kernel) _ _ _ _ _ ab bc ac ia ib ic ja jb jc

variable (f : Seven G x y u z v s)
  (st : Stable (common G x y u (z 0)) P) (no : ∀ p, P p → ¬Vertex.Proper G p)

abbrev previous (P : (W → Ink) → Prop) (G : SimpleGraph W) (x y u : W)
    (z : Fin 7 → W) (q : W → Ink) (i : Ink) :=
  ticket P G x y u z (Function.update q (z 0) i) (q (z 0))

include f st no

theorem back {i : Ink} (e : previous P G x y u z q i) :
    P q ∧ (Defect G (z 0) v q ∨ Defect G (z 0) s q) := by
  simpa only [Function.update_idem,Function.update_eq_self] using f.offer st no e

theorem unique {i j : Ink} (ei : previous P G x y u z q i) (ej : previous P G x y u z q j) :
    i = j := by
  have dl : z 1 ≠ z 0 := f.dist.ne (by decide)
  have dr : z 6 ≠ z 0 := f.dist.ne (by decide)
  have dv := f.hv.symm.ne
  have ds := f.hs.symm.ne
  have li := f.legal ei
  have lj := f.legal ej
  simp only [Function.update_self,Function.update_of_ne dl,Function.update_of_ne dr,
    Function.update_of_ne dv,Function.update_of_ne ds] at li lj
  obtain ⟨il,iv,is,ir⟩ := li
  obtain ⟨jl,jv,js,jr⟩ := lj
  have l := ei.1 ⟨f.far _,f.farV,f.uv⟩
  have m := ei.1 ⟨f.farV,f.farS,f.vs⟩
  have r := ei.1 ⟨f.farS,f.far _,f.sz⟩
  have a := ei.2.2.2.1
  have b := ei.2.2.2.2.1
  simp only [Function.comp_apply,Function.update_of_ne dl,Function.update_of_ne dr,
    Function.update_of_ne dv,Function.update_of_ne ds] at l m r a b
  rcases (f.back st no ei).2 with d|d
  · exact omit_three m r (d.1 ▸ b) iv is ir jv js jr
  exact omit_three l m (d.1 ▸ a.symm) il iv is jl jv js

theorem single (q : W → Ink) :
    (∑ i : Ink, if previous P G x y u z q i then (1:ℤ) else 0) ≤
      (if Defect G (z 0) v q ∧ P q then (1:ℤ) else 0) +
      (if Defect G (z 0) s q ∧ P q then (1:ℤ) else 0) := by
  by_cases hit : ∃ i, previous P G x y u z q i
  · obtain ⟨i,e⟩ := hit
    have low (j) (_ : j ∈ (Finset.univ : Finset Ink)) (ne : j ≠ i) :
        (if previous P G x y u z q j then (1:ℤ) else 0) = 0 :=
      ite_eq_right fun h => ne (f.unique st no h e)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) low,ite_eq_left e]
    obtain ⟨t,d|d⟩ := f.back st no e
    · rw [ite_eq_left ⟨d,t⟩]
      split <;> decide
    rw [ite_eq_left (show Defect G (z 0) s q ∧ P q from ⟨d,t⟩)]
    split <;> decide
  have hit := not_exists.mp hit
  rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (hit i))]
  split_ifs <;> decide

theorem grow [Fintype W] (disk : PlanarCuts (off G x y u) z) :
    3 * count P G y (z 0) ≤ count P G (z 0) v + count P G (z 0) s := by
  have small : common G x y u (z 0) ≤ off G x y u :=
    fun _ _ e => ⟨fun a => e.1 (.inl a),fun a => e.2.1 (.inl a),e.2.2⟩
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
  refine t.trans ?_
  unfold count
  rw [← reindex,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => f.single st no q

end Seven
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
