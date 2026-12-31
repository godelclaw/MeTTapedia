import MettapediaFourColor.LocalPortPrismWeights

/-!
# Sending the defect into a chosen part of a star

A run of four can always be made to miss a colour. If at most two
consecutive positions remain, that colour is either missing from
the whole rim or unique on the remainder. For longer rims use
the weight argument on the target itself.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
open SimpleGraphDartRotation Moment
variable {R : Data H} {x : W}

theorem four_missing {w : Word n} (nz : (portion w 4).sum ≠ 0) :
    ∃ c : Ink, ∀ i : Fin n, i.val < 4 → w i ≠ c := by
  let f := reel w
  have change : f 0 + (f 1 + (f 2 + (f 3 + 0))) ≠ 0 := nz
  obtain ⟨c,h0,h1,h2,h3⟩ :=
    (show ∀ x y u v : Ink, x + (y + (u + (v + 0))) ≠ 0 →
      ∃ c, x ≠ c ∧ y ≠ c ∧ u ≠ c ∧ v ≠ c by decide +kernel) _ _ _ _ change
  refine ⟨c,fun i hi => ?_⟩
  rw [← reel_at w i]
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h|h|h|h
  · rw [h]; exact h0
  · rw [h]; exact h1
  · rw [h]; exact h2
  rw [h]; exact h3

theorem near {w : Word n} (proper : ∀ i, w i ≠ w (i + 1)) (all : Moment.Full w)
    (size : n ≤ 6) (nz : (portion w 4).sum ≠ 0) : ∃ i : Fin n, 4 ≤ i.val ∧ Only w i := by
  obtain ⟨c,missing⟩ := four_missing nz
  obtain ⟨i,rfl⟩ := all c
  have late : 4 ≤ i.val := by by_contra! h; exact missing i h rfl
  have next (i j : Fin n) (e : i.val + 1 = j.val) : w i ≠ w j := by
    have add : i+1 = j := by
      open Fin.NatCast in
        simpa using congrArg (fun k : ℕ => (k : Fin n)) e
    rw [← add]
    exact proper _
  refine ⟨i,late,fun j eq => ?_⟩
  have also : 4 ≤ j.val := by by_contra! h; exact missing j h eq
  have not1 : i.val + 1 ≠ j.val := fun e => next _ _ e eq.symm
  have not2 : j.val + 1 ≠ i.val := fun e => next _ _ e eq
  omega

variable [DecidableEq W]

theorem fill (rim : RimAt R x z) (ok : Vertex.Proper (erase H (· = x)) p)
    (fail : ¬ Moment.Full (p ∘ z)) : ∃ a : Ink, Vertex.Proper H (Function.update p x a) := by
  unfold Moment.Full at fail
  push Not at fail
  obtain ⟨a,no⟩ := fail
  have clear {v} (h : H.Adj x v) :
      Function.update p x a x ≠ Function.update p x a v := by
    obtain ⟨i,rfl⟩ := rim.covers h
    rw [Function.update_self,Function.update_of_ne h.symm.ne]
    exact (no i).symm
  refine ⟨a,fun i j e => ?_⟩
  by_cases left : i = x
  · subst i; exact clear e
  by_cases right : j = x
  · subst j; exact (clear e.symm).symm
  rw [Function.update_of_ne left,Function.update_of_ne right]
  exact ok ⟨left,right,e⟩

def Moves (H : SimpleGraph W) (x : W) (z : Fin n → W) (p : W → Ink) (T : Fin n → Prop) :=
  ∃ q, Rounds (erase H (· = x)) 2 p q ∧ Vertex.Proper (erase H (· = x)) q ∧
    ((∃ a : Ink, Vertex.Proper H (Function.update q x a)) ∨
      ∃ i, T i ∧ Moment.Defect H x (z i) (Function.update q x (q (z i))))

variable [Finite W]

theorem send (rim : RimAt R x z) (disk : PlanarCuts (erase H (· = x)) z)
    (ok : Vertex.Proper (erase H (· = x)) p) {T : Fin n → Prop} {k : ℕ}
    (pos : 0 < k) (kn : k ≤ n)
    (route : ∀ w : Word n, (∀ i, w i ≠ w (i + 1)) → Moment.Full w → (portion w k).sum ≠ 0 →
      ∃ i, T i ∧ Only w i) : Moves H x z p T := by
  obtain ⟨q,path,good,nz⟩ := window disk ok pos kn
  refine ⟨q,path,good,?_⟩
  by_cases full : Moment.Full (q ∘ z)
  · obtain ⟨i,t,u⟩ := route (q ∘ z) (fun j => good (disk.rim j)) full nz
    exact .inr ⟨i,t,(rim.replace _ _ _).mpr ⟨good,u,rfl⟩⟩
  exact .inl (fill rim good full)

theorem short (rim : RimAt R x z) (disk : PlanarCuts (erase H (· = x)) z)
    (ok : Vertex.Proper (erase H (· = x)) p) (lo : 4 ≤ n) (hi : n ≤ 6) :
    Moves H x z p (fun i => 4 ≤ i.val) :=
  send rim disk ok (by decide : 0 < 4) lo (fun _ a b => near a b hi)

theorem weighted (rim : RimAt R x z) (disk : PlanarCuts (erase H (· = x)) z)
    (ok : Vertex.Proper (erase H (· = x)) p) {k : ℕ}
    (pos : 0 < k) (kn : k ≤ n) (le : 2 * n ≤ 8 + k) : Moves H x z p (fun i => i.val < k) := by
  apply send rim disk ok pos kn
  intro w _ all nz
  rw [← slice_list w kn] at nz
  obtain ⟨i,m,u⟩ := target all (by rw [budget kn]; omega) nz
  exact ⟨i,of_decide_eq_true m,u⟩

end
end FourColor.Augment.Local.Port.Dual.Prism
