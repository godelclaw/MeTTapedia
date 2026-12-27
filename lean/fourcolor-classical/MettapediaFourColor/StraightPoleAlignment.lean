import MettapediaFourColor.StraightPoleHexCommon

/-!
# Alignment of the two outer choices
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable {v p q a b w u : W}

theorem OpenRims.align (h : OpenRims G) (d : 7 ≤ G.degree v)
    (vp : G.Adj v p) (pq : G.Adj p q) (ne : v ≠ q) (low : G.degree p ≤ 6)
    (ap : G.Adj a p) (aq : G.Adj a q) (bp : G.Adj b p) (bq : G.Adj b q)
    (t : PartnerOf G v w) (s : PartnerOf G v u)
    (wa : a = w ∨ G.Adj w a) (ub : b = u ∨ G.Adj u b) : w = u := by
  obtain ⟨dist,clear⟩ := h v d
  by_cases small : G.degree q ≤ 6
  · rcases wa with rfl|e <;> rcases ub with rfl|f
    · exact dist _ _ t s ⟨.cons ap (.cons bp.symm .nil),by simp⟩
    · exact dist _ _ t s ⟨.cons ap (.cons bp.symm (.cons f.symm .nil)),by simp⟩
    · exact dist _ _ t s ⟨.cons e (.cons ap (.cons bp.symm .nil)),by simp⟩
    exact clear _ _ t s ⟨p,q,a,b,vp,pq,low,small,e,ap,aq,f,bp,bq⟩
  have third : PartnerOf G v q := ⟨ne,Nat.lt_of_not_ge small,.cons vp (.cons pq .nil),by simp⟩
  have both {i j} (r : PartnerOf G v i) (e : j = i ∨ G.Adj i j)
      (edge : G.Adj j q) : i = q :=
    same_shadow dist r third e (Or.inl rfl) (Or.inr edge)
  exact (both t wa aq).trans (both s ub bq).symm

end
end FourColor.Augment.Local.Straight.Surround
