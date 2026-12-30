import Mettapedia.Combinatorics.WitnessRigidity.PercentCornerView

/-!
# A partner bound from soundness through the anchor alone
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace RereadGap
open scoped Classical

noncomputable section


variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

variable [Fintype I] [Fintype A] [Fintype B] [Fintype J] {D : I → I → Prop}

theorem around.bound (h : Slice D L R E p s w)
    (hloc : Sound edge L R (around E (p x) (s x)))
    (hm : Distribution m) (hw : ∀ z, w z ≤ m z)
    (hp : Determines L p w) (hs : Determines R s w) (hx : w x ≠ 0)
    (ht : 0 ≤ t) (hl : t ≤ 1) (he : ∀ j, ExtendsZero m (u j) (v j) t)
    (ha : Matching edge L R (p x) (s x) u v) (hg : Guard L R E u v r)
    (h₀ : ∀ j, x (u j) = false ∧ x (v j) = false)
    (hr : ∀ j, Reversible m (u j) (v j) (1+t)⁻¹) :
    (1-t)^(2*r) * (∑ y, if Partners E p s w x y then w y else 0) ≤
      ((1+t)⁻¹)^Fintype.card J := by
  rw [around.sum h hx]
  have hw' (y) : neighbors E p s w x y ≤ m y := (keep_le h.pos _ _).trans (hw y)
  have he' : Cross E p s x x := ⟨h.active _ hx,h.active _ hx⟩
  have hx' : neighbors E p s w x x ≠ 0 := by simp [neighbors,keep,he',hx]
  exact (partner_bound (localized h hloc) hm hw'
    (fun _ hy => hp _ (kept hy).1) (fun _ hy => hs _ (kept hy).1) hx'
    ht hl he ha (around.guard hg _ _) h₀).trans
      (clean_mass hloc ha.arcs ha.separate hm (by positivity) hr p s)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
