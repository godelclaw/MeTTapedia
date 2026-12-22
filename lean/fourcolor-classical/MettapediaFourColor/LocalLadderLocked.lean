import MettapediaFourColor.LocalLadderBridges
import MettapediaFourColor.LocalLadderRelay

/-! # A closed component of unrestricted moves in one ball

A meridian, then a short part of a ladder, then another meridian
carry equality between the two rails of the far cap. The forced
signs there propagate in the other direction. No rank bound occurs. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

variable {M : SimpleGraph (V k)} {p : V k → F2} {b : Bool} {z : ℕ}

def Held (b : Bool) (z : ℕ) (M : SimpleGraph (V k)) :=
  ∀ ⦃u v⦄, initial u ≠ initial v →
    (h k + 1 < level b u ∨ Safe (k := k) z (pos b u)) → ¬M.Adj u v

theorem outside (conn : (graph k).Connected)
    (a : Fits (Radius (graph k) k) (Change (start k) M)) : ∃ b z, Held b z M := by
  obtain ⟨E,⟨c,l⟩,s⟩ := a
  obtain ⟨b,hb⟩ := nearer c
  refine ⟨b,pos b c,?_⟩
  intro u v e w m
  have t := (l u v (s _ _ (.inr ⟨m,fun h => e h.2⟩))).1
  obtain ⟨t1,t2,t3⟩ := near_ends conn hb t
  unfold Safe h at w
  omega

theorem rail (s : State (graph k) M p) (a : Held b z M) (q : Bool) :
    ∀ x y : X k, diff p (post (!b) q x) = diff p (post (!b) q y) := by
  have len := wide k
  let root : X k := ⟨0,by omega⟩
  have step (i : Y k) :
      diff p (post (!b) q (lo i)) = diff p (post (!b) q (hi i)) := by
    have d : h k + 1 < level b (tie (!b) q i) := by cases b <;> simp [level,tie]
    exact (travel s (near_lo (!b) q i) one_ne_zero (a one_ne_zero (.inl d))).symm.trans
      (travel s (near_hi (!b) q i) one_ne_zero (a one_ne_zero (.inl d)))
  have eq (n : ℕ) (hn : n < m k-2) :
      diff p (post (!b) q root) = diff p (post (!b) q ⟨n,hn⟩) := by
    induction n with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (step ⟨i,by omega⟩)
  intro x y
  exact (eq x x.isLt).symm.trans (eq y y.isLt)

theorem along (s : State (graph k) M p) (a : Held b z M)
    (q : Bool) (x : X k) (d : Safe (k := k) z (x.val + 1)) :
    diff p (post b q x) = diff p (cap (!b) (strand b q x)) := by
  let j := strand b q x
  have e (i : Row k) : Safe (k := k) z (pos b (line b i j)) := by
    rw [show j = _ from rfl, on_strand]
    exact d
  have r (t : Row k) : diff p (cap b j) = diff p (line b t j) := by
    induction t using Fin.induction with
    | zero =>
      have u : initial (line b (endAt k false) j) ≠ initial (cap b j) := by simp [endAt]
      exact (travel s (edge_end b j).symm u (a u (.inr (e _)))).symm
    | succ t ih =>
      have u : t.castSucc.val + 1 = t.succ.val := rfl
      have ne := clean_line b u j
      exact ih.trans (travel s (edge_line b u j) ne (a ne (.inr (e _))))
  have u : initial (line b (endAt k true) j) ≠ initial (cap (!b) j) := by simp [endAt,h]
  have v := (r _).trans (travel s (through b j) u (a u (.inr (e _))))
  simpa only [j,strand,cap_col,socket_mid] using v

theorem halves_agree (s : State (graph k) M p) (a : Held b z M) :
    ∃ c, ∀ j, diff p (cap (!b) j) = c := by
  obtain ⟨q,y,sep,e,f⟩ := safe (k := k) b z
  let i := strand b q (lo y)
  let j := strand b q (hi y)
  have byTie : Safe (k := k) z (pos b (tie b q y)) := e
  have eq : diff p (cap (!b) i) = diff p (cap (!b) j) :=
    (along s a q (lo y) e).symm.trans
      (((travel s (near_lo b q y) one_ne_zero (a one_ne_zero (.inr byTie))).symm.trans
        (travel s (near_hi b q y) one_ne_zero (a one_ne_zero (.inr byTie)))).trans
        (along s a q (hi y) f))
  have gap : Break b i ≠ Break b j := sep
  have pair (x y : I k) (d : Break b x = Break b y) :
      diff p (cap (!b) x) = diff p (cap (!b) y) := by
    unfold cap
    unfold Break at d
    rw [d]
    exact rail s a _ _ _
  refine ⟨diff p (cap (!b) i),fun u => ?_⟩
  rcases show Break b u = Break b i ∨ Break b u = Break b j from
    (show ∀ x y z : Bool, y ≠ z → x = y ∨ x = z by decide) _ _ _ gap with t|t
  · exact pair u i t
  exact (pair u j t).trans eq.symm

theorem isolated (conn : (graph k).Connected) (s : State (graph k) M p)
    (d : Fits (Radius (graph k) k) (Change (start k) M)) : M = start k := by
  obtain ⟨b,z,r⟩ := outside conn d
  obtain ⟨_,a⟩ := halves_agree s r
  apply freeze s a
  intro j
  have e : initial (cap (!b) j) ≠ initial (line (!b) (endAt k false) j) := by simp [endAt]
  exact r e (.inl (by cases b <;> simp [level,cap,post]))

theorem locked (conn : (graph k).Connected) {v : Actual (graph k)}
    (w : Walk (Radius (graph k) k) (origin k) v) : v.val.1 = start k := by
  induction w with
  | refl => rfl
  | @tail x y _ d ih =>
    apply isolated conn y.property
    rw [← ih]
    exact d

end
end FourColor.Augment.Local.Ladder
