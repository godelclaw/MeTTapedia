import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCharge

/-!
# A common pairing and a local test on two letters give a proper coloring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

def Safe (c : H × P → H × P → ℝ) (bin : H → H → P → K) :=
  ∀ i j a b p q, i ≠ j → a ≠ b → bin i j p = bin a b q →
    (i,p) = (a,q) ∧ (j,p) = (b,q) ∨ 0 < c (i,p) (a,q) + c (j,p) (b,q)

variable {r : I → Option Bool} {f : P → H} {c : H × P → H × P → ℝ} {bin : H → H → P → K}

theorem Safe.apply (h : Safe c bin) {s t u v : H × P}
    (hs : s.1 ≠ t.1) (ht : s.2 = t.2) (hu : u.1 ≠ v.1) (hv : u.2 = v.2)
    (he : bin s.1 t.1 s.2 = bin u.1 v.1 u.2) :
    s = u ∧ t = v ∨ 0 < c s u + c t v := by
  have hh := h _ _ _ _ _ _ hs hu he
  have ha : (t.1,s.2) = t := Prod.ext rfl ht
  have hb : (v.1,u.2) = v := Prod.ext rfl hv
  rw [ha,hb] at hh
  exact hh

variable [Fintype I]

def report (bin : H → H → P → K) (e : Left r ≃ Right r) (x : I → H × P) :
    (Left r → K) × (Rest r → P) :=
  (fun i => bin (x i).1 (x (e i)).1 (x i).2,fun j => (x j).2)

theorem Safe.same (h : Safe c bin) (hc : Normal c) (e : Left r ≃ Right r)
    {x y : I → H × P} (hx : Tagged r f x) (hy : Tagged r f y)
    (px : ∀ i : Left r, (x (e i)).2 = (x i).2)
    (py : ∀ i : Left r, (y (e i)).2 = (y i).2)
    (he : report bin e x = report bin e y) (hl : bill c x y ≤ 0) : x = y := by
  refine join e hc ?_ ?_ hl
  · intro i
    have hh : (x i).2 = (y i).2 := congrFun (Prod.mk.inj he).2 i
    exact Prod.ext ((hx.1 i).trans ((congrArg f hh).trans (hy.1 i).symm)) hh
  intro i
  exact h.apply (hx.2.1 i _ (px i).symm) (px i).symm (hy.2.1 i _ (py i).symm)
    (py i).symm (congrFun (Prod.mk.inj he).1 i)

variable [Fintype Y] [Nonempty Y] [Fintype P]

theorem together (z : Y → I → H × P) (ht : ∀ y, Tagged r f (z y))
    (hb : Fintype.card Y < 2 ^ b) :
    ∃ (g : Fin (Fintype.card P ^ Fintype.card (Left r) * b) → Left r ≃ Right r)
      (w : Y → Fin (Fintype.card P ^ Fintype.card (Left r) * b)),
      ∀ y (i : Left r), (z y (g (w y) i)).2 = (z y i).2 := by
  let u (y : Y) (i : Left r) := (z y i).2
  let v (y : Y) (i : Right r) := (z y i).2
  have ex (y) : ∃ e : Left r ≃ Right r, v y ∘ e = u y := by
    obtain ⟨e,he⟩ := (ht y).2.2
    exact ⟨e,funext fun i => (he i).symm⟩
  obtain ⟨g,w,he⟩ := simultaneous u v ex hb
  exact ⟨g,w,fun y i => congrFun (he y) i⟩

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
