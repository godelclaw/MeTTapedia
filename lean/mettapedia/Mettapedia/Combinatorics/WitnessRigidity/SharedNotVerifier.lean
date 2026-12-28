import Mettapedia.Combinatorics.WitnessRigidity.SharedNotConvex

/-!
# Coding witnesses as an antichain, with all malformed codes rejected
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}
variable [Preorder X] {P : X → Prop}
variable {e : W → J → Bool}

structure Code (e : W → J → Bool) : Prop where
  separate : ∀ ⦃u v⦄, e u ≤ e v → u = v
  spare : ∀ w, e w ≠ ⊤

def Accepts (e : W → J → Bool) (R : X → W → Prop) (p : X × (J → Bool)) :=
  ∃ w, p.2 = e w ∧ R p.1 w

theorem Code.reject (he : Code e) : RejectsAbove (Accepts e R) := by
  intro p _
  refine ⟨(p.1,⊤),⟨le_rfl,le_top⟩,?_⟩
  rintro ⟨w,hw,_⟩
  exact he.spare _ hw.symm

theorem Code.between (he : Code e) :
    Between (Accepts e R) ↔ ∀ w, Between (fun x => R x w) := by
  constructor
  · intro h w x y z hxy hyz hx hz
    obtain ⟨u,hu,hr⟩ := h (x := (x,e w)) (y := (y,e w)) (z := (z,e w))
      ⟨hxy,le_rfl⟩ ⟨hyz,le_rfl⟩ ⟨w,rfl,hx⟩ ⟨w,rfl,hz⟩
    exact (he.separate (show e w = e u from hu).le).symm ▸ (show R y u from hr)
  · rintro h x y z hxy hyz ⟨u,hu,hr⟩ ⟨v,hv,hs⟩
    have hl := hxy.2
    have ht := hyz.2
    rw [hu] at hl
    rw [hv] at ht
    obtain rfl := he.separate (hl.trans ht)
    exact ⟨u,le_antisymm ht hl,h u hxy.1 hyz.1 hr hs⟩

def Verifies [Fintype J] (S : Pool X) (e : W → J → Bool) (R : X → W → Prop) (k : ℕ) :=
  Computes (answer (Accepts e R)) (together S (columns id)) k

theorem verify_iff [Fintype X] [Fintype J] (hs : OrderReads S) (he : Code e) :
    Verifies S e R 1 ↔ ∀ w, Between (fun x => R x w) := by
  have hh : OrderReads (columns (id : (J → Bool) → J → Bool)) := seen_columns _
  exact (one_iff (hs.together hh) he.reject).trans he.between

def unitCode (w : W) (u : W) := decide (w = u)

theorem code [Nontrivial W] : Code (unitCode (W := W)) := by
  constructor
  · intro u v h
    exact (of_decide_eq_true (Bool.le_iff_imp.mp (h u) (decide_eq_true rfl))).symm
  · intro w h
    obtain ⟨u,hu⟩ := exists_ne w
    have hh := congrFun h u
    simp [unitCode,Ne.symm hu] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
