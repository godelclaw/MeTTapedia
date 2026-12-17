import MettapediaFourColor.LocalMix

/-!
# Staggered layers in physical coordinates

There are two banks of sockets. In one layer the rung at socket i
meets socket P i on the other bank. The next layer uses Q. Across the
rung each rail changes banks. Two surviving occurrences of a chosen
colour must therefore have come along rails that never met.
-/
namespace FourColor.Augment.Local.Rails
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} {P Q : Equiv.Perm I} {w u v : Word I} {n m : ℕ}

def Layer (P : Equiv.Perm I) (w u : Word I) :=
  ∀ i, valid (w (true,i)) (w (false,P i)) (u (false,P i)) (u (true,i))

theorem Layer.rev (a : Layer P w u) : Layer P u w :=
  fun i => (by unfold valid; decide +kernel :
    ∀ a b c d, valid a b d c → valid c d b a) _ _ _ _ (a i)

def swapDye (d : Dye) : Dye := if d = 2 then 2 else 1 - d
def flip (w : Word I) : Word I := fun i => swapDye (w i)

@[simp] theorem flip_flip (w : Word I) : flip (flip w) = w :=
  funext fun _ => (by unfold swapDye; decide +kernel : ∀ a, swapDye (swapDye a) = a) _

theorem Layer.flipBoth (a : Layer P w u) : Layer P (flip w) (flip u) :=
  fun i => (by unfold valid swapDye; decide +kernel : ∀ a b c d, valid a b c d →
    valid (swapDye a) (swapDye b) (swapDye c) (swapDye d)) _ _ _ _ (a i)

def Binary (w : Word I) := ∀ i, w i ≠ 2

theorem Binary.wait (b : Binary w) (P : Equiv.Perm I) : Layer P w (flip w) :=
  fun i => (by unfold valid swapDye; decide +kernel :
    ∀ a b, a ≠ 2 → b ≠ 2 → valid a b (swapDye b) (swapDye a)) _ _ (b _) (b _)

inductive Weave : Equiv.Perm I → Equiv.Perm I → ℕ → Word I → Word I → Prop
  | nil (P Q : Equiv.Perm I) (w : Word I) : Weave P Q 0 w w
  | cons {P Q : Equiv.Perm I} {n : ℕ} {w u v : Word I}
      (a : Layer P w u) (b : Weave Q P n u v) : Weave P Q (n+1) w v

/-- Two rails starting at the indicated sockets meet within n layers. -/
def meet : ℕ → Equiv.Perm I → Equiv.Perm I → I → I → Prop
  | 0, _, _, _, _ => False
  | k+1, P, Q, i, j => P i = j ∨ meet k Q P (P.symm j) (P i)

def Round (P Q : Equiv.Perm I) (m : ℕ) := ∀ i j, meet m P Q i j

def Wash (d : Dye) (P : Equiv.Perm I) (w u : Word I) (i : I) :=
  (u (true,i) = d → w (false,P i) = d ∧ w (true,i) ≠ d) ∧
  (u (false,P i) = d → w (true,i) = d ∧ w (false,P i) ≠ d)

/-- Tracing two survivors backwards gives an unvisited pair. The stronger
statement keeps both starting colours to prepend the preceding layer. -/
def Trace (d : Dye) (P Q : Equiv.Perm I) (m : ℕ) (w u : Word I) :=
  (∃ i, u (true,i) = d) → (∃ j, u (false,j) = d) →
  ∃ i j, w (true,i) = d ∧ w (false,j) = d ∧ ¬ meet m P Q i j

variable {d : Dye}

theorem Trace.nil (d : Dye) (P Q : Equiv.Perm I) (w : Word I) : Trace d P Q 0 w w := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  exact ⟨i,j,a,b,id⟩

theorem Trace.cons (b : Trace d Q P n u v) (a : ∀ i, Wash d P w u i) :
    Trace d P Q (n+1) w v := by
  intro l r
  obtain ⟨i,j,e,f,h⟩ := b l r
  obtain ⟨k,rfl⟩ := P.surjective j
  obtain ⟨s,t⟩ := (a i).1 e
  obtain ⟨z,_⟩ := (a k).2 f
  refine ⟨k,P i,z,s,?_⟩
  rw [meet,P.symm_apply_apply]
  exact not_or.mpr ⟨fun g => t (P.injective g ▸ z),h⟩

variable [Fintype I]

theorem Layer.balanced (a : Layer P w u) (b : Balanced w) : Balanced u := by
  intro d
  have pair (i) :
      (if u (true,i) = d then 1 else 0) + (if w (true,i) = d then 1 else 0) =
      (if u (false,P i) = d then 1 else 0) + (if w (false,P i) = d then 1 else 0) := by
    rcases a i with ⟨_,l,r⟩|⟨j,k,_⟩
    · rw [l,r,Nat.add_comm]
    rw [j,k]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pair i)
  have change (x : Word I) :
      (∑ i, if x (false,P i) = d then 1 else 0) = number x false d := by
    rw [number,Finset.card_filter]
    exact Equiv.sum_comp P (fun i => if x (false,i) = d then 1 else 0)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,change,change] at sum
  have same := b d
  simp only [number,Finset.card_filter] at sum same ⊢
  exact Nat.add_right_cancel (sum.trans (congrArg (_ + ·) same.symm))

theorem Weave.balanced (a : Weave P Q n w u) (b : Balanced w) : Balanced u := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact ih (h.balanced b)

theorem Trace.gone (t : Trace d P Q n w u) (a : Round P Q n) (b : Balanced u) :
    ∀ i, u i ≠ d := by
  rintro ⟨c,i⟩ h
  have pos : 0 < number u c d :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have l : 0 < number u true d := by cases c <;> first | exact pos | rwa [b]
  have r : 0 < number u false d := by rwa [← b]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp l
  obtain ⟨y,hy⟩ := Finset.card_pos.mp r
  obtain ⟨j,k,_,_,f⟩ := t ⟨x,(Finset.mem_filter.mp hx).2⟩ ⟨y,(Finset.mem_filter.mp hy).2⟩
  exact f (a j k)

end
end FourColor.Augment.Local.Rails
