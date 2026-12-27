import MettapediaFourColor.LocalPortFloodShort

/-!
# Read an order on the hole inside the full exterior graph
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {K : Set W} {z : Fin k → W} {T : Fin k → Prop}
  {a b i : Fin k} {r s v : W}


def Forward (T : Fin k → Prop) (h : Fin k → ℕ) (a i : Fin k) :=
  Near a i ∧ ∃ b, T b ∧ b ≠ a ∧ h a ≤ h b ∧ Near b i

def Order (T : Fin k → Prop) (h : Fin k → ℕ) :=
  ∀ a, T a → ∀ i j, Forward T h a i → Forward T h a j → i = j

def Sparse (H : SimpleGraph W) (z : Fin k → W) (T : Fin k → Prop) :=
  ∀ i, T i → ∀ j, T j → ¬H.Adj (z i) (z j)

def Bridge (H : SimpleGraph W) (K : Set W) (z : Fin k → W) (i j : Fin k) :=
  ∃ v ∉ K, H.Adj (z i) v ∧ H.Adj (z j) v

def Short (H : SimpleGraph W) (K : Set W) (z : Fin k → W) (T : Fin k → Prop) :=
  ∀ i, T i → ∀ j, T j → i ≠ j → Bridge H K z i j → Close H K z i j

variable [Fintype W]

omit [NeZero k] in
theorem unpin (p : Pin (Support K z T) (Ports K) v) : ∃ i, T i ∧ z i = v :=
  p.2.resolve_left (port_iff.mp p.1)

omit [NeZero k] in
theorem Sparse.apart (p : Sparse H z T) : Apart H (Support K z T) (Ports K) := by
  intro u v m n
  obtain ⟨i,f,rfl⟩ := unpin m
  obtain ⟨j,g,rfl⟩ := unpin n
  exact p i f j g

theorem Band.rank (g : Band H K z) (sq : Square H) (ac : Across H)
    (sep : Sparse H z T) (short : Short H K z T) {h : Fin k → ℕ} (rank : Order T h) :
    Ranked H (Support K z T) (Ports K) := by
  let level := h ∘ Function.invFun z
  have name (i) : level (z i) = h i := by
    simp only [level,Function.comp_apply,Function.leftInverse_invFun g.inj i]
  refine ⟨level,?_⟩
  intro x p u v r s
  obtain ⟨i,f,rfl⟩ := unpin p
  have one {w} (k : Gate H (Support K z T) (Ports K) level (z i) w) :
      ∃ j, Forward T h i j ∧ z j = w := by
    obtain ⟨m,e,y,t,d,q,l⟩ := k
    obtain ⟨b,n,rfl⟩ := unpin q
    have ne : b ≠ i := fun a => d (congrArg z a)
    obtain ⟨j,a,c,eq⟩ := g.shortcut sq ac (Ne.symm ne) (sep _ f _ n)
      (short _ f _ n (Ne.symm ne) ⟨_,port_iff.mp m,e,t.symm⟩) (port_iff.mp m) e t.symm
    rw [name,name] at l
    exact ⟨j,⟨a,b,n,ne,l,c⟩,eq⟩
  obtain ⟨j,t,rfl⟩ := one r
  obtain ⟨b,m,rfl⟩ := one s
  exact congrArg z (rank i f _ _ t m)

end Flood

end
end FourColor.Augment.Local.Port.Height
