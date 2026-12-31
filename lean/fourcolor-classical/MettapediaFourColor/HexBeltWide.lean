import MettapediaFourColor.HexBeltNames

/-!
# The opposite-corner rule for a six by six belt
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {x y : Rim} {a b c d e f g h t m n u v : Ink}

def Proper (x : Rim) := ∀ i, x i ≠ x (i+1)
def Opp (x : Rim) (i : Fin 6) := x i = x (i+3)
def Wide (x : Rim) := Function.Surjective x
def Together (x y : Rim) := ∃ σ : Equiv.Perm Ink, ∀ i, σ (x i) ≠ y i ∧ σ (x (i+1)) ≠ y i

theorem distribute_four
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (de : d ≠ e) (mn : m ≠ n) (uv : u ≠ v)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e) (t : Ink)
    (tm : t ≠ m) (tu : t ≠ u) :
    ∃ σ : Equiv.Perm Ink, σ a = t ∧ σ b ≠ m ∧ σ c ≠ u ∧ σ d ≠ v ∧ σ e ≠ n := by
  obtain ⟨z,za,zb,zc⟩ := fresh a b c
  have far := fourth za zb zc ab ac bc
  rcases all z with x|x|x|rfl|rfl
  · exact (za x).elim
  · exact (zb x).elim
  · exact (zc x).elim
  · rcases far e with x|rfl|rfl|x
    · exact (ae x.symm).elim
    · obtain ⟨σ,l,q,r,s,t⟩ := distribute ab ac ad bc zb.symm zc.symm
        (u := m) (v := n) (m := u) (n := v) (t := t) (fun h => (uv h).elim)
      exact ⟨σ,l,q,s,t,r⟩
    · obtain ⟨σ,l,q,r,s,t⟩ := distribute ac ab ad bc.symm zc.symm zb.symm
        (u := u) (v := n) (m := m) (n := v) (t := t)
        (fun h => ⟨tm.symm,by rw [h]; exact uv.symm,mn⟩)
      exact ⟨σ,l,s,q,t,r⟩
    exact (de x.symm).elim
  rcases far d with x|rfl|rfl|x
  · exact (ad x.symm).elim
  · obtain ⟨σ,l,q,r,s,t⟩ := distribute ab ac ae bc zb.symm zc.symm
      (u := m) (v := v) (m := u) (n := n) (t := t)
      (fun h => ⟨tu.symm,by rw [h]; exact mn.symm,uv⟩)
    exact ⟨σ,l,q,s,r,t⟩
  · obtain ⟨σ,l,q,r,s,t⟩ := distribute ac ab ae bc.symm zc.symm zb.symm
      (u := u) (v := v) (m := m) (n := n) (t := t) (fun h => (mn h).elim)
    exact ⟨σ,l,s,q,r,t⟩
  exact (de x).elim

theorem wide (X : Proper x) (Y : Proper y) (h : Opp x 0)
    (many : Wide x) (k : Opp y 1) : Together x y := by
  change x 0 = x 3 at h
  change y 1 = y 4 at k
  have ac : x 0 ≠ x 2 := h.symm ▸ (show x 3 ≠ x 2 from (X 2).symm)
  have ad : x 0 ≠ x 4 := h.symm ▸ (show x 3 ≠ x 4 from X 3)
  have ae : x 0 ≠ x 5 := (X 5).symm
  have all (i : Ink) : i = x 0 ∨ i = x 1 ∨ i = x 2 ∨ i = x 4 ∨ i = x 5 := by
    obtain ⟨j,rfl⟩ := many i
    fin_cases j <;> simp [← h]
  obtain ⟨σ,sa,sb,sc,sd,se⟩ :=
    distribute_four (X 0) ac ad ae (X 1) (X 4) (Y 5).symm (Y 2) all (y 1)
      (Y 0).symm (Y 1)
  have sc' : σ (x 2) ≠ y 1 := sa ▸ σ.injective.ne ac.symm
  have sd' : σ (x 4) ≠ y 4 := (sa.trans k) ▸ σ.injective.ne ad.symm
  have y3 : y 1 ≠ y 3 := k.symm ▸ (show y 4 ≠ y 3 from (Y 3).symm)
  have y5 : y 1 ≠ y 5 := k.symm ▸ (show y 4 ≠ y 5 from Y 4)
  refine ⟨σ,?_⟩
  intro i
  fin_cases i
  exacts [⟨sa ▸ (Y 0).symm,sb⟩,⟨sa ▸ σ.injective.ne (X 0).symm,sc'⟩,
    ⟨sc,(congrArg σ h.symm).trans sa ▸ Y 1⟩,
    ⟨(congrArg σ h.symm).trans sa ▸ y3,sd⟩,
    ⟨sd',(sa.trans k) ▸ σ.injective.ne ae.symm⟩,⟨se,sa ▸ y5⟩]

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
