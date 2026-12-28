import MettapediaFourColor.LocalPortDivide

/-!
# Integrate the exterior of a connected deletion
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
namespace Contour
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} {S : V → Prop} {f : Sym2 V → Ink}

def Joined (G : SimpleGraph V) (S : V → Prop) :=
  ∀ x y, S x → S y → (Cap.inside G S).Reachable x y

theorem read_amount (g : Geometry G)
    {x : V} {t : Ink} (h : ∀ i j k, G.Adj x i → G.Adj x j → G.Adj x k →
      i ≠ j → i ≠ k → j ≠ k → f s(x, i) + (f s(x, j) + f s(x, k)) = t) :
    amount G f x = t := by
  obtain ⟨i,j,k,a,b,c,ns⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans
      ((degree_instance_independent x _ _).trans (g.cubic x)))
  have mem (r) : G.Adj x r ↔ r ∈ ({i,j,k} : Finset V) := by rw [← mem_neighborFinset,ns]
  have u := (mem i).mpr (by simp)
  have v := (mem j).mpr (by simp)
  have w := (mem k).mpr (by simp)
  exact (amount_at g u v w a b c).trans (h _ _ _ u v w a b c)

variable (g : Geometry G) (conn : Joined G S)
include g conn

/-- Move every remaining imbalance inside the patch to one root.
The final imbalance must vanish by conservation. -/
theorem cancel_inside (r : V) (hr : S r) (s : Finset V)
    (support : ∀ x, amount G f x ≠ 0 → S x ∧ (x = r ∨ x ∈ s)) :
    ∃ k, Boundary G k 0 ∧ ∀ x y, ¬ (S x ∧ S y) → k s(x,y) = f s(x,y) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f,?_,fun _ _ _ => rfl⟩
    intro x i j k u v w a b c
    rw [← amount_at g u v w a b c]
    change amount G f x = 0
    by_contra nz
    obtain ⟨y,ne,yn,_⟩ := second_source g nz
    simp only [Finset.notMem_empty,or_false] at support
    exact ne ((support y yn).2.trans (support x nz).2.symm)
  | @insert x s _ ih =>
    by_cases h : amount G f x ≠ 0
    · obtain ⟨l,u⟩ := thread_of_reachable g (H := Cap.inside G S) (fun _ _ e => e.1)
        (amount G f x) (conn x r (support _ h).1 hr)
      have read (z : V) : amount G (f+l) z = amount G f z +
          (pin x (amount G f x) z + pin r (amount G f x) z) := by
        apply read_amount g
        intro i j k a b c m n o
        rw [amount_at g a b c m n o,← Pi.add_apply,← u.ends z i j k a b c m n o]
        simp only [Pi.add_apply]
        ac_rfl
      have sub (z) (nz : amount G (f+l) z ≠ 0) : S z ∧ (z = r ∨ z ∈ s) := by
        by_cases root : z = r
        · exact ⟨root ▸ hr,.inl root⟩
        rw [read,pin,pin,ite_eq_right root,add_zero] at nz
        by_cases eq : z = x
        · rw [eq,ite_eq_left rfl,ink_twice] at nz
          contradiction
        rw [ite_eq_right eq,add_zero] at nz
        simpa [eq] using support z nz
      obtain ⟨k,c,e⟩ := ih sub
      refine ⟨k,c,fun i j off => ?_⟩
      rw [e i j off,Pi.add_apply,(u.support i j).resolve_right (fun m => off m.2.1.2),add_zero]
    apply ih
    intro z nz
    have ne : z ≠ x := fun a => h (a ▸ nz)
    simpa [ne] using support z nz

end Contour
end
end FourColor.Augment.Local.Port.Dual
