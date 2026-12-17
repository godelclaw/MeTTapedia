import MettapediaFourColor.LocalClockLine

/-!
# An attempted ten-step return forces a colouring

Every rim vertex receives one mark modulo two. Hence some vertex
off the pentagon receives odd total mark. Its sector colours cannot
all have returned. This argument imposes no bound on the disk size.
-/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : V → V → V} {i j k l m x y : V} {d : V → V → Ink}

theorem even_total (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∑ x, sumAt G w x = 0 := by
  let A := fun u : V × V => if G.Adj u.1 u.2 then mark (w u.1 u.2) (w u.2 u.1) else 0
  have t : ∑ u, A u = 0 := by
    apply Finset.sum_involution (fun x _ => Prod.swap x)
    · rintro ⟨x,y⟩ _
      change A (x,y) + A (y,x) = 0
      have t : A (y,x) = A (x,y) := by
        simp only [A,adj_comm (u := y) (v := x),mark_symm (w y x)]
      rw [t]
      exact (show ∀ z : F2, z+z = 0 by decide) _
    · rintro ⟨x,y⟩ _ u e
      have b : y = x := congrArg Prod.fst e
      subst y
      exact u (by simp [A])
    · exact fun _ _ => Finset.mem_univ _
    exact fun _ _ => rfl
  rw [Fintype.sum_prod_type] at t
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) t
  have h : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by ext; simp
  rw [sumAt,h,Finset.sum_filter]

theorem rim_total (g : Geometry G) (r : Rho G R) (p : Rim G R i j k l m)
    (w : V → V → ℕ) (u : ∀ ⦃x y⦄, G.Adj x y → w x (R x y) = w y x)
    (a : (w m l, w i m, w j i, w k j, w l k) = scan 10)
    (b : ∀ ⦃x y⦄, hub i j k l m x y → w x y = 2 ^ 10 - 1) :
    ∃ x, beyond i j k l m x ∧ sumAt G w x ≠ 0 := by
  classical
  have atCorner (x y z : V) (e : G.Adj x y) (v : G.Adj x z)
      (n : R x y = z) (m : hub i j k l m x z) :
      sumAt G w x = mark (w x y) 1023 + (mark 1023 (w z x) + mark (w z x) (w x y)) := by
    rw [star g r _ u e,back,n,b m,u v]
    rfl
  rw [show scan 10 = (33,132,528,66,264) from rfl] at a
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := (show w m l = 33 ∧ w i m = 132 ∧ w j i = 528 ∧
      w k j = 66 ∧ w l k = 264 by simpa only [Prod.mk.injEq] using a)
  have s₀ : sumAt G w i = 1 := by
    rw [atCorner i m j p.mi.symm p.ij p.ri (.inl ⟨rfl,rfl⟩),h₁,h₂]
    decide +kernel
  have s₁ : sumAt G w j = 1 := by
    rw [atCorner j i k p.ij.symm p.jk p.rj (.inr (.inl ⟨rfl,rfl⟩)),h₂,h₃]
    decide +kernel
  have s₂ : sumAt G w k = 1 := by
    rw [atCorner k j l p.jk.symm p.kl p.rk (.inr (.inr (.inl ⟨rfl,rfl⟩))),h₃,h₄]
    decide +kernel
  have s₃ : sumAt G w l = 1 := by
    rw [atCorner l k m p.kl.symm p.lm p.rl (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))),h₄,h₀]
    decide +kernel
  have s₄ : sumAt G w m = 1 := by
    rw [atCorner m l i p.lm.symm p.mi p.rm (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))),h₀,h₁]
    decide +kernel
  by_contra! h
  have q : ∑ x, sumAt G w x = ∑ x ∈ ({i,j,k,l,m} : Finset V), sumAt G w x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ v
    exact h x (by simpa [beyond] using v)
  have ti := p.ik r
  have tj := p.step.ik r
  have tk := p.step.step.ik r
  have tl := p.step.step.step.ik r
  have tm := p.step.step.step.step.ik r
  rw [even_total,Finset.sum_insert (by simp [p.ij.ne,ti,tl.symm,p.mi.ne.symm]),
    Finset.sum_insert (by simp [p.jk.ne,tj,tm.symm]),
    Finset.sum_insert (by simp [p.kl.ne,tk]),Finset.sum_insert (by simp [p.lm.ne]),
    Finset.sum_singleton,s₀,s₁,s₂,s₃,s₄] at q
  exact (by decide : (0 : F2) ≠ 1 + (1 + (1 + (1 + 1)))) q

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem no_ten (g : Geometry G) (nt : ¬TaitColorable G)
    (p : Rim G (around D) i j k l m) (b : Paint G (around D) i j k l m d) :
    ∃ x y, beyond i j k l m x ∧ G.Adj x y ∧
      travel G (around D) 10 i j k l m d x y ≠ d x y := by
  obtain ⟨h,t⟩ := rim_read D sphere g nt p b 10
  obtain ⟨x,q,s⟩ := rim_total g (around_rho D sphere g) p _
    (fun _ _ => record_glue D sphere g nt p b 10) h t
  by_contra! no
  exact s (exterior_even D sphere g nt p b q fun y e => no x y q e)

end
end FourColor.Augment.Local.Clock
