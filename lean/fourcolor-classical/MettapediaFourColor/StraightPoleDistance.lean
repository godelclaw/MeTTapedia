import MettapediaFourColor.StraightPoleOpposite

/-!
# Distances between companions of one large face
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable {v w p : W}

/-- Distinct companions of v have to stay more than r steps apart. -/
def FanDistance (G : SimpleGraph W) [G.LocallyFinite] (v : W) (r : ℕ) :=
  ∀ a b, PartnerOf G v a → PartnerOf G v b →
    (∃ t : G.Walk a b, t.length ≤ r) → a = b

def Separated (G : SimpleGraph W) [G.LocallyFinite] (r : ℕ) :=
  ∀ v, 7 ≤ G.degree v → FanDistance G v r

def Distant (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∀ w, PartnerOf G v w → Apart G v w

theorem Only.wide (only : Only G v w) {r : ℕ} : FanDistance G v r :=
  fun a b ha hb _ => (only.2 a ha).trans (only.2 b hb).symm

theorem Only.distant (only : Only G v w) (ap : Apart G v w) : Distant G v :=
  fun a ha => (only.2 a ha).symm ▸ ap

theorem FanDistance.weaken {m n : ℕ} (h : FanDistance G v n) (le : m ≤ n) :
    FanDistance G v m := by
  rintro a b ha hb ⟨t,ht⟩
  exact h a b ha hb ⟨t,ht.trans le⟩

theorem FanDistance.distant (wide : FanDistance G v 5) (fork : Fork G v) :
    Distant G v := by
  intro a ha
  obtain ⟨b,c,hb,hc,bc⟩ := fork
  have far (s : G.Walk v a) (hs : s.length ≤ 2) : False := by
    have same (u : W) (hu : PartnerOf G v u) : a = u := by
      obtain ⟨t,ht⟩ := hu.2.2
      apply wide a u ha hu
      exact ⟨s.reverse.append t,by rw [Walk.length_append, Walk.length_reverse]; omega⟩
    exact bc ((same b hb).symm.trans (same c hc))
  exact ⟨fun e => far (.cons e .nil) (by simp),
    fun _ e f => far (.cons e (.cons f.symm .nil)) (by simp)⟩

theorem Distant.low (far : Distant G v) (vy : G.Adj v y) : G.degree y ≤ 6 := by
  by_contra! h
  exact (far y ⟨vy.ne,h,.cons vy .nil,by simp⟩).1 vy

theorem Distant.outside (far : Distant G v) (cov : Covered G)
    (vp : G.Adj v p) (dp : G.degree p = 5)
    (pa : G.Adj p x) (av : x ≠ v) (va : ¬G.Adj v x) :
    ∃ w, PartnerOf G v w ∧ G.Adj w x := by
  by_cases low : G.degree x ≤ 6
  · obtain ⟨w,e,h⟩ := cov dp pa low
    exact ⟨w,⟨fun eq => va (eq.symm ▸ e.symm),h,
      .cons vp (.cons pa (.cons e .nil)),by simp⟩,e.symm⟩
  exact ((far x ⟨av.symm,Nat.lt_of_not_ge low,
    .cons vp (.cons pa .nil),by simp⟩).2 _ vp pa.symm).elim

end
end FourColor.Augment.Local.Straight.Surround
