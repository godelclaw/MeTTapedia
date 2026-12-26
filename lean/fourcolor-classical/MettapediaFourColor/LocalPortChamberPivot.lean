import MettapediaFourColor.LocalPortChamberOdd

/-!
# An isolated change or two opposite changes

At an isolated change the neighbours must alternate bits around
the changed vertex. Otherwise a triangle would have all three
vertices in one bipartite graph. With at least two changes there
must be one of each sign. Even a single attempted move forces an
odd walk through a vertex with the opposite change.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}


def Alone (b c : W → F2) (x : W) :=
  b x ≠ c x ∧ ∀ y, y ≠ x → b y = c y

theorem no_triangle (v : Viable H b) {x y t : W}
    (a : H.Adj x y) (d : H.Adj x t) (e : H.Adj y t) (s : b x = b y) (k : b x = b t) :
    False := by
  obtain ⟨f,h⟩ := viable_iff.mp v
  exact (show ∀ x y z : F2, x ≠ y → x ≠ z → y ≠ z → False by decide +kernel)
    _ _ _ (h ⟨a,s⟩) (h ⟨d,k⟩) (h ⟨e,s.symm.trans k⟩)

def Opposite (H : SimpleGraph W) (b c : W → F2) (x : W) :=
  ∃ y, H.Adj x y ∧ b y = c x ∧ c y = b x

theorem alternating (u : Viable H b) (v : Viable H c) {x y t : W} (ne : b x ≠ c x)
    (no : ¬Opposite H b c x)
    (a : H.Adj x y) (d : H.Adj x t) (e : H.Adj y t) : b y ≠ b t := by
  intro eq
  have n : b x ≠ b y := fun h => no_triangle u a d e h (h.trans eq)
  have f : c x = b y := (show ∀ x y z : F2, x ≠ y → x ≠ z → y = z by decide +kernel)
    _ _ _ ne n
  have far {i} (h : H.Adj x i) (r : c x = b i) : c x = c i := by
    have d : c i ≠ b x := fun k => no ⟨i,h,r.symm,k⟩
    exact (show ∀ x y z : F2, x ≠ y → x ≠ z → y = z by decide +kernel)
      _ _ _ ne d.symm
  exact no_triangle v a d e (far a f) (far d (f.trans eq))

theorem even_ring {k : ℕ} [NeZero k] (f : Fin k → F2) (e : ∀ i, f i ≠ f (i + 1)) :
    Even k := by
  let a (i) : ℕ := if f i = 0 then 1 else 0
  have eq (i) : a i + a (i+1) = 1 :=
    (show ∀ x y : F2, x ≠ y → (if x = 0 then 1 else 0 : ℕ) +
      (if y = 0 then 1 else 0) = 1 by decide +kernel) _ _ (e i)
  have s : (∑ i, a (i+1)) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight (1 : Fin k)) a
  refine ⟨∑ i, a i,?_⟩
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  simpa only [Finset.sum_add_distrib,s,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using count.symm

def change (b c : W → F2) (i x : W) := if x = i then c x else b x

theorem Tight.one (l : Tight H z b c) (a : b i ≠ c i) (other : ¬ Alone b c i) :
    ∃ r, ∃ t : (graph H (change b c i)).Walk r r, t.length % 2 = 1 ∧ i ∈ t.support ∧
      ∃ j ∈ t.support, b j = c i ∧ c j = b i := by
  have w : Between b c (change b c i) := by
    intro x
    unfold change
    split <;> simp
  have diff : change b c i ≠ b := fun e => a (by simpa [change] using (congrFun e i).symm)
  have rest : change b c i ≠ c :=
    fun e => other ⟨a,fun x h => by simpa [change,h] using congrFun e x⟩
  obtain ⟨r,t,h,_⟩ := l.mixed w diff rest
  obtain ⟨x,xt,dx⟩ := must_use t h l.left.1
  obtain ⟨y,yt,dy⟩ := must_use t h l.right.1
  have xi : x = i := by by_contra no; simp [change,no] at dx
  subst x
  have yi : y ≠ i := by rintro rfl; simp [change] at dy
  have same := (support_same t y yt).trans (support_same t i xt).symm
  unfold change at same dy
  rw [ite_eq_right yi,ite_eq_left rfl] at same
  rw [ite_eq_right yi] at dy
  refine ⟨r,t,h,xt,y,yt,same,?_⟩
  exact (show ∀ x y z : F2, x ≠ y → x ≠ z → y = z by decide +kernel)
    _ _ _ (by rwa [← same] : c i ≠ c y) a.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
