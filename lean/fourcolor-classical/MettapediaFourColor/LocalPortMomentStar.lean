import MettapediaFourColor.LocalPortMomentClass
import MettapediaFourColor.LocalPortMomentRim

/-!
# From a unique colour on a rim to one defect on a spoke

Erasing the centre leaves the other vertices and all their edges
in place. If the centre cannot be restored, every exterior uses
all four colours. The only possible filling at an opened spoke uses
its outer colour at the centre.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h : W} {k : ℕ} [NeZero k] {z : Fin k → W}

namespace RimAt

variable {P : (W → Ink) → Prop}
variable (b : RimAt R x z) {p : W → Ink}
include b

theorem full (s : Stable (erase G (· = x)) P) (no : ∀ q, P q → ¬ Vertex.Proper G q) (hp : P p)
    (ok : Vertex.Proper (erase G (· = x)) p) : Full (p ∘ z) := by
  intro a
  by_contra miss
  classical
  let q (j : W) := if j = x then a else p j
  have fresh {i} (e : G.Adj x i) : q x ≠ q i := by
    obtain ⟨j,rfl⟩ := b.covers e
    simpa only [q,ite_true,ite_eq_right e.symm.ne] using
      (show a ≠ p (z j) from fun he => miss ⟨j,he.symm⟩)
  have eq : q = Function.update p x a := by
    funext j
    by_cases hj : j = x <;> simp [q,hj]
  apply no q (eq.symm ▸ (s.edit ok (u := x) rfl a).mpr hp)
  intro i j e
  by_cases a : i = x
  · subst i; exact fresh e
  by_cases c : j = x
  · subst j; exact (fresh e.symm).symm
  simpa only [q,ite_eq_right a,ite_eq_right c] using
    (show p i ≠ p j from ok ⟨a,c,e⟩)

variable [Fintype W] [DecidableEq W]

omit [Fintype W] in
theorem replace (p : W → Ink) (i : Fin k) (t : Ink) :
    Defect G x (z i) (Function.update p x t) ↔
      Vertex.Proper (erase G (· = x)) p ∧ (∀ j, p (z j) = p (z i) → j = i) ∧ t = p (z i) := by
  have keep (j) : Function.update p x t (z j) = p (z j) :=
    Function.update_of_ne (b.spoke j).symm.ne _ _
  constructor
  · intro d
    have same := d.1
    rw [Function.update_self,keep] at same
    refine ⟨d.outside (I := (· = x)) rfl (fun _ n => Function.update_of_ne n _ _),?_,same⟩
    intro j e
    have atj : Function.update p x t x = Function.update p x t (z j) := by
      rw [Function.update_self,keep,e,same]
    exact b.dist ((d.2 (b.spoke j) atj).resolve_right (fun k => (b.spoke i).ne k.1)).2
  rintro ⟨ok,u,rfl⟩
  have hit {j} (e : G.Adj x j)
      (a : Function.update p x (p (z i)) x = Function.update p x (p (z i)) j) : j = z i := by
    obtain ⟨l,rfl⟩ := b.covers e
    rw [Function.update_self,Function.update_of_ne (b.spoke l).symm.ne] at a
    exact congrArg z (u l a.symm)
  refine ⟨by rw [Function.update_self,keep],?_⟩
  intro j l e a
  by_cases jx : j = x
  · subst j; exact .inl ⟨rfl,hit e a⟩
  by_cases lx : l = x
  · subst l; exact .inr ⟨hit e.symm a.symm,rfl⟩
  rw [Function.update_of_ne jx,Function.update_of_ne lx] at a
  exact False.elim (ok ⟨jx,lx,e⟩ a)

theorem opening_count (st : Stable (erase G (· = x)) P) (i : Fin k) :
    openings (slice (erase G (· = x)) P) z i = 4 * count P G x (z i) := by
  unfold count
  rw [← fourfold x (fun p => if Defect G x (z i) p ∧ P p then (1:ℤ) else 0)]
  unfold openings slice
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [b.replace,uniqueAt,Function.comp_apply]
  by_cases g : Vertex.Proper (erase G (· = x)) p
  · simp only [st.edit g (u := x) rfl]
    by_cases hp : P p
    case neg => simp [hp]
    simp only [hp,and_true]
    by_cases s : ∀ j, p (z j) = p (z i) → j = i
    · have e := eq_true s
      simp [g,e]
    simp [g,s]
  simp [g]

omit b in
theorem five_counts [G.LocallyFinite] {z : Fin 5 → W} (r : RimAt R x z)
    (tri : Triangular R) (disk : Divides (erase G (· = x)) z)
    (st : Stable (erase G (· = x)) P) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    count P G x (z 0) = count P G x (z 1) := by
  have cl := st.closed
  have s := pentagon disk cl (fun p hp i => cl.good p hp ⟨(r.spoke i).symm.ne,
    (r.spoke _).symm.ne,r.edge tri i⟩)
    (fun p hp => r.full st no (Finset.mem_filter.mp hp).2.2 (cl.good p hp))
  rw [r.opening_count st,r.opening_count st] at s
  omega

omit b in
theorem six_counts [G.LocallyFinite] {z : Fin 6 → W} (r : RimAt R x z)
    (tri : Triangular R) (disk : Divides (erase G (· = x)) z)
    (st : Stable (erase G (· = x)) P) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    count P G x (z 0) - count P G x (z 3) = count P G x (z 2) - count P G x (z 5) := by
  have cl := st.closed
  have s := hexagon disk cl (fun p hp i => cl.good p hp ⟨(r.spoke i).symm.ne,
    (r.spoke _).symm.ne,r.edge tri i⟩)
    (fun p hp => r.full st no (Finset.mem_filter.mp hp).2.2 (cl.good p hp))
  simp only [r.opening_count st] at s
  omega

end RimAt
end
end FourColor.Augment.Local.Port.Dual.Moment
