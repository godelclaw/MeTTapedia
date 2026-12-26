import MettapediaFourColor.LocalPortOverlapJoint

/-!
# The exact obstruction to adding one vertex to a bipartite part

The obstruction is two neighbours of different high bits on one
component. In its absence, reverse each component that needs it.
All choices use the same colouring of the whole graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}


def move (b : W → F2) (x : W) (i : W) : F2 := if i = x then b i + 1 else b i

def Bar (H : SimpleGraph W) (b : W → F2) (x : W) (p : W → Ink) :=
  ∃ i j, H.Adj x i ∧ H.Adj x j ∧ b i ≠ b x ∧ b j ≠ b x ∧
    (graph H b).Reachable i j ∧ p i ≠ p j

theorem obstruction (hp : Lift H b p) (e : Bar H b x p) : ¬Viable H (move b x) := by
  obtain ⟨i,j,hi,hj,ni,nj,path,d⟩ := e
  rintro ⟨q,hq⟩
  have preserve {u v} (h : (graph H b).Reachable i u) (k : (graph H b).Adj u v) :
      (Common H b (move b x)).Adj u v := by
    have ux : u ≠ x := fun t => ni ((mono h).trans (congrArg b t))
    have vx : v ≠ x := fun t => ni ((mono (h.trans k.reachable)).trans (congrArg b t))
    exact ⟨k,k.1,by simp [move,ux,vx,k.2]⟩
  have lift : (Common H b (move b x)).Reachable i j := by
    rw [reachable_iff_reflTransGen] at path ⊢
    clear d nj hj
    induction path with
    | refl => exact .refl
    | tail h k ih => exact ih.tail (preserve (by rwa [reachable_iff_reflTransGen]) k)
  have link {i} (h : H.Adj x i) (n : b i ≠ b x) : q x + q i = ink 2 := by
    have edge : (graph H (move b x)).Adj x i :=
      ⟨h,by simp only [move,ite_true,ite_eq_right h.ne.symm]
            exact (show ∀ u v : F2, v ≠ u → u + 1 = v by decide +kernel) _ _ n⟩
    rw [← underlying hq] at edge
    exact edge.2
  have same := add_left_cancel ((link hi ni).trans (link hj nj).symm)
  exact d (add_right_cancel (by simpa only [same] using phase hp hq lift : p i + q j = p j + q j))

theorem move_iff (hp : Lift H b p) : Viable H (move b x) ↔ ¬Bar H b x p := by
  refine ⟨fun h t => obstruction hp t h,fun no => ?_⟩
  let S (i : W) := ∃ j, H.Adj x j ∧ b j ≠ b x ∧ (p j).1 = 0 ∧ (graph H b).Reachable j i
  have h := Seam.switch hp S (by
    rintro u v e ⟨j,t,d,f,l⟩
    exact ⟨j,t,d,f,l.trans e.reachable⟩)
  let q (i) := if S i then p i + ink 2 else p i
  have at_edge (i) (t : H.Adj x i) (d : b i ≠ b x) : (q i).1 ≠ 0 := by
    by_cases mark : S i
    · obtain ⟨j,k,f,e,r⟩ := mark
      have eq : p i = p j := by
        by_contra v
        exact no ⟨i,j,t,k,d,f,r.symm,v⟩
      have yes : S i := ⟨j,k,f,e,r⟩
      unfold q
      rw [ite_eq_left yes,eq]
      exact (show ∀ y : Ink, y.1 = 0 → (y + ink 2).1 ≠ 0 by decide +kernel) _ e
    unfold q
    rw [ite_eq_right mark]
    exact fun e => mark ⟨i,t,d,e,.rfl⟩
  have tag (i) : (q i).2 = b i := (bit_eq _).symm.trans (h.2 _)
  let t (i) : F2 := if i = x then 0 else (q i).1
  have first {i} (e : (graph H (move b x)).Adj x i) : t i ≠ t x := by
    have same := e.2
    simp only [move,ite_true,ite_eq_right e.1.ne.symm] at same
    have ne := (show ∀ a b : F2, a + 1 = b → b ≠ a by decide +kernel) _ _ same
    simp only [t,ite_true,ite_eq_right e.1.ne.symm]
    exact at_edge i e.1 ne
  refine viable_iff.mpr ⟨t,fun i j e => ?_⟩
  by_cases a : i = x
  · subst i
    exact (first e).symm
  by_cases c : j = x
  · subst j
    exact first e.symm
  have same := e.2
  simp only [move,ite_eq_right a,ite_eq_right c] at same
  simp only [t,ite_eq_right a,ite_eq_right c]
  exact fun eq => h.1 e.1 (Prod.ext eq ((tag i).trans (same.trans (tag j).symm)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
