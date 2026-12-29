import Mettapedia.Combinatorics.WitnessRigidity.ServiceGlobal

/-!
# An unused padding price or a two-edit shortcut
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

theorem priceAt_update (w : Z → ℚ) (a : Fin n → Z) (i : Fin n) (z : Z) :
    atSite w (Function.update a i z) i = atSite w a i := by
  funext t
  simp [atSite]

/-- At the tied word, any other axis at the high, middle or low
price permits the two-step construction. -/
theorem spare_price (hw : ∀ z, 0 ≤ w z) (hk : 0 < k) (hc : ¬Corner B w k n)
    {y : Fin n → Z} {i j : Fin n} {u t s v : Z} (hne : j ≠ i)
    (hu : k < atSite w y i u) (ht : atSite w y i t = k)
    (hs : atSite w y i s = k) (hv : atSite w y i v < k) (he : B u t) (hx : B s v) :
    atSite w y i (y j) ≠ k ∧ y j ≠ u ∧ y j ≠ v := by
  let a := Function.update y i t
  have ha : weight n w a = k := ht
  have hp := hk.trans_eq ha.symm
  have hl (z) : atSite w a i z = atSite w y i z := by unfold a; rw [priceAt_update]
  have eq (z z') (h : atSite w y i z = atSite w y i z') : w z = w z' :=
    (atSite_eq hw hp i).mp ((hl _).trans (h.trans (hl _).symm))
  have lt (z z') (h : atSite w y i z < atSite w y i z') : w z < w z' :=
    (atSite_lt hw hp i).mp ((hl _).trans_lt (h.trans_eq (hl _).symm))
  have hh := lt _ _ (ht.trans_lt hu)
  have hl₀ := lt _ _ (hv.trans_eq hs.symm)
  have hi : a i = t := by simp [a]
  have hj : a j = y j := by simp [a,hne]
  have h₁ : w t = w (a i) := congrArg w hi.symm
  have h₂ := (eq _ _ (hs.trans ht.symm)).trans h₁
  refine ⟨fun h => hc (corner hne ha he
    ((eq _ _ (ht.trans h.symm)).trans (congrArg w hj.symm)) hh hx h₂ hl₀),?_,?_⟩
  · intro h
    exact hc (corner hne.symm ha he h₁ hh he (congrArg w (hj.trans h).symm) hh)
  intro h
  exact hc (corner hne ha hx (congrArg w (hj.trans h).symm) hl₀ hx h₂ hl₀)

theorem bridge.path {L : Finset Z} {f : Z → ℚ} (h : bridge A B L f k) :
    ∃ (u t s v : Z), k < f u ∧ f t = k ∧ f s = k ∧ f v < k ∧ B u t ∧ B s v ∧
      pathOn A B (insert v (L.filter fun z => f z = k)) u v := by
  obtain ⟨s,v,⟨u,t,hu,ht,ht',he,hp⟩,hs,hv,_,hx⟩ := h
  let M := L.filter fun z => f z = k
  have h₁ : pathOn A B M u t := single_path he (mem_filter.mpr ⟨ht',ht⟩)
  have h₂ : pathOn A B M u s := Relation.ReflTransGen.trans h₁ hp
  exact ⟨u,t,s,v,hu,ht,hs,hv,he,hx,Relation.ReflTransGen.tail
    (enlarge_path (subset_insert _ _) h₂) (Or.inr ⟨mem_insert_self _ _,hx⟩)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
