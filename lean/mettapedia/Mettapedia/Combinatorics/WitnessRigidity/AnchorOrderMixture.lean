import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSlopes
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCirculation

/-!
# Realization of two integral cycle multiplicities at their exact word length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

theorem cycles_finite [Fintype X] (R : X → X → Prop) : Finite (Cycle R) := by
  let f (C : Cycle R) : Σ S : Finset X, Equiv.Perm ↥S := ⟨C.nodes,C.step⟩
  apply Finite.of_injective f
  rintro ⟨S,hS,e,hm,he,hc⟩ ⟨T,hT,u,hu,ht,hv⟩ h
  obtain ⟨rfl,h⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq h
  rfl

theorem reindex [Fintype I] (x : I → X) (e : Equiv.Perm I)
    (hr : ∀ i, R (x i) (x (e i))) :
    ∃ a b : Fin (Fintype.card I) → X, Balanced univ a b ∧ Power _ R a b ∧
      ∀ p : X → X → ℝ, bill p a b = ∑ i, p (x i) (x (e i)) := by
  let g := (Fintype.equivFin I).symm
  refine ⟨x ∘ g,(x ∘ e) ∘ g,?_,fun i => hr _,fun p =>
    g.sum_comp (fun i => p (x i) (x (e i)))⟩
  intro t
  let f (i : I) := if x i = t then 1 else (0 : ℕ)
  rw [card_filter,card_filter]
  exact ((g.sum_comp f).trans (Equiv.sum_comp e f).symm).trans
    (g.sum_comp (fun i => f (e i))).symm

theorem concatenate (C D : Cycle R) (m n : ℕ) :
    ∃ x y : Fin (m*C.nodes.card+n*D.nodes.card) → X,
      Balanced univ x y ∧ Power _ R x y ∧ ∀ p : X → X → ℝ,
      bill p x y = m*C.weight p + n*D.weight p := by
  let J := (Fin m × ↥C.nodes) ⊕ (Fin n × ↥D.nodes)
  let e : Equiv.Perm J := Equiv.sumCongr ((Equiv.refl _).prodCongr C.step)
    ((Equiv.refl _).prodCongr D.step)
  let x : J → X := Sum.elim (fun t => t.2.val) (fun t => t.2.val)
  have he : ∀ i, R (x i) (x (e i)) := by
    rintro (i|i)
    · exact C.edge i.2
    exact D.edge i.2
  have hh (p : X → X → ℝ) :
      ∑ i, p (x i) (x (e i)) = m*C.weight p + n*D.weight p := by
    simp [J,e,x,Fintype.sum_sum_type,Fintype.sum_prod_type,Cycle.weight]
  have hl := reindex x e he
  have sz : Fintype.card J = m*C.nodes.card+n*D.nodes.card := by simp [J]
  simp only [hh] at hl
  rw [← sz]
  exact hl

theorem test (h : Refines R c R p) :
    Mixtures (fun C : Cycle R => C.weight c) (fun C => C.weight p) := by
  intro C D m n ha
  obtain ⟨x,y,hb,hr,he⟩ := concatenate C D m n
  exact (he p) ▸ (h _ _ _ hb ⟨hr,by rw [he]; exact ha⟩).2

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
