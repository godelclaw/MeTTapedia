import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateTree

/-!
# When can we keep every query and change only the answers?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
namespace Cylinder
variable {I V O B : Type*} {k : ℕ}
variable {R : (I → V) → O → Prop} {S : (I → V) → B → Prop}
def Ready (R : (I → V) → O → Prop) (x : I → V) (s : Finset I) : Prop :=
  ∃ a, ∀ y, (∀ i ∈ s, x i = y i) → R y a

def Transfers (R : (I → V) → O → Prop) (S : (I → V) → B → Prop) : Prop :=
  ∀ x s, Ready R x s → Ready S x s

def Solves (R : (I → V) → O → Prop) (t : QueryTree I V O k) :=
  ∀ x, R x (t.run x)

inductive Relabels : {k : ℕ} → QueryTree I V O k → QueryTree I V B k → Prop
  | leaf {n} (o : O) (b : B) : Relabels (.done (k := n) o) (.done b)
  | ask {n : ℕ} (i : I) (f : V → QueryTree I V O n) (g : V → QueryTree I V B n)
      (next : ∀ v, Relabels (f v) (g v)) : Relabels (.ask i f) (.ask i g)

variable [DecidableEq I]

theorem Relabels.trace {t : QueryTree I V O k} {u : QueryTree I V B k} (h : Relabels t u)
    (x : I → V) : t.trace x = u.trace x := by
  induction h with
  | leaf => rfl
  | ask i f g _ ih => rw [QueryTree.trace,QueryTree.trace,ih (x i)]

theorem leaf_answers [Nonempty B] (t : QueryTree I V O k) (P : (I → V) → Prop)
    (h : ∀ x, P x → ∃ b, ∀ y, P y → (∀ i ∈ t.trace x, x i = y i) → S y b) :
    ∃ u : QueryTree I V B k, Relabels t u ∧ ∀ x, P x → S x (u.run x) := by
  induction t generalizing P with
  | done a =>
    by_cases hn : ∃ x, P x
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨b,hb⟩ := h x hx
      exact ⟨.done b,.leaf a b,fun y hy => hb y hy (by simp [QueryTree.trace])⟩
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨.done b,.leaf a b,fun x hx => False.elim (hn ⟨x,hx⟩)⟩
  | ask i f ih =>
    have step (v : V) := ih v (fun x => P x ∧ x i = v) (by
      rintro x ⟨hx,rfl⟩
      obtain ⟨b,hb⟩ := h x hx
      refine ⟨b,fun y hy he => hb y hy.1 ?_⟩
      intro j hj
      rw [QueryTree.trace] at hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hy.2.symm
      exact he _ hj)
    choose g hg hw using step
    exact ⟨.ask i g,.ask i f g hg,fun x hx => hw (x i) x ⟨hx,rfl⟩⟩

theorem transfer [Nonempty B] (h : Transfers R S) {t : QueryTree I V O k} (ht : Solves R t) :
    ∃ u : QueryTree I V B k, Relabels t u ∧ Solves S u := by
  obtain ⟨u,hu,hs⟩ := leaf_answers (S := S) t (fun _ => True) (by
    intro x _
    obtain ⟨b,hb⟩ := h x (t.trace x) ⟨t.run x,fun y he => by
      rw [t.indistinguishable he]
      exact ht y⟩
    exact ⟨b,fun y _ => hb y⟩)
  exact ⟨u,hu,fun x => hs x trivial⟩

end Cylinder

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
