import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthAddress

/-!
# Realization with actual perfect binary trees
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
variable {k r : ℕ}
variable {I J : Type*} {R : I → J → Prop}
def Binary (d : ℕ) (R : I → J → Prop) :=
  ∃ (g : I → Shape d) (h : J → Shape d),
    (∀ i p, (interpret (g i)).guarantees p ↔ majority p) ∧
    (∀ j p, (interpret (h j)).guarantees p ↔ majority p) ∧
    (∀ i j, Joint Eq (interpret (g i)) (interpret (h j)) ↔ R i j)

theorem realize_binary (g : I → Game) (h : J → Game)
    (tg : ∀ i, Fits d (g i)) (th : ∀ j, Fits d (h j))
    (hg : ∀ i p, (g i).guarantees p ↔ majority p)
    (hh : ∀ j p, (h j).guarantees p ↔ majority p)
    (hr : ∀ i j, Joint Eq (g i) (h j) ↔ R i j) : Binary d R := by
  choose x hx he using tg
  choose y hy hu using th
  refine ⟨x,y,fun i p => ?_,fun j p => ?_,fun i j => ?_⟩
  · rw [← hg i p]
    exact ⟨accepts (he i),accepts (hx i)⟩
  · rw [← hh j p]
    exact ⟨accepts (hu j),accepts (hy j)⟩
  rw [← hr i j]
  exact ⟨fun h => (Tree.replace (Tree.replace h (he i)).swap (hu j)).swap,
    fun h => (Tree.replace (Tree.replace h (hx i)).swap (hy j)).swap⟩

theorem identity_upper (h : n ≤ 2^(2^k)) : Binary (17+3*k) (fun i j : Fin n => i = j) := by
  obtain ⟨w,ha,hh,he⟩ := words_finite h
  apply realize_binary (fun i => (w i).dual) w (fun i => (ha i).swap) ha _ hh
    (fun i j => he i j)
  intro i p
  rw [dual_force,hh,majority_dual]

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
