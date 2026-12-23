import Mettapedia.Combinatorics.WitnessRigidity.CommitmentMatching
import Mettapedia.Combinatorics.WitnessRigidity.CommitmentEdges

/-!
# Two readings pin every pair of equally large uniform subsets
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
variable {n : ℕ} {a : Fin n → X} {b : Fin n → Y}
theorem cycle [Nontrivial I] (ha : Function.Injective a) (hb : Function.Injective b)
    (hn : 0 < n) : Pinned I (uniform (labels a)) (uniform (labels b)) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let c := b ∘ finRotate n
  have hc : Function.Injective c := hb.comp (finRotate n).injective
  let π := fun t => if t = i then matching a b else matching a c
  have hj (t : I) : Joint (uniform (labels a)) (uniform (labels b)) (π t) := by
    by_cases h : t = i
    · simpa [π,h] using matched ha hb
    simpa [π,h,c,relabel] using matched ha hc
  obtain ⟨r,s,ρ,hr,hs,hk,hu,hv,he⟩ := reduce_edges (label_law ha hn) π hj
  have hi := match_masses ha hb (he i).1 (by simpa [π] using (he i).2)
  have hj' := match_masses ha hc (he j).1 (by simpa [π,Ne.symm hij] using (he j).2)
  have hh (t) : s (b (finRotate n t)) = s (b t) := (hj' t).symm.trans (hi t)
  have eq := rotate_constant (fun t => s (b t)) hh
  have hy := uniform_of_constant hs hb hn hv eq
  have hx := uniform_of_constant hr ha hn hu fun t u =>
    (hi t).trans ((eq t u).trans (hi u).symm)
  rwa [hx,hy] at hk

omit [Fintype X] in
theorem enumerate {s : Finset X} (h : s.card = n) :
    ∃ a : Fin n → X, Function.Injective a ∧ labels a = s := by
  let e := s.equivFinOfCardEq h
  let a := fun i => (e.symm i).val
  refine ⟨a,Subtype.val_injective.comp e.symm.injective,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,rfl⟩ := member hx
    exact (e.symm i).property
  intro hx
  exact mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,by simp [a]⟩

theorem uniform_pinned [Nontrivial I] {s : Finset X} {t : Finset Y}
    (hs : s.Nonempty) (hst : s.card = t.card) :
    Pinned I (uniform s) (uniform t) := by
  obtain ⟨a,ha,he⟩ := enumerate (s := s) rfl
  obtain ⟨b,hb,hf⟩ := enumerate hst.symm
  have hc := cycle (I := I) ha hb (card_pos.mpr hs)
  rwa [he,hf] at hc

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
