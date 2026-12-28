import Mettapedia.Combinatorics.WitnessRigidity.PrefixAligned
import Mettapedia.Combinatorics.WitnessRigidity.LabelSubcube
import Mettapedia.Combinatorics.WitnessRigidity.PrefixPolynomial

/-!
# Lower bounds on a preselected family with identical variable addresses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection ProbeProjection.Rows LabelCover Isolation SkipProgram SkipLaw SkipHosts SkipTrace
open scoped Classical

noncomputable section

variable {I Q : Type} {L Y K R H A : Type*}
variable [Fintype I] [Fintype Y] [Fintype R]

/-- Every permutation of witness names and every choice of fixed bits is
made before the filter list. Even correctness limited to some single member
of this family, chosen against the list, forces the state lower bound. -/
def Bank (D : ℕ) (I A K : Type*) {b : ℕ} (e : Tag Y ↪ Bits R)
    (p : A → Wiring I (Address b R)) [Fintype I] :=
  (∀ u v, (p u).tap = (p v).tap) ∧ (∀ u, (p u).Separate univ) ∧
  (∀ u x, dom e b ((p u).bit x) ∧ ∃ y, sat e b ((p u).bit x) y) ∧
  ∀ F : K → Finset (Bits Y), ∃ u,
    ∀ (Q : Type) [Fintype Q] (M : Machine (Address b R) Q) (out : Q → K),
      (∀ x, Selects M out ((p u).bit x) (Success (sat e b ((p u).bit x)) F)
        (Fintype.card I / 10000)) → 2^(Fintype.card I / D) ≤ Fintype.card Q

variable [Fintype L]

theorem assemble {D k b : ℕ} {G : I → I → Prop} (hg : Hard D G)
    {T : I → Finset (Alphabet L)} (ht : ∀ i, (T i).card ≤ 100) (hw : Represents T (Legal G))
    {d : A → Bits Y} {w : A → Seed Y (Alphabet L)}
    (h : Universal K d (fun i => label (w i))) (e : Tag Y ↪ Bits R)
    (hk : Fintype.card Y ≤ 2^k)
    (hb : commonBudget (Fintype.card I) (Fintype.card Y)
      (1+100*(label_size (Fintype.card L) k+1)) ≤ b) :
    ∃ p : A → Wiring I (Address b R), Bank D I A K e p := by
  obtain ⟨p,hp,he⟩ := fixed_positions e d (fun u i y => label (w u) y ∈ T i)
    (fun u i => membership hk (w u) (ht i)) hb
  have eq (u : A) (x : Bits I) :
      sat e b ((p u).bit x) = extend (d u) (label (w u)) (Enabled T x) := by
    funext y
    exact propext ((he u).2 x |>.2 y)
  refine ⟨p,hp,fun u => (he u).1,?_,?_⟩
  · intro u x
    exact ⟨((he u).2 x).1,d u,by rw [eq]; exact Or.inl rfl⟩
  · intro F
    obtain ⟨u,hu⟩ := h F
    refine ⟨u,?_⟩
    intro Q _ M out hs
    refine hard_separate (yes := fun j => d u ∈ F j) hg ?_ hs (he u).1
    intro x j hj
    rw [eq] at hj
    exact (decode hu hj).trans (hw x).symm

variable [Fintype H] [Fintype K]

theorem bank {D k b : ℕ} {G : I → I → Prop} {side : I → Bool}
    (hs : ∀ i j, G i j → G j i) (hc : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : Hard D G)
    (e : Tag Y ↪ Bits R) (f : H ↪ Y) (hk : Fintype.card Y ≤ 2^k)
    (hb : 2 * capacity (Fintype.card I) (Fintype.card Y) (Fintype.card L) k ≤ b)
    (hq : 2 ≤ 2^Fintype.card L) (hr : 100 * Fintype.card I ≤ 2^Fintype.card L)
    (hsize : 2 * (Fintype.card K * 2^Fintype.card L * (2^Fintype.card L - 1)) ≤
      2^Fintype.card H) :
    ∃ p : Fin (LabelCover.count (Fintype.card K) (2^Fintype.card H)) → Wiring I (Address b R),
      Bank D I _ K e p := by
  rw [← alphabet_card] at hq hr hsize
  obtain ⟨T,ht,he⟩ := graph_table hs hc hd hq hr
  obtain ⟨d,w,hu⟩ := smaller f hq hsize
  apply assemble hg ht he hu e hk
  apply le_trans _ hb
  unfold commonBudget capacity budget
  simp only [mul_add,mul_one]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
