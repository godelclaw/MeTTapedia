import Mathlib

/-!
# Geometric selection by a minimum parity edge set

Among the edge subsets with the original degree parities, choose one
with minimum cardinality. Toggling any even-incidence edge set preserves
those parities. In particular a triangle cannot contain two selected
edges. The selection uses no colouring or reducibility assumption.

This is the minimum T-join argument. For fullerene duals its disjoint-path
consequence is Došlić--Vukičević, "Computing the bipartite edge frustration
of fullerene graphs", Discrete Applied Mathematics 155 (2007), Corollary 5,
https://doi.org/10.1016/j.dam.2006.12.003. The proofs here reconstruct the
parity and local triangle-exchange arguments in Lean.
-/

namespace FourColor.MinimumParityEdges

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]

def incidence (S : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  S.filter (fun e => v ∈ e)

def SameParity (S T : Finset (Sym2 V)) : Prop :=
  ∀ v, (incidence S v).card % 2 = (incidence T v).card % 2

def toggle (S T : Finset (Sym2 V)) : Finset (Sym2 V) := (S \ T) ∪ (T \ S)

theorem toggle_card (S T : Finset (Sym2 V)) :
    (toggle S T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have disjoint : Disjoint (S \ T) (T \ S) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    tauto
  have left := Finset.card_sdiff_add_card_inter S T
  have right := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at right
  rw [toggle, Finset.card_union_of_disjoint disjoint]
  omega

theorem incidence_toggle (S T : Finset (Sym2 V)) (v : V) :
    incidence (toggle S T) v = toggle (incidence S v) (incidence T v) := by
  ext e
  simp only [incidence, toggle, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem toggle_parity (S T : Finset (Sym2 V))
    (even : ∀ v, (incidence T v).card % 2 = 0) : SameParity (toggle S T) S := by
  intro v
  rw [incidence_toggle]
  have count := toggle_card (incidence S v) (incidence T v)
  have parity := even v
  omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def IsMinimum (S : Finset (Sym2 V)) : Prop :=
  S ⊆ G.edgeFinset ∧ SameParity S G.edgeFinset ∧
    ∀ T : Finset (Sym2 V), T ⊆ G.edgeFinset → SameParity T G.edgeFinset → S.card ≤ T.card

theorem minimum_exists : ∃ S : Finset (Sym2 V), IsMinimum G S := by
  let choices := G.edgeFinset.powerset.filter (fun S => SameParity S G.edgeFinset)
  have inhabited : choices.Nonempty := by
    refine ⟨G.edgeFinset, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (fun _ h => h), fun _ => rfl⟩
  obtain ⟨S, member, minimum⟩ := choices.exists_min_image Finset.card inhabited
  have selected : S ⊆ G.edgeFinset ∧ SameParity S G.edgeFinset := by
    simpa only [choices, Finset.mem_filter, Finset.mem_powerset] using member
  refine ⟨S, selected.1, selected.2, ?_⟩
  intro T sub parity
  exact minimum T (by simp only [choices, Finset.mem_filter, Finset.mem_powerset]; exact ⟨sub, parity⟩)

theorem minimum_toggle_bound {S : Finset (Sym2 V)} (minimum : IsMinimum G S)
    (T : Finset (Sym2 V)) (sub : T ⊆ G.edgeFinset)
    (even : ∀ v, (incidence T v).card % 2 = 0) : 2 * (S ∩ T).card ≤ T.card := by
  have legal : toggle S T ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with hs | ht
    · exact minimum.1 (Finset.mem_sdiff.mp hs).1
    · exact sub (Finset.mem_sdiff.mp ht).1
  have parity : SameParity (toggle S T) G.edgeFinset :=
    fun v => (toggle_parity S T even v).trans (minimum.2.1 v)
  have bound := minimum.2.2 (toggle S T) legal parity
  have count := toggle_card S T
  omega

/-- A minimum selection contains no nonempty even-incidence subset.
In particular, a cycle cannot remain as an unused closed component. -/
theorem no_even_subset {S : Finset (Sym2 V)} (minimum : IsMinimum G S)
    (T : Finset (Sym2 V)) (sub : T ⊆ S)
    (even : ∀ v, (incidence T v).card % 2 = 0) : T = ∅ := by
  have bound := minimum_toggle_bound G minimum T (sub.trans minimum.1) even
  rw [Finset.inter_eq_right.mpr sub] at bound
  apply Finset.card_eq_zero.mp
  omega

def triangle (a b c : V) : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, a)}

theorem triangle_card {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    (triangle a b c).card = 3 := by
  simp [triangle, Sym2.eq_iff, ab, bc, ca, Ne.symm ab, Ne.symm bc, Ne.symm ca]

theorem triangle_incidence_even {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (v : V) : (incidence (triangle a b c) v).card % 2 = 0 := by
  by_cases va : v = a
  · subst v
    simp [incidence, triangle, Finset.filter_insert, Finset.filter_singleton, Sym2.mem_iff, ab, bc, ca, Ne.symm ab, Ne.symm bc, Ne.symm ca]
  by_cases vb : v = b
  · subst v
    simp [incidence, triangle, Finset.filter_insert, Finset.filter_singleton, Sym2.mem_iff, ab, bc, ca, Ne.symm ab, Ne.symm bc, Ne.symm ca]
  by_cases vc : v = c
  · subst v
    simp [incidence, triangle, Finset.filter_insert, Finset.filter_singleton, Sym2.mem_iff, ab, bc, ca, Ne.symm ab, Ne.symm bc, Ne.symm ca]
  simp [incidence, triangle, Finset.filter_insert, Finset.filter_singleton, Sym2.mem_iff, va, vb, vc]

theorem no_selected_triangle_pair {S : Finset (Sym2 V)} (minimum : IsMinimum G S)
    {v a b : V} (va : s(v, a) ∈ S) (vb : s(v, b) ∈ S) (ab : G.Adj a b) : False := by
  have gav : G.Adj v a := by simpa using minimum.1 va
  have gbv : G.Adj v b := by simpa using minimum.1 vb
  have distinct : s(v, a) ≠ s(v, b) := by
    simp [Sym2.eq_iff, ab.ne, gav.ne, gbv.ne]
  have sub : triangle v a b ⊆ G.edgeFinset := by
    intro e he
    simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simpa using gav
    · simpa using ab
    · simpa using gbv.symm
  have bound := minimum_toggle_bound G minimum (triangle v a b) sub
    (triangle_incidence_even gav.ne ab.ne (Ne.symm gbv.ne))
  rw [triangle_card gav.ne ab.ne (Ne.symm gbv.ne)] at bound
  have pairSub : {s(v, a), s(v, b)} ⊆ S ∩ triangle v a b := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp [va, triangle]
    · simp [vb, triangle, Sym2.eq_swap]
  have count := Finset.card_le_card pairSub
  rw [Finset.card_pair distinct] at count
  omega

end
end FourColor.MinimumParityEdges
