import Mettapedia.Combinatorics.WitnessRigidity.BlockGluingNetwork

/-!
# A universal test with one request per unordered pair

On each edge the common answer is matched to itself. The other two
answers belong to a common block of the selected partition.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

variable {A I K M : Type*} {R : A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

abbrev Node (A : Type*) := {s : Finset A // s.card = 2}

theorem count [Fintype A] : Fintype.card (Node A) = (Fintype.card A).choose 2 :=
  Fintype.card_finset_len 2

def node (a b : A) (h : a ≠ b) : Node A := ⟨{a,b},card_pair h⟩

theorem node_swap (a b : A) (h : a ≠ b) : node a b h = node b a h.symm :=
  Subtype.ext (pair_comm a b)

theorem node_mem {a b x : A} {h : a ≠ b} :
    x ∈ (node a b h).val ↔ x = a ∨ x = b := by simp [node]

def Link (E : K → A → A → Prop) (s t : Node A) (k : K) :=
  ∃ (a b c : A) (h : a ≠ b) (g : a ≠ c), s = node a b h ∧ t = node a c g ∧ E k b c

def two (d : M) (s : Node A) (a : A) := if a ∈ s.val then d else 0

variable {E : K → A → A → Prop} {d : M}

omit [IsOrderedAddMonoid M] in
theorem two_rows [Fintype A] (hd : 0 ≤ d) :
    Rows (A := fun _ : Node A => A) (two d) (d+d) := by
  constructor
  · intro s a
    unfold two
    split <;> first | exact hd | exact le_rfl
  · intro s
    obtain ⟨a,b,h,he⟩ := card_eq_two.mp s.property
    unfold two
    rw [sum_ite_mem _ _ (fun _ => d),univ_inter,he,sum_pair h]

omit [LinearOrder M] [IsOrderedAddMonoid M] in
theorem sample_two {a b : A} (h : a ≠ b) (d : M) (x : A) :
    mass univ (fun _ : Bool => d) (sample a b) x = two d (node a b h) x := by
  rw [mass,sum_filter,Fintype.sum_bool,two]
  by_cases ha : x = a
  · subst x
    simp [sample,node_mem,h.symm]
  by_cases hb : x = b
  · subst x
    simp [sample,node_mem,h]
  simp [sample,node_mem,ha,hb,Ne.symm ha,Ne.symm hb]

theorem link_coupled (he : ∀ k, Equivalence (E k)) (hd : 0 ≤ d) :
    Local E (Link E) (two d) (d+d) := by
  rintro _ _ k ⟨a,b,c,h,g,rfl,rfl,hbc⟩
  let f (z i : Bool) := if i then sample a c z else sample a b z
  have hr : Realizes (A := fun _ : Bool => A) univ (fun _ => d) f
      (fun i => if i then two d (node a c g) else two d (node a b h)) (d+d) := by
    refine ⟨fun _ _ => hd,by rw [Fintype.sum_bool],?_⟩
    intro i x
    cases i
    · exact sample_two h _ x
    · exact sample_two g _ x
  refine hr.admits ?_
  intro z _
  cases z
  · exact hbc
  · exact (he k).refl a

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
