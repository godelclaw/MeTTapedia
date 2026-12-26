import Mettapedia.Combinatorics.WitnessRigidity.ProfileTree

/-!
# A cubic bipartite graph and the graph subdividing its edges

Each edge has one endpoint of each parity. The three generator labels
are also an edge colouring, so nonbacktracking walks correspond to
reduced words. Bounds on word length ensure the walk visits distinct
vertices even after subdivision.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open DynamicCover Sum

abbrev Root (R : Type*) := Bool × R
abbrev Edge (R : Type*) := R × Colour
abbrev Site (R : Type*) := Root R ⊕ Edge R

namespace Tree
variable {R : Type*} {n : ℕ} (T : Tree R n)

def hop (i : Colour) (x : Root R) : Root R := (!x.1, T.gen i x.2)
def link (x : Root R) (i : Colour) : Edge R :=
  (if x.1 then T.gen i x.2 else x.2, i)
def base (b : Edge R) (a : Bool) : Root R := (a, if a then T.gen b.2 b.1 else b.1)

theorem hop_inv (i : Colour) : Function.Involutive (T.hop i) := by
  intro x
  simp [hop, T.inv i x.2]

theorem hop_ne (i : Colour) (x : Root R) : T.hop i x ≠ x := by
  rintro h
  have k := congrArg Prod.fst h
  simp [hop] at k

theorem link_inj (x : Root R) : Function.Injective (T.link x) :=
  fun _ _ h => congrArg Prod.snd h

theorem link_hop (x : Root R) (i : Colour) : T.link (T.hop i x) i = T.link x i := by
  rcases x with ⟨a, x⟩
  cases a <;> simp [link, hop, T.inv i x]

theorem base_link (x : Root R) (i : Colour) : T.base (T.link x i) x.1 = x := by
  rcases x with ⟨a, x⟩
  cases a <;> simp [link, base, T.inv i x]

theorem other_base (x : Root R) (i : Colour) :
    T.base (T.link x i) (!x.1) = T.hop i x := by
  simpa only [link_hop] using! T.base_link (T.hop i x) i

theorem link_base (b : Edge R) (a : Bool) : T.link (T.base b a) b.2 = b := by
  rcases b with ⟨u, i⟩
  cases a <;> simp [link, base, T.inv i u]

theorem hop_base (b : Edge R) (a : Bool) : T.hop b.2 (T.base b a) = T.base b (!a) := by
  simpa only [link_base] using! (T.other_base (T.base b a) b.2).symm

theorem link_eq {x y : Root R} {i j : Colour} (h : T.link x i = T.link y j) :
    i = j ∧ (y = x ∨ y = T.hop i x) := by
  refine ⟨congrArg Prod.snd h, ?_⟩
  have e : y = T.base (T.link x i) y.1 := by rw [h, T.base_link]
  by_cases a : y.1 = x.1
  · exact .inl (e.trans (by rw [a, T.base_link]))
  · have ne : y.1 = !x.1 := by revert a; cases y.1 <;> cases x.1 <;> decide
    exact .inr (e.trans (by rw [ne, T.other_base]))

def adj : Site R → Site R → Prop
  | inl x, inr b | inr b, inl x => T.link x b.2 = b
  | _, _ => False

theorem symmetric : Std.Symm T.adj where
  symm := by rintro (x|b) (y|c) e <;> exact e

def nodes (x : Root R) : List Colour → List (Root R)
  | [] => [x]
  | i :: l => x :: nodes (T.hop i x) l

def edges (x : Root R) : List Colour → List (Edge R)
  | [] => []
  | i :: l => T.link x i :: edges (T.hop i x) l

def walk (x : Root R) : List Colour → List (Site R)
  | [] => [inl x]
  | i :: l => inl x :: inr (T.link x i) :: walk (T.hop i x) l

theorem walk_length (x : Root R) (l : List Colour) :
    (T.walk x l).length = 2*l.length+1 := by
  induction l generalizing x with
  | nil => simp [walk]
  | cons i l ih => simp only [walk, List.length_cons, ih]; omega

theorem edge_length (x : Root R) (l : List Colour) :
    (T.edges x l).length = l.length := by
  induction l generalizing x with
  | nil => simp [edges]
  | cons i l ih => simp [edges, ih]

theorem walk_take (x : Root R) (l : List Colour) (k : ℕ) :
    T.walk x (l.take k) = (T.walk x l).take (2*k+1) := by
  induction l generalizing x k with
  | nil => simp [walk]
  | cons i l ih =>
    cases k with
    | zero => rfl
    | succ k => simp [walk, Nat.mul_succ, ih]

theorem root_mem {x y : Root R} {l : List Colour} :
    inl y ∈ T.walk x l ↔ y ∈ T.nodes x l := by
  induction l generalizing x with
  | nil => simp [walk, nodes]
  | cons i l ih => simp [walk, nodes, ih]

theorem edge_mem {x : Root R} {b : Edge R} {l : List Colour} :
    inr b ∈ T.walk x l ↔ b ∈ T.edges x l := by
  induction l generalizing x with
  | nil => simp [walk, edges]
  | cons i l ih => simp [walk, edges, ih]

theorem both_nodes {x : Root R} {b : Edge R} {l : List Colour}
    (h : b ∈ T.edges x l) (a : Bool) : T.base b a ∈ T.nodes x l := by
  induction l generalizing x with
  | nil => simp [edges] at h
  | cons i l ih =>
    rw [edges, List.mem_cons] at h
    rw [nodes]
    rcases h with rfl | h
    · by_cases eq : a = x.1
      · simp [eq, T.base_link]
      · have ne : a = !x.1 := by revert eq; cases a <;> cases x.1 <;> decide
        rw [ne, T.other_base]
        cases l <;> simp [nodes]
    · exact List.mem_cons_of_mem _ (ih h)

theorem root_pre {x y : Root R} {l : List Colour} (h : y ∈ T.nodes x l) :
    ∃ p, p <+: l ∧ follow T.gen x.2 p = y.2 := by
  induction l generalizing x with
  | nil =>
    simp [nodes] at h
    exact ⟨[], List.prefix_rfl, by rw [h]; rfl⟩
  | cons i l ih =>
    rw [nodes, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], List.nil_prefix, rfl⟩
    obtain ⟨p, hp, eq⟩ := ih h
    exact ⟨i :: p, by obtain ⟨t, rfl⟩ := hp; exact ⟨t, rfl⟩, eq⟩

theorem no_return {i : Colour} {l : List Colour} (red : Reduced (i :: l))
    (le : (i :: l).length ≤ n) (x : Root R) : x ∉ T.nodes (T.hop i x) l := by
  intro h
  obtain ⟨p, hp, eq⟩ := T.root_pre h
  have pre : i :: p <+: i :: l := by obtain ⟨t, rfl⟩ := hp; exact ⟨t, rfl⟩
  have e := T.free x.2 (i :: p) (red.prefix pre) (pre.length_le.trans le) eq
  contradiction

theorem simple {l : List Colour} (red : Reduced l) (le : l.length ≤ n) (x : Root R) :
    (T.edges x l).Nodup ∧ (T.walk x l).Nodup := by
  induction l generalizing x with
  | nil => simp [edges, walk]
  | cons i l ih =>
    have h := T.no_return red le x
    have ne : T.link x i ∉ T.edges (T.hop i x) l := by
      intro he
      exact h (by simpa only [base_link] using T.both_nodes he x.1)
    obtain ⟨e, w⟩ := ih (reduced_cons.mp red).2 (by simp at le; omega) (T.hop i x)
    simp [edges, walk, root_mem, edge_mem, ne, h, e, w]

end Tree
end Mettapedia.Combinatorics.WitnessRigidity.Profile
