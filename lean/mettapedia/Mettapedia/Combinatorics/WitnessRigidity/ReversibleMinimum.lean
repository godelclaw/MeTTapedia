import Mettapedia.Combinatorics.WitnessRigidity.ReversibleChoice

/-!
# Trading carried elements for consistency

Carry a nonempty subset of size l and return its least member.
Across different histories to a k-set there can be at most k − l + 1
answers. Indeed, the largest possible answer still has at least l − 1
larger elements in the set.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction

variable {I A : Type*} [LinearOrder I] {s t : Finset I} {letter : A → Perm I}

theorem live (ne : t.Nonempty) (u : orbit (Perm I) t) : u.val.Nonempty := by
  obtain ⟨v,g,rfl⟩ := u
  obtain ⟨i,hi⟩ := ne
  exact ⟨g i,smul_mem_smul_finset hi⟩

def minimum (letter : A → Perm I) (ne : t.Nonempty) : Machine A I (orbit (Perm I) t) where
  start := ⟨t,mem_orbit_self _⟩
  update u a := ⟨letter a • u.val,mem_orbit_of_mem_orbit _ u.property⟩
  answer u := u.val.min' (live ne u)

theorem minimum_walk (ne : t.Nonempty) (u : orbit (Perm I) t) (l : List A) :
    ((minimum letter ne).walk u l).val = product letter l • u.val := by
  induction l generalizing u with
  | nil => simp [Machine.walk,product]
  | cons a l ih =>
    change ((minimum letter ne).walk ((minimum letter ne).update u a) l).val = _
    rw [ih,product,mul_smul]
    rfl

theorem content (ne : t.Nonempty) (sub : t ⊆ s) (l : List A) :
    let u := (minimum letter ne).walk (minimum letter ne).start l
    u.val ⊆ product letter l • s ∧ u.val.card = t.card := by
  dsimp only
  rw [minimum_walk]
  change product letter l • t ⊆ _ ∧ (product letter l • t).card = _
  exact ⟨image_mono (fun i => (product letter l) i) sub,size _ _⟩

theorem minimum_ok (ne : t.Nonempty) (sub : t ⊆ s) (letter : A → Perm I) :
    correct letter s member (minimum letter ne) := by
  intro l
  exact (content (letter := letter) ne sub l).1 (min'_mem _ (live ne _))

variable [Fintype I]

theorem minimum_limited (ne : t.Nonempty) (sub : t ⊆ s) {b : ℕ} (le : s.card < t.card+b)
    (letter : A → Perm I) : limited letter s (minimum letter ne) b := by
  classical
  intro v
  let K := minimum letter ne
  let p := (choices letter s K v).toFinset
  have eq : (↑p : Set I) = choices letter s K v := Set.coe_toFinset _
  refine ⟨p,?_,eq.ge⟩
  by_cases liveP : p.Nonempty
  · let i := p.max' liveP
    have hi : i ∈ choices letter s K v := eq.le (p.max'_mem liveP)
    obtain ⟨l,rfl,e⟩ := hi
    let u := K.walk K.start l
    have pick : u.val.min' (live ne u) = i := e
    have lower : p ⊆ product letter l • s := by
      intro j hj
      obtain ⟨r,same,answer⟩ := eq.le hj
      rw [← same,← answer]
      exact minimum_ok ne sub letter r
    have above : Disjoint p (u.val.erase i) := by
      apply disjoint_left.mpr
      intro j hj hu
      obtain ⟨diff,mem⟩ := mem_erase.mp hu
      have ji : j ≤ i := le_max' _ _ hj
      have ij : i ≤ j := pick ▸ u.val.min'_le j mem
      exact diff (le_antisymm ji ij)
    have bound := card_le_card
      (union_subset lower ((erase_subset i u.val).trans (content ne sub l).1))
    have mem : i ∈ u.val := pick ▸ u.val.min'_mem _
    rw [card_union_of_disjoint above,card_erase_of_mem mem,size] at bound
    have card : u.val.card = t.card := (content (letter := letter) ne sub l).2
    omega
  simp [not_nonempty_iff_eq_empty.mp liveP]

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
