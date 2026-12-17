import MettapediaFourColor.LocalOpt

/-!
# The cost of changing compulsory edges

The common loose vertices carry a single maximum matching that can
be retained under either set of signs. Count separately how many
edges are lost before switching and regained by rematching afterwards.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p q : V → F2}

def shared (G : SimpleGraph V) (p q : V → F2) := loose G p ∩ loose G q

def loss (G : SimpleGraph V) (p q : V → F2) :=
  capacity G (loose G p) - capacity G (shared G p q)

def released (G : SimpleGraph V) (p q : V → F2) :=
  size (req G p \ req G q)

theorem loss_eq (G : SimpleGraph V) (p q : V → F2) :
    capacity G (shared G p q) + loss G p q = capacity G (loose G p) :=
  Nat.add_sub_of_le (mono Finset.inter_subset_left)

/-- The price is attained by one actual matching. Each endpoint has
its own admissible signs and uses exactly the same optional edges. -/
theorem retained (s : Good G p) (t : Good G q) :
    ∃ B, Inside G (shared G p q) B ∧
      State G (req G p ⊔ B) p ∧ State G (req G q ⊔ B) q ∧
      rank (req G p ⊔ B) = deficit G p + 2 * loss G p q ∧
      rank (req G q ⊔ B) = deficit G q + 2 * loss G q p := by
  let B := optimum G (shared G p q)
  have a : Inside G (shared G p q) B := inside _ _
  have one {r u : V → F2} (h : Good G r)
      (e : shared G r u = shared G p q) :
      State G (req G r ⊔ B) r ∧ rank (req G r ⊔ B) = deficit G r + 2 * loss G r u := by
    have d : Inside G (shared G r u) B := e.symm ▸ a
    have f : Inside G (loose G r) B := ⟨d.1,fun _ _ m => (Finset.mem_inter.mp (d.2 m)).1⟩
    have g := add h f
    have c := count (G := G) (M := req G r ⊔ B) ⟨g.sub,g.unique⟩
    rw [sum f] at c
    have b := count h
    change (loose G r).card + _ = _ at b
    have := formula h
    have k := loss_eq G r u
    rw [e] at k
    change size B + _ = _ at k
    exact ⟨g,by omega⟩
  have x := one (u := q) s rfl
  have y := one (u := p) t (Finset.inter_comm _ _)
  exact ⟨_,a,x.1,y.1,x.2,y.2⟩

theorem zero_price (s : Good G p) (q : V → F2) :
    loss G p q = 0 ↔
      ∃ M, State G M p ∧ rank M = deficit G p ∧
        ∀ x ∈ loose G p \ loose G q, Free M x := by
  rw [jointly_free s _ Finset.sdiff_subset]
  have e : loose G p \ (loose G p \ loose G q) = shared G p q := by
    ext x
    simp [shared]
  rw [e]
  have := loss_eq G p q
  omega

theorem delta (M N : SimpleGraph V) :
    size M + size (N \ M) = size N + size (M \ N) := by
  have e (A B : SimpleGraph V) : size (A \ B) = (A.edgeFinset \ B.edgeFinset).card := by
    unfold size
    congr 1
    ext ⟨x,y⟩
    simp
  rw [e,e]
  have a := Finset.card_sdiff_add_card_inter M.edgeFinset N.edgeFinset
  have b := Finset.card_sdiff_add_card_inter N.edgeFinset M.edgeFinset
  rw [Finset.inter_comm] at b
  unfold size
  omega

/-- Two units of deficiency for each edge. Read right to left to see
the old deficit plus losses equal the new deficit plus gains. -/
theorem accounting (s : Good G p) (t : Good G q) :
    deficit G q + 2 * (released G q p + loss G q p) =
      deficit G p + 2 * (released G p q + loss G p q) := by
  have i := loss_eq G p q
  have j := loss_eq G q p
  rw [show shared G q p = shared G p q from Finset.inter_comm _ _] at j
  have a := formula s
  have b := formula t
  have c := count s
  have d := count t
  change (loose G p).card + _ = _ at c
  change (loose G q).card + _ = _ at d
  have e := delta (req G p) (req G q)
  unfold released
  omega

theorem improves (s : Good G p) (t : Good G q) :
    deficit G q < deficit G p ↔
      released G p q + loss G p q < released G q p + loss G q p := by
  have := accounting s t
  omega

theorem apply_gain (s : State G M p) (t : Good G q)
    (gain : released G p q + loss G p q < released G q p + loss G q p) :
    ∃ N, State G N q ∧ Compatible G M N p ∧ rank N < rank M := by
  have n := best_legal t
  exact ⟨_,n,(exact_repair s ⟨n.sub,n.unique⟩).mpr ⟨_,n⟩,
    ((improves (good s) t).mpr gain).trans_le (minimum s)⟩

end
end FourColor.Augment.Local
