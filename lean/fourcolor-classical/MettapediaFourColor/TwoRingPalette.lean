import MettapediaFourColor.FiveSixCoverage
import Mettapedia.Cybernetics.DistinctionCalculus.PartitionedBoundary

/-!
# Disjoint pairs on two concentric rings

A separator permits the first pair to be reused beyond the second ring.
Every two-colouring on that exterior extends, preserving its actual values
under the fixed inclusion into four colours. The centre uses the other pair.
-/
namespace FourColor.TwoRingPalette
open SimpleGraph

noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def outside (h : V) (a b : I → V) : Finset V :=
  Finset.univ \ insert h (Finset.univ.image a ∪ Finset.univ.image b)

theorem mem_outside {h x : V} {a b : I → V} :
    x ∈ outside h a b ↔ x ≠ h ∧ (∀ i, a i ≠ x) ∧ (∀ i, b i ≠ x) := by
  simp [outside]

theorem count {h : V} {a b : I → V} (first : Function.Injective a)
    (second : Function.Injective b) (away : ∀ i, a i ≠ h) (far : ∀ i, b i ≠ h)
    (separate : ∀ i j, b i ≠ a j) :
    (outside h a b).card = Fintype.card V - (2 * Fintype.card I + 1) := by
  have disjoint : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro x left right
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp left
    obtain ⟨j,_,same⟩ := Finset.mem_image.mp right
    exact separate j i same
  have fresh : h ∉ Finset.univ.image a ∪ Finset.univ.image b := by simp [away,far]
  rw [outside,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_insert_of_notMem fresh,Finset.card_union_of_disjoint disjoint,
    Finset.card_image_of_injective _ first,Finset.card_image_of_injective _ second,
    Finset.card_univ,Finset.card_univ,two_mul]

abbrev Palette := Fin 2 ⊕ Fin 2
def encode : Palette ≃ Fin 4 := finSumFinEquiv

open Mettapedia.Cybernetics.DistinctionCalculus

def site (h : V) (b : I → V) : Option I → V
  | none => h
  | some i => b i

def contacts (G : SimpleGraph V) (h : V) (a b : I → V)
    (i : Option I) : Set ↥(outside h a b) := {v | G.Adj (site h b i) v.val}

/-- Every contact uses the same assignment q on the second ring and hub. -/
def rightPair (G : SimpleGraph V) (h : V) (b : I → V) (u : Option I → Palette) : Prop :=
  ∃ q : Option I → Fin 2, (∀ i, u i = .inr (q i)) ∧
    ∀ i j, G.Adj (site h b i) (site h b j) → q i ≠ q j

/-- After fixing a proper exterior, the sets of colours observed at each
site suffice for this extension rule. The exterior itself can use all four. -/
theorem extend_profile (G : SimpleGraph V) (h : V) (a b : I → V) (p : I → Fin 2)
    (inner : ∀ i j, G.Adj (a i) (a j) → p i ≠ p j)
    (barrier : ∀ i x, x ∈ outside h a b → ¬ G.Adj (a i) x)
    (tail : (G.induce (outside h a b : Set V)).Coloring Palette)
    (profile : PartitionedBoundary.Complete (rightPair G h b)
      (PartitionedBoundary.observe (contacts G h a b) (fun _ => ()) tail)) :
    ∃ c : G.Coloring (Fin 4), ∀ v : ↥(outside h a b), c v.val = encode (tail v) := by
  classical
  obtain ⟨u,⟨q,values,proper⟩,avoid⟩ :=
    (PartitionedBoundary.complete_observe _ _ _ _).mp profile
  have safe (i) (v : ↥(outside h a b)) (e : G.Adj (site h b i) v.val) :
      Sum.inr (q i) ≠ tail v := (values i) ▸ avoid i v e
  let T := outside h a b
  let fits (x : V) (z : Palette) : Prop :=
    (∃ i, a i = x ∧ z = .inl (p i)) ∨
    (∃ j, site h b j = x ∧ z = .inr (q j)) ∨ ∃ v : ↥T, v.val = x ∧ z = tail v
  have total (x : V) : ∃ z, fits x z := by
    by_cases hub : x = h
    · exact ⟨_,Or.inr (Or.inl ⟨none,hub.symm,rfl⟩)⟩
    by_cases first : ∃ i, a i = x
    · obtain ⟨i,eq⟩ := first
      exact ⟨_,Or.inl ⟨i,eq,rfl⟩⟩
    by_cases second : ∃ j, b j = x
    · obtain ⟨j,eq⟩ := second
      exact ⟨_,Or.inr (Or.inl ⟨some j,eq,rfl⟩)⟩
    have mem : x ∈ T := mem_outside.mpr ⟨hub,not_exists.mp first,not_exists.mp second⟩
    exact ⟨_,Or.inr (Or.inr ⟨⟨x,mem⟩,rfl,rfl⟩)⟩
  choose c fitsC using total
  have valid {x y : V} (e : G.Adj x y) : c x ≠ c y := by
    have X := fitsC x
    have Y := fitsC y
    intro same
    rw [same] at X
    generalize c y = z at X Y
    rcases X with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ <;>
      rcases Y with ⟨j,rfl,k⟩ | ⟨j,rfl,k⟩ | ⟨w,rfl,k⟩ <;> try contradiction
    · exact inner i j e (Sum.inl.inj k)
    · exact barrier i _ w.property e
    · exact proper i j e (Sum.inr.inj k)
    · exact safe i w e k
    · exact barrier j _ v.property e.symm
    · exact safe j v e.symm k.symm
    · exact tail.valid (show (G.induce (T : Set V)).Adj v w from e) k
  refine ⟨.mk (fun x => encode (c x)) (fun e => encode.injective.ne (valid e)),?_⟩
  intro v
  apply congrArg encode
  have ⟨hub,first,second⟩ := mem_outside.mp v.property
  rcases fitsC v.val with ⟨i,e,_⟩ | ⟨i,e,_⟩ | ⟨w,e,same⟩
  · exact (first i e).elim
  · cases i with
    | none => exact (hub e.symm).elim
    | some j => exact (second j e).elim
  · exact same.trans (congrArg (fun x : ↥T => tail x) (Subtype.ext e))

/-- A bipartite exterior can reuse the inner pair. The other pair is
then free at every observed outer contact, including the hub. -/
theorem extend (G : SimpleGraph V) (h : V) (a b : I → V) (p : I → Fin 2)
    (inner : ∀ i j, G.Adj (a i) (a j) → p i ≠ p j)
    (outer : ∀ i j, G.Adj (b i) (b j) → p i ≠ p j)
    (gap : ∀ j, ¬ G.Adj h (b j))
    (barrier : ∀ i x, x ∈ outside h a b → ¬ G.Adj (a i) x)
    (tail : (G.induce (outside h a b : Set V)).Coloring (Fin 2)) :
    ∃ c : G.Coloring (Fin 4), ∀ v : ↥(outside h a b), c v.val = encode (.inl (tail v)) := by
  let q : Option I → Fin 2 := fun i => Option.elim i 0 p
  let left : (G.induce (outside h a b : Set V)).Coloring Palette :=
    .mk (fun v => .inl (tail v)) (fun e eq => tail.valid e (Sum.inl.inj eq))
  refine extend_profile G h a b p inner barrier left
    ⟨fun i => .inr (q i),⟨q,fun _ => rfl,?_⟩,?_⟩
  · rintro (_|i) (_|j) e
    · exact (e.ne rfl).elim
    · exact (gap j e).elim
    · exact (gap i e.symm).elim
    · exact outer i j e
  · rintro i _ _ ⟨v,_,_,rfl⟩
    exact fun eq => nomatch eq

end
end FourColor.TwoRingPalette
