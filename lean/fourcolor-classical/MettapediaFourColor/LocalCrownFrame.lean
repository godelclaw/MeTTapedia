import MettapediaFourColor.LocalCrown

/-!
# Independent choices on joined sheets

A frame specifies an involution (fixed points are free), and signs.
Changes to the signs must leave the six exposed ports pinned. There
are no matching edges between sheets. Thus arbitrary choices of valid
frames assemble to an actual state with additive rank.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

structure Frame where
  mate : X → X
  sign : X → F2

def localEdge (x y : X) := near x y ∧ ¬across x y ∧ ¬across y x
instance (x y : X) : Decidable (localEdge x y) := by unfold localEdge; infer_instance

def exposed (x : X) : Prop := x ∈ ([0,2,7,8,15,23] : List X)
instance (x : X) : Decidable (exposed x) := by unfold exposed; infer_instance

def Valid (a : Frame) :=
  ∀ x, a.mate (a.mate x) = x ∧
    (a.mate x ≠ x → localEdge x (a.mate x)) ∧
    (exposed x → a.sign x = bit 216749620878 x) ∧
    ∀ j, a.sign x = a.sign (port x j) → a.mate x = port x j

instance (a : Frame) : Decidable (Valid a) := by unfold Valid; infer_instance

def cost (a : Frame) := (Finset.univ.filter fun x => a.mate x = x).card

/-- Two decimal digits per vertex, with vertex zero at the right. -/
def row (m w : ℕ) : Frame :=
  ⟨fun x => ⟨(m / 100^x.val % 100) % 38,Nat.mod_lt _ (by decide)⟩,bit w⟩

abbrev Tile := {a : Frame // Valid a}

theorem seen (x y : X) (h : near x y) : ∃ j, port x j = y := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem seam : ∀ x y, across x y ∨ across y x →
    exposed x ∧ exposed y ∧ bit 216749620878 x ≠ bit 216749620878 y := by decide +kernel

variable {I : Type} (σ : Equiv.Perm I)

theorem local_adj {x y : X} (i : I) (h : localEdge x y) : (graph σ).Adj (i,x) (i,y) :=
  ⟨h.1,by change jump σ x y i = i; simp [jump,h.2.1,h.2.2]⟩

def chosen (A : I → Tile) : SimpleGraph (I × X) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2 ∧ (A u.1).val.mate u.2 = v.2
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,n,e⟩
    exact ⟨rfl,Ne.symm n,by dsimp only at *; rw [← e]; exact ((A i).property x).1⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

def select (A : I → Tile) : Actual (graph σ) :=
  ⟨(chosen A,fun z => (A z.1).val.sign z.2),by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,n,e⟩
      change (A i).val.mate x = y at e
      subst y
      exact local_adj σ i (((A i).property x).2.1 (Ne.symm n))
    · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨rfl,_,a⟩ ⟨rfl,_,b⟩
      exact Prod.ext rfl (a.symm.trans b)
    · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,u⟩ m d
      change jump σ x y i = j at u
      change (A i).val.sign x = (A j).val.sign y at d
      by_cases a : across x y ∨ across y x
      · obtain ⟨p,q,z⟩ := seam _ _ a
        exact z ((((A i).property x).2.2.1 p).symm.trans (d.trans
          (((A j).property y).2.2.1 q)))
      obtain ⟨l,r⟩ := not_or.mp a
      simp only [jump,l,r,↓reduceIte,Equiv.refl_apply] at u
      subst j
      have diff : x ≠ y := by rintro rfl; exact no_loop x h
      obtain ⟨t,rfl⟩ := seen x y h
      exact m ⟨rfl,diff,
        ((A i).property x).2.2.2 t d⟩⟩

theorem free_tile (A : I → Tile) (i : I) (x : X) :
    Free (chosen A) (i,x) ↔ (A i).val.mate x = x := by
  constructor
  · intro h
    by_contra n
    exact h (i,(A i).val.mate x) ⟨rfl,Ne.symm n,rfl⟩
  exact fun h _ a => a.2.1 (h.symm.trans a.2.2)

theorem additive [Fintype I] (A : I → Tile) :
    value (select σ A) = ∑ i, cost (A i).val := by
  classical
  change rank (chosen A) = _
  unfold rank cost
  simp only [Finset.card_filter,Fintype.sum_prod_type,free_tile]

end FourColor.Augment.Local.Crown
