import MettapediaFourColor.LocalPortSidePrune

/-!
# Triangles near a distinguished set

Each triangle either has all three corners outside the marked
neighbourhood or has just one. Call a sole outside corner a tip.
In the graph of outside corners, forbid a walk of length one or
three between distinct tips. Then the tips do not touch and at
most one corner of each untouched triangle touches a tip.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
open SimpleGraph Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] {H : SimpleGraph U}
  {x y z : U}

variable {B : U → Prop} {s : Tile H}

def outside (B : U → Prop) (s : Tile H) := s.val.filter (fun x => ¬ B x)

def Tip (H : SimpleGraph U) (B : U → Prop) (x : U) :=
  ∃ s : Tile H, outside B s = {x}

structure Spacing (H : SimpleGraph U) (B : U → Prop) : Prop where
  shape : ∀ s : Tile H, outside B s = s.val ∨ ∃ x, outside B s = {x}
  apart : ∀ ⦃x y⦄, Tip H B x → Tip H B y → ¬H.Adj x y
  far : ∀ ⦃x y z w⦄, Tip H B x → Tip H B w → ¬ B y → ¬ B z →
    H.Adj x y → H.Adj y z → H.Adj z w → x = w

def near (H : SimpleGraph U) (B : U → Prop) (x : U) := ∃ y, Tip H B y ∧ H.Adj x y

def keep (B : U → Prop) (s : Tile H) := (outside B s).filter (fun x => ¬near H B x)

omit [Fintype U] in
theorem keep_fit : Fits (H := H) (keep B) :=
  fun _ => (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

omit [Fintype U] in
theorem tip_kept (spc : Spacing H B) (single : outside B s = {x}) : x ∈ keep B s :=
  mem_filter.mpr ⟨single.symm ▸ mem_singleton_self x,
    fun ⟨_,tip,e⟩ => spc.apart ⟨s,single⟩ tip e⟩

theorem away (sp : Sparse H) (spc : Spacing H B) (all : outside B s = s.val)
    (hx : x ∈ s.val) (hy : y ∈ s.val) (nx : near H B x) (ny : near H B y) : x = y := by
  obtain ⟨i,hi,xi⟩ := nx
  obtain ⟨j,hj,yj⟩ := ny
  by_contra ne
  have off (v) (hv : v ∈ s.val) : ¬B v :=
    (mem_filter.mp (show v ∈ outside B s by rwa [all])).2
  have xy := s.property.isClique hx hy ne
  have same := spc.far hi hj (off _ hx) (off _ hy) xi.symm xy yj
  subst j
  have ins := along sp hx hy ne xi yj
  obtain ⟨t,ht⟩ := hi
  have mem : i ∈ t.val := (mem_filter.mp (show i ∈ outside B t by rw [ht]; simp)).1
  obtain rfl := same_tile sp ins mem
  rw [all] at ht
  have size := s.property.card_eq
  rw [ht,card_singleton] at size
  contradiction

theorem wide (sp : Sparse H) (spc : Spacing H B) (all : outside B s = s.val) :
    2 ≤ (keep B s).card := by
  classical
  by_cases ex : ∃ i ∈ s.val, near H B i
  · obtain ⟨i,hi,h⟩ := ex
    rw [← (corner hi).1]
    apply card_le_card
    intro j hj
    have hm := mem_erase.mp hj
    refine mem_filter.mpr ⟨by rw [all]; exact hm.2,?_⟩
    exact fun k => hm.1 (away sp spc all hm.2 hi k h)
  have eq : keep B s = s.val := by
    rw [keep,all,filter_eq_self]
    exact fun i hi k => ex ⟨i,hi,k⟩
  rw [eq,s.property.card_eq]; decide

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
