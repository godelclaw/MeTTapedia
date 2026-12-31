import MettapediaFourColor.StraightSoleSpacing

/-!
# Euler's remainder after the private heptagon contacts

Each occupied seven receives one pentagon. The remaining pentagons
pay exactly for the unused sevens and the whole defect above seven,
with a surplus of twelve.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {r : Fin 7 → W}

def Own (G : SimpleGraph W) [G.LocallyFinite] (p v : W) :=
  station G p = soleFive ∧ G.Adj p v ∧ G.degree v = 7

def Paired (G : SimpleGraph W) [G.LocallyFinite] (p : W) := ∃ v, Own G p v

def Used (G : SimpleGraph W) [G.LocallyFinite] (v : W) := ∃ p, Own G p v

def remainder (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter (fun p => ¬ Paired G p)

def charge (G : SimpleGraph W) [G.LocallyFinite] (x : W) : ℕ :=
  if Used G x then 0 else G.degree x - 6

def total (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ x ∈ LargeFaces G, charge G x

omit [Fintype W] in
theorem own_unique {p a b : W} (s : Own G p a) (t : Own G p b) : a = b := by
  by_contra ne
  exact (sole_iff.mp s.1).2.2 ⟨a,b,ne,s.2.1,s.2.2.ge,t.2.1,t.2.2.ge⟩

omit [Fintype W] in
theorem used_degree (u : Used G v) : G.degree v = 7 := by
  obtain ⟨_,_,_,d⟩ := u
  exact d

theorem matching (one : Unique G) :
    ((Fives G).filter (Paired G)).card = ((LargeFaces G).filter (Used G)).card := by
  let T := (Fives G).filter (Paired G)
  have pick (p) (hp : p ∈ T) : Paired G p := (Finset.mem_filter.mp hp).2
  refine Finset.card_bij (fun p hp => (pick p hp).choose) ?_ ?_ ?_
  · intro p hp
    have e := (pick p hp).choose_spec
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.2.2.ge⟩,p,e⟩
  · intro p hp q hq eq
    have a := (pick p hp).choose_spec
    have b := (pick q hq).choose_spec
    change (pick p hp).choose = (pick q hq).choose at eq
    rw [eq] at a
    exact one b.2.2 a.2.1.symm b.2.1.symm a.1 b.1
  intro v hv
  obtain ⟨p,h⟩ := (Finset.mem_filter.mp hv).2
  have hp : p ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sole_iff.mp h.1).1⟩,v,h⟩
  exact ⟨p,hp,own_unique (pick p hp).choose_spec h⟩

theorem split :
    (Directions G).card =
      6 * (LargeFaces G).card + ((LargeFaces G).filter (Used G)).card + total G := by
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  have base : 6 * (LargeFaces G).card = ∑ _v ∈ LargeFaces G, (6 : ℕ) := by
    simp [Nat.mul_comm]
  rw [dirs,base,Finset.card_filter, total, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have h : 7 ≤ G.degree x := (Finset.mem_filter.mp hx).2
  by_cases u : Used G x
  · simp [charge,u,used_degree u]
  simp [charge,u]
  omega

theorem remainder_eq (one : Unique G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    (remainder G).card = 12 + total G := by
  have a := Finset.card_filter_add_card_filter_not (s := Fives G) (Paired G)
  rw [matching one] at a
  rw [split] at euler
  change _ + (remainder G).card = _ at a
  omega

/-- This classification uses the actual high neighbours. -/
theorem mem_remainder {p : W} :
    p ∈ remainder G ↔ G.degree p = 5 ∧
      (¬Touch G p ∨ JointAt G p ∨ ∃ v, G.Adj p v ∧ 8 ≤ G.degree v) := by
  simp only [remainder,Fives,Finset.mem_filter,Finset.mem_univ,true_and]
  refine and_congr_right fun five => ?_
  constructor
  · intro n
    by_cases contact : Touch G p
    · by_cases two : JointAt G p
      · exact .inr (.inl two)
      have s := sole_iff.mpr ⟨five,contact,two⟩
      obtain ⟨v,e,h⟩ := contact
      have ne : G.degree v ≠ 7 := fun seven => n ⟨v,s,e,seven⟩
      exact .inr (.inr ⟨v,e,by omega⟩)
    exact .inl contact
  rintro h ⟨v,s,e,d⟩
  obtain ⟨_,contact,no⟩ := sole_iff.mp s
  rcases h with t|u|⟨a,j,high⟩
  · exact t contact
  · exact no u
  by_cases eq : v = a
  · subst a
    omega
  exact no ⟨v,a,eq,e,d.ge,j,by omega⟩

omit [Fintype W] in
theorem full_charge (e : 8 ≤ G.degree v) : charge G v = G.degree v - 6 := by
  have n : ¬ Used G v := fun h => by have := used_degree h; omega
  simp [charge,n]

theorem unused (safe : Guards R) (seven : G.degree v = 7) (alone : ¬Touch G v) :
    charge G v = 1 := by
  have n : ¬ Used G v := by
    rintro ⟨p,s,e,_⟩
    exact safe.bad v seven.ge alone (single_seven seven alone e.symm (sole_iff.mp s).1)
  simp [charge,n,seven]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
