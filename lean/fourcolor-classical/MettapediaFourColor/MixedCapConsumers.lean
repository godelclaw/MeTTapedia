import MettapediaFourColor.MixedCapNative

/-!
# Actual mixed consumers and an obstruction to the old recognizers

The exchanged two-row sphere has 88 vertices, only degrees five, six
and seven, and none of the three stated degree/rotation profiles. Its
new repair is constructive. A second consumer mixes an even wheel with
an exchanged cap. Both consume the uniform native chain and terminal field.
These exclusions concern the stated recognizers, not every occurrence
data structure or every previously known planar reduction.
-/

namespace FourColor.MixedCapConsumers

open SimpleGraph CappedAnnulus MixedCapFamily

set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

namespace Exchanged

abbrev V := MixedCapFamily.Vertex .exchanged .exchanged 1
abbrev G := MixedCapFamily.graph .exchanged .exchanged 1
abbrev rows := CappedAnnulus.rows (cap .exchanged) (cap .exchanged) 1
abbrev star := CappedAnnulus.star (cap .exchanged) (cap .exchanged) 1

theorem vertex_count : Fintype.card V = 88 := by decide +kernel
theorem degree_length (v : V) : G.degree v = (star v).length := rows.degree v

theorem degree_domain : ∀ v : V, G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7 := by
  simp_rw [degree_length]
  decide +kernel

def ofNumber (v : Fin 88) : V :=
  if first : v.val < 28 then .inl (.inl ⟨v.val,first⟩)
  else if second : v.val < 56 then .inl (.inr ⟨v.val - 28,by change _ < 28; omega⟩)
  else .inr (⟨(v.val - 56) / 16,by have := v.isLt; change _ < 2; omega⟩,
    ⟨(v.val - 56) % 16,Nat.mod_lt _ (by decide)⟩)

def neighboursFiveSix (h : V) : Prop :=
  ∀ v : V, G.Adj h v → G.degree v = 5 ∨ G.degree v = 6
def pairedLow (h : V) : Prop :=
  ∀ v : V, G.Adj h v → G.degree v = 5 →
    ∃ w : V, G.Adj h w ∧ G.degree w = 5 ∧ G.Adj v w
def matchedHub (h : V) : Prop := neighboursFiveSix h ∧ pairedLow h

def matchedCheck (h : V) : Bool :=
  (star h).all (fun v => decide ((star v).length = 5 ∨ (star v).length = 6)) &&
  (star h).all (fun v => if (star v).length = 5 then
    (star h).any (fun w => decide ((star w).length = 5 ∧ G.Adj v w)) else true)

theorem matchedCheck_exact (h : V) : matchedCheck h = true ↔ matchedHub h := by
  simp only [matchedCheck,Bool.and_eq_true]
  constructor
  · rintro ⟨degrees,paired⟩
    refine ⟨?_,?_⟩
    · intro v edge
      have read := of_decide_eq_true ((List.all_eq_true.mp degrees) v
        ((rows.adjacent _ _).mpr edge))
      simpa only [degree_length] using read
    · intro v edge low
      have read := (List.all_eq_true.mp paired) v ((rows.adjacent _ _).mpr edge)
      have len : (star v).length = 5 := (degree_length v).symm.trans low
      rw [if_pos len] at read
      obtain ⟨w,member,condition⟩ := List.any_eq_true.mp read
      have condition := of_decide_eq_true condition
      exact ⟨w,(rows.adjacent _ _).mp member,(degree_length w).trans condition.1,condition.2⟩
  · rintro ⟨degrees,paired⟩
    constructor
    · apply List.all_eq_true.mpr
      intro v member
      apply decide_eq_true
      have read := degrees v ((rows.adjacent _ _).mp member)
      simpa only [degree_length] using read
    · apply List.all_eq_true.mpr
      intro v member
      by_cases low : (star v).length = 5
      · rw [if_pos low]
        obtain ⟨w,edge,deg,adj⟩ := paired v ((rows.adjacent _ _).mp member)
          ((degree_length v).trans low)
        apply List.any_eq_true.mpr
        exact ⟨w,(rows.adjacent _ _).mpr edge,
          decide_eq_true (And.intro ((degree_length w).symm.trans deg) adj)⟩
      · simp only [if_neg low]

def eligible (i : Fin 8) : V := ofNumber (![21,24,25,26,49,52,53,54] i)

set_option maxHeartbeats 1000000 in
-- Classify all vertices against the old necessary degree and matching conditions.
theorem matched_hubs : ∀ h : V, matchedHub h ↔ ∃ i : Fin 8, h = eligible i := by
  simp_rw [← matchedCheck_exact]
  decide +kernel

theorem eligible_five : ∀ i : Fin 8, G.degree (eligible i) = 5 := by
  simp_rw [degree_length]
  decide +kernel

theorem no_even_profile (h : V) (degree : G.degree h = 6) : ¬ matchedHub h := by
  intro matched
  obtain ⟨i,rfl⟩ := (matched_hubs h).mp matched
  have := eligible_five i
  omega

theorem no_common_edge_check : ∀ i j : Fin 8,
    (star (eligible i)).all (fun a => (star a).all (fun b =>
      decide (eligible i ≠ eligible j → ¬ G.Adj (eligible i) (eligible j) →
        G.Adj (eligible j) a → G.Adj (eligible i) b → G.Adj (eligible j) b → False))) = true := by
  decide +kernel

theorem no_paired_rim_profile : ¬ ∃ h k a b : V,
    matchedHub h ∧ matchedHub k ∧ h ≠ k ∧ ¬ G.Adj h k ∧
      G.Adj h a ∧ G.Adj k a ∧ G.Adj h b ∧ G.Adj k b ∧ G.Adj a b := by
  rintro ⟨h,k,a,b,hh,hk,different,apart,ha,ka,hb,kb,ab⟩
  obtain ⟨i,rfl⟩ := (matched_hubs h).mp hh
  obtain ⟨j,rfl⟩ := (matched_hubs k).mp hk
  have amem : a ∈ star (eligible i) := (rows.adjacent _ _).mpr ha
  have bmem : b ∈ star a := (rows.adjacent _ _).mpr ab
  have checked := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp (no_common_edge_check i j)) a amem)) b bmem)
  exact checked different apart ka hb kb

theorem no_short_flanked_profile : ∀ u v : V, G.Adj u v →
    (G.degree u = 5 ∨ G.degree u = 6) → (G.degree v = 5 ∨ G.degree v = 6) →
    ¬ (G.degree (rows.next u v) = 5 ∧ G.degree (rows.prev u v) = 5) := by
  simp_rw [degree_length]
  decide +kernel

/-- All choices in this declared recognition grammar fail on the same
actual sphere. This says nothing about more general supplied occurrences. -/
theorem recognition_obstruction :
    (∀ h : V, G.degree h = 6 → ¬ matchedHub h) ∧
    (¬ ∃ h k a b : V, matchedHub h ∧ matchedHub k ∧ h ≠ k ∧ ¬ G.Adj h k ∧
      G.Adj h a ∧ G.Adj k a ∧ G.Adj h b ∧ G.Adj k b ∧ G.Adj a b) ∧
    (∀ u v : V, G.Adj u v →
      (G.degree u = 5 ∨ G.degree u = 6) → (G.degree v = 5 ∨ G.degree v = 6) →
      ¬ (G.degree (rows.next u v) = 5 ∧ G.degree (rows.prev u v) = 5)) :=
  ⟨no_even_profile,no_paired_rim_profile,no_short_flanked_profile⟩

theorem coloured : Nonempty (G.Coloring Color) := by
  obtain ⟨full,_⟩ := supplied_constructive_chain .exchanged .exchanged 1
    (by decide +kernel) (by decide +kernel)
  exact ⟨full⟩

theorem chain_sizes : Fintype.card V = 88 ∧
    Fintype.card (MixedCapFamily.Vertex .collapsed .exchanged 1) = 69 ∧
    Fintype.card (MixedCapFamily.Vertex .collapsed .collapsed 1) = 50 := by decide +kernel

end Exchanged

namespace WheelExchanged

theorem coloured : Nonempty ((MixedCapFamily.graph .wheel .exchanged 0).Coloring Color) := by
  obtain ⟨full,_⟩ := supplied_constructive_chain .wheel .exchanged 0
    (by decide +kernel) (by decide +kernel)
  exact ⟨full⟩

theorem chain_sizes : Fintype.card (MixedCapFamily.Vertex .wheel .exchanged 0) = 69 ∧
    Fintype.card (MixedCapFamily.Vertex .collapsed .exchanged 0) = 53 ∧
    Fintype.card (MixedCapFamily.Vertex .collapsed .collapsed 0) = 34 := by decide +kernel

theorem simple_darts_removed :
    Nat.card (MixedCapFamily.graph .wheel .exchanged 0).Dart =
      Nat.card (MixedCapFamily.graph .collapsed .collapsed 0).Dart + 210 := by
  rw [MixedCapFamily.left_dart_decrease,MixedCapFamily.right_dart_decrease]
  simp [dartLoss,cap,CoupledCapTemplates.exchanged,
    CoupledCapTemplates.exchangedRaw,EvenWheelCapTemplate.certified,EvenWheelCapTemplate.raw]

end WheelExchanged
end FourColor.MixedCapConsumers
