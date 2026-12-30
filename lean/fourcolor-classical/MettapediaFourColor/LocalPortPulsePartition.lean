import MettapediaFourColor.LocalPortPulseArrows

/-!
# The three visible components exhaust the possible vertex surplus
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Pulse
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e f : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {X : W → Prop} {C : Set W} {E : Finset G.Dart}

variable [Fintype W]

def size (C : Set W) := (vertices (· ∈ C)).card
def sides (E : Finset G.Dart) (C : Set W) := (inside E (· ∈ C)).card

theorem partition_size (G : SimpleGraph W) (X : W → Prop) :
    ∑ C ∈ pieces G X, size C = (vertices X).card := by
  have maps (i) (hi : i ∈ vertices X) := present G (Finset.mem_filter.mp hi).2
  rw [Finset.card_eq_sum_ones,← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [size,Finset.card_eq_sum_ones]
  suffices vertices (· ∈ C) = (vertices X).filter (fun i => piece G X i = C) by rw [this]
  ext i
  simp only [vertices,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro j
    exact locate ‹C ∈ pieces G X› j
  rintro ⟨hi,rfl⟩
  exact self G hi

theorem partition_sides (o : Orient G (· ≠ x) E) (off : ¬ X x) :
    ∑ C ∈ pieces G X, sides E C = (inside E X).card := by
  have maps (d) (hd : d ∈ inside E X) :=
    present G ((part o off).ends d hd).1
  rw [Finset.card_eq_sum_ones,← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun C hc => ?_
  rw [sides,Finset.card_eq_sum_ones]
  suffices inside E (· ∈ C) =
      (inside E X).filter (fun d => piece G X d.fst = C) by rw [this]
  ext d
  simp only [inside,Finset.mem_filter]
  constructor
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨⟨h,(locate hc h₁).1,(locate hc h₂).1⟩,(locate hc h₁).2⟩
  rintro ⟨⟨h,h₁,h₂⟩,rfl⟩
  exact ⟨h,self G h₁,(member h₁).mpr ⟨h₂,(same d.adj h₁ h₂).symm⟩⟩

theorem one_piece (c : C ∈ pieces G X) :
    pieces G (· ∈ C) = {C} := by
  have loc {i} (h : i ∈ C) : piece G (· ∈ C) i = C := by
    ext j
    refine ⟨fun v => v.1,fun v => ⟨v,fun b k => ?_⟩⟩
    let u := fun l => if l ∈ C then b l else 0
    have steady : Steady G X u := by
      intro r s rs hr hs
      have e : r ∈ C ↔ s ∈ C := by
        have g := same rs hr hs
        exact ⟨fun m => ((g.symm.trans (locate c m).2) ▸ self G hs),
          fun m => ((g.trans (locate c m).2) ▸ self G hr)⟩
      by_cases l : r ∈ C
      · simp only [u,ite_eq_left l,ite_eq_left (e.mp l),k rs l (e.mp l)]
      simp [u,l,mt e.mpr l]
    have w : j ∈ piece G X i := by rw [(locate c h).2]; exact v
    simpa [u,h,v] using w.2 u steady
  ext D
  rw [instance_of, Finset.mem_singleton]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact loc h
  rintro rfl
  obtain ⟨i,h,rfl⟩ := instance_of.mp c
  exact ⟨i,self G h,loc (self G h)⟩

theorem per_component [G.LocallyFinite] {R : Data G}
    (l : Law G R x z S) (o : Orient G (· ≠ x) E)
    (off : ¬ X x) (s : Sparse G X) (c : C ∈ pieces G X) :
    size C ≤ sides E C + 1 := by
  have stop : x ∉ C := fun v => off (locate c v).1
  have sp : Sparse G (· ∈ C) := fun _ _ _ a b d i j k =>
    s a b d (locate c i).1 (locate c j).1 (locate c k).1
  have cut : Split x (· ∈ C) (fun i => i ≠ x ∧ i ∉ C) :=
    ⟨stop,fun h => h.1 rfl,fun _ h k => k.2 h,fun _ a b => ⟨a,b⟩⟩
  have k := cycles (part o stop) l.geo l.con cut sp
  rw [one_piece c, Finset.card_singleton] at k
  exact (Nat.le_add_right _ _).trans k


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
