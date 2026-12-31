import MettapediaFourColor.LocalPortRegionExchange
import MettapediaFourColor.LocalPortPhaseParity

/-!
# Counting only the ends of common matching edges
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

/-- The two owners choose the same edge at this site. -/
def mark (F H : SimpleGraph V) (x : V) := ∃ y, F.Adj x y ∧ H.Adj x y

theorem swap (m : Local.Full G F) (n : Local.Full G H) (h : Whole F H S) :
    Local.Full G (sew S H F) ∧ Local.Full G (sew S F H) ∧
      mark (sew S H F) (sew S F H) = mark F H := by
  have eq : (read H : Mask G S) = read F := h.empty
  refine ⟨Region.Cut.join (covers n) (covers m) eq,
    Region.Cut.join (covers m) (covers n) eq.symm, ?_⟩
  ext i
  simp only [mark, sew]
  exact exists_congr fun j => by tauto

variable [Fintype V]

/-- Every unmarked vertex has a partner in its own circuit.
This identity also holds for a union of circuits. -/
theorem erase_pairs (n : Local.Full G H)
    (closed : ∀ i j, S i → (G \ F).Adj i j → S j) :
    Local.weight S = Local.weight (fun i => S i ∧ mark F H i) := by
  let T := fun i => S i ∧ ¬mark F H i
  have zero : Local.weight T = 0 := by
    apply weight_pair n.toPairingChange
    rintro i ⟨si,un⟩
    obtain ⟨j,e⟩ := n.hit i
    have d : ¬ F.Adj i j := fun r => un ⟨j,r,e⟩
    refine ⟨j,e,closed _ _ si ⟨n.sub e,d⟩,?_⟩
    rintro ⟨k,matchF,matchH⟩
    obtain rfl := n.unique matchH e.symm
    exact d matchF.symm
  rw [← zero_add (Local.weight (fun i => S i ∧ mark F H i)),← zero]
  simp only [Local.weight, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : S i <;> by_cases b : mark F H i <;> simp [T,a,b]

/-- The entire interface is a parity on each class of reachable marks. -/
def Pass (G M F H : SimpleGraph V) :=
  ∀ v, mark F H v → Local.weight (fun i => (G \ M).Reachable v i ∧ mark F H i) = 0

theorem parity (S : V → Prop) [DecidablePred S] :
    Even (Finset.univ.filter S).card ↔ Local.weight S = 0 := by
  have two (n : ℕ) : Even n ↔ n • (1 : F2) = 0 := by
    rcases Nat.even_or_odd n with e|e
    · obtain ⟨k,rfl⟩ := e
      simp
    refine iff_of_false (Nat.not_even_iff_odd.mpr e) ?_
    obtain ⟨k,rfl⟩ := e
    simp [two_mul]
  rw [two, Local.weight, Finset.sum_const]
  have eq : (@Finset.filter V S ‹DecidablePred S› Finset.univ) =
      @Finset.filter V S (fun _ => Classical.propDecidable _) Finset.univ := by
    ext v
    simp
  rw [eq]

variable [DecidableRel G.Adj]

theorem complete_iff (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H) :
    Ready G F ↔ Pass G F F H := by
  rw [even_complement g m (a := (1,0)) (b := (0,1))
    (by decide) (by decide) (by decide), balance_order (by decide)]
  have rem (v) : Local.weight ((G \ F).Reachable v) =
      Local.weight (fun i => (G \ F).Reachable v i ∧ mark F H i) :=
    erase_pairs n (fun _ _ r e => r.trans e.reachable)
  simp_rw [parity]
  constructor
  · intro even v _
    rw [← rem]
    exact even v
  intro test v
  rw [rem]
  by_cases seen : ∃ i, (G \ F).Reachable v i ∧ mark F H i
  · obtain ⟨i,r,hit⟩ := seen
    have eq : (G \ F).Reachable v = (G \ F).Reachable i := funext fun _ =>
      propext ⟨fun p => r.symm.trans p,fun p => r.trans p⟩
    rw [eq]
    exact test i hit
  push Not at seen
  have empty (i) : ¬ ((G \ F).Reachable v i ∧ mark F H i) :=
    fun p => seen i p.1 p.2
  simp [Local.weight, empty]

theorem switch_iff (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (h : Whole F H S) :
    Ready G (sew S H F) ↔ Pass G (sew S H F) F H := by
  obtain ⟨u,v,z⟩ := swap m n h
  rw [complete_iff g u v]
  unfold Pass
  rw [z]

theorem switch (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (h : Whole F H S) (p : Pass G (sew S H F) F H) : TaitColorable G := by
  obtain ⟨a,_,b,d⟩ := (switch_iff g m n h).mpr p
  exact duet_finish g a b d

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
