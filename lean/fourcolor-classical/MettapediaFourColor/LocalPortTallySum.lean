import MettapediaFourColor.LocalPortTallyCounts

/-!
# Totals for all four colours on a punctured sphere
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]


theorem totals (n : Names a b c d) (x : W) (p : W → Ink) :
    width x p a + width x p b + width x p c + width x p d + 1 = Fintype.card W := by
  let t (i : W) := if i = x then 1 else 0
  rw [← Finset.card_univ (α := W)]
  have u : ∑ i, t i = 1 := by simp [t]
  unfold width vertices
  rw [← u]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases f : i = x
  · simp [f,tone,t]
  rcases n.cover (p i) with e|e|e|e <;>
    simp [f,e,tone,t,n.ab,n.ac,n.ad,n.bc,n.bd,n.cd,
      n.ab.symm,n.ac.symm,n.ad.symm,n.bc.symm,n.bd.symm,n.cd.symm]

theorem outgoing (n : Names a b c d) (ok : Vertex.Proper (holeAt G x) p) :
    weight G x p a = edges G x p a b + edges G x p a c + edges G x p a d := by
  unfold weight edges net
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : tone x p a i.fst
  · by_cases s : i.snd = x
    · simp [s,tone]
    have w := ok ⟨h.1,s,i.adj⟩
    rcases n.cover (p i.snd) with e|e|e|e
    · exact (w (h.2.trans e.symm)).elim
    all_goals
      simp only [h,true_and,ite_eq_left s]
      simp [tone,s,e,n.bc,n.bd,n.cd,n.bc.symm,n.bd.symm,n.cd.symm]
  simp [h]

theorem darts (n : Names a b c d) (G : SimpleGraph W) [G.LocallyFinite]
    (x : W) (p : W → Ink) :
    weight G x p a + weight G x p b + weight G x p c + weight G x p d + 2 * G.degree x =
    Nat.card G.Dart := by
  let head (u : G.Dart) := if u.fst = x then 1 else 0
  let rev : Equiv.Perm G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  have one : ∑ i, head i = G.degree x := by
    simpa only [Finset.card_eq_sum_ones,Finset.sum_filter,head] using
      (G.dart_fst_fiber_card_eq_degree x).trans (SimpleGraph.degree_instance_independent x _ _).symm
  have two : ∑ i, head (rev i) = G.degree x := (Equiv.sum_comp rev head).trans one
  rw [two_mul,← one,show ∑ i, head i + ∑ i, head i =
    ∑ i, head i + ∑ i, head (rev i) by rw [one,two],Nat.card_eq_fintype_card,
    ← Finset.card_univ (α := G.Dart)]
  unfold weight
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have aux : head (rev i) = if i.snd = x then 1 else 0 := rfl
  rw [aux]
  by_cases f : i.fst = x
  · have s : i.snd ≠ x := fun e => i.adj.ne (f.trans e.symm)
    simp [tone,f,s,head]
  by_cases s : i.snd = x
  · simp [f,s,head]
  rcases n.cover (p i.fst) with e|e|e|e <;>
    simp [f,s,e,tone,head,n.ab,n.ac,n.ad,n.bc,n.bd,n.cd,
      n.ab.symm,n.ac.symm,n.ad.symm,n.bc.symm,n.bd.symm,n.cd.symm]

end
end FourColor.Augment.Local.Port.Vertex.Tally
