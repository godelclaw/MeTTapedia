import MettapediaFourColor.LocalPortPulseSwitch

/-!
# Cyclically moving the lowest colour to the top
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

def incidentAt (p : W → Ink) (a : Ink) (u : G.Dart) :=
  p u.fst = a ∨ p u.snd = a

theorem counted (o : Orient G (· ≠ x) E) (ok : Vertex.Proper (holeAt G x) p) (a : Ink) :
    (E.filter (incidentAt p a)).card = weight G x p a := by
  let name (u : G.Dart) := if p u.fst = a then u else u.symm
  let send (u : G.Dart) := if u ∈ E then u else u.symm
  refine Finset.card_bij' (fun d _ => name d) (fun d _ => send d) ?_ ?_ ?_ ?_
  · intro t h
    obtain ⟨e,k⟩ := Finset.mem_filter.mp h
    obtain ⟨i,j⟩ := o.ends t e
    unfold name
    split
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,‹_›⟩,j⟩
    next n => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,Or.resolve_left k n⟩,i⟩
  · intro t h
    obtain ⟨_,⟨i,k⟩,j⟩ := Finset.mem_filter.mp h
    unfold send
    split
    · exact Finset.mem_filter.mpr ⟨‹_›,.inl k⟩
    next n => exact Finset.mem_filter.mpr ⟨(o.total t i j).resolve_left n,.inr k⟩
  · intro t h
    have e := (Finset.mem_filter.mp h).1
    unfold name
    split <;> simp [send,e,o.once t e]
  intro t h
  obtain ⟨_,⟨i,k⟩,j⟩ := Finset.mem_filter.mp h
  have n : p t.snd ≠ a := fun l =>
    ok (show (holeAt G x).Adj t.fst t.snd from ⟨i,j,t.adj⟩) (k.trans l.symm)
  unfold send
  split
  · exact ite_eq_left k
  exact ite_eq_right n

omit [Fintype W] in
theorem move_rank (m : Names a b c d) (k : Ink) :
    (mark a b c k ↔ ¬ mark c d b k) ∧
    rank c d b k = if k = a then 3 else rank a b c k - 1 := by
  rcases m.cover k with e|e|e|e <;>
    simp [e,mark,rank,m.ab,m.ac,m.ad,m.bc,m.ab.symm,m.ac.symm,m.ad.symm,
      m.bd.symm,m.cd.symm]

omit [Fintype W] in
theorem move_edge (m : Names a b c d) (u : G.Dart) (ne : p u.fst ≠ p u.snd) :
    incidentAt p a u ↔ ¬ (front a b c p u ↔ front c d b p u) := by
  have lo : rank a b c a = 0 := by simp [rank]
  have pos (v : Ink) (h : v ≠ a) : 0 < rank a b c v := by
    have k := (increasing m).not.mpr h
    omega
  have bound (v : Ink) : rank a b c v ≤ 3 := by unfold rank; split_ifs <;> decide
  unfold front incidentAt
  rw [(move_rank m (p u.snd)).2,(move_rank m (p u.fst)).2]
  by_cases i : p u.fst = a
  · have j : p u.snd ≠ a := fun l => ne (i.trans l.symm)
    have k := bound (p u.snd)
    have g := pos _ j
    rw [ite_eq_right j,i,lo]
    simp
    omega
  have y := bound (p u.fst)
  have f := pos _ i
  by_cases j : p u.snd = a
  · rw [ite_eq_right i,j,lo]
    simp
    omega
  have s := pos _ j
  simp [i,j]
  omega

theorem rebase (o : Orient G (· ≠ x) E) (ok : Vertex.Proper (holeAt G x) p)
    (m : Names a b c d) :
    (score E x p a b c + score E x p c d b + 1) % 2 = sign G x p a := by
  have v : ((vertices (fun i => i ≠ x ∧ mark a b c (p i))).card +
      (vertices (fun i => i ≠ x ∧ mark c d b (p i))).card) % 2 = (vertices (· ≠ x)).card % 2 := by
    unfold vertices
    refine @exclusive _ _ _ _ _ (fun _ => Classical.propDecidable _)
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
    intro i _
    by_cases h : i = x <;> simp [h,(move_rank m (p i)).1]
  have edges' := exclusive E (front a b c p) (front c d b p) (incidentAt p a)
    (fun u h => move_edge m u (ok (show (holeAt G x).Adj u.fst u.snd from
      ⟨(o.ends _ h).1,(o.ends _ h).2,u.adj⟩)))
  rw [counted o ok] at edges'
  have allv : (vertices (· ≠ x)).card + 1 = Fintype.card W := by
    have t : vertices (· ≠ x) = Finset.univ.erase x := by ext; simp [vertices]
    rw [t,Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ]
  unfold score sign
  omega


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
