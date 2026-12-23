import MettapediaFourColor.LocalPortTieSupply

/-!
# Installing the row after the exterior exchanges

A final colouring agrees everywhere outside the removed star with
one and the same reachable exterior colouring. The two retained
neighbours beyond the hinge can have arbitrary degrees.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}
namespace Row

variable (b : Row G x P Y)
local notation "H" => Moment.erase G (cut x P)
include b

theorem restore {q : V → Ink} (ok : Vertex.Proper H q) (cap : Ready (q ∘ ring P Y)) :
    ∃ c : V → Ink, Vertex.Proper G c ∧ ∀ v, ¬cut x P v → c v = q v := by
  obtain ⟨h,hr,hb,hl,a,⟨f,first,last,path⟩,stop⟩ := cap
  simp only [see,Function.comp_apply,atR,atL,atB] at hr hb hl first stop
  have run (i : Index n) (l : i.val < n + 2) :
      f i.val ≠ f (i.val + 1) ∧ f (i.val + 1) ≠ h ∧
      f (i.val + 1) ≠ q (Y i) ∧ f (i.val + 1) ≠ q (Y (i + 1)) := by
    have e := path i.val (Nat.zero_le _) l
    rw [see,see,Function.comp_apply,Function.comp_apply,early _ _ _ l.le,
      early _ _ _ (by omega),Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self] at e
    exact e
  let c (v) := if v = x then h else if cut x P v then
      Function.extend P (fun i => f (i.val + 1)) q v else q v
  have hub : c x = h := ite_eq_left rfl
  have keep (v) (o : ¬cut x P v) : c v = q v := by
    have e : v ≠ x := fun k => o (.inl k)
    unfold c
    rw [ite_eq_right e,ite_eq_right o]
  have put (i : Index n) (l : i.val < n + 2) : c (P i) = f (i.val + 1) := by
    have o : cut x P (P i) := .inr ⟨i,l,rfl⟩
    unfold c
    rw [ite_eq_right (b.spoke _).ne.symm,ite_eq_left o]
    exact b.petals.extend_apply _ _ _
  have spoke (i) : c x ≠ c (P i) := by
    rw [hub]
    by_cases small : i.val < n + 2
    · rw [put i small]
      exact (run i small).2.1.symm
    rw [keep _ (b.spokeOff (by omega))]
    rcases (show i = hinge n ∨ i = tip n ∨ i = root n by
      simp only [hinge,tip,root,Fin.ext_iff]
      omega) with rfl|rfl|rfl
    · exact hr
    · exact hb
    exact hl
  have atHub {v} (e : G.Adj x v) : c x ≠ c v := by
    obtain ⟨i,rfl⟩ := b.cover e
    exact spoke i
  have consecutive (i j : Index n) (l : i.val < n + 2) (t : j.val < n + 2)
      (e : j = i + 1) : c (P i) ≠ c (P j) := by
    rw [put i l,put j t]
    have eq : j.val = i.val + 1 := by rw [e,advance _ (by omega)]
    exact (show f (i.val + 1) ≠ f (j.val + 1) by rw [← eq]; exact (run j t).1)
  have petalEdge (i : Index n) (l : i.val < n + 2) {v} (e : G.Adj (P i) v) :
      c (P i) ≠ c v := by
    by_cases inRow : cut x P v
    · rcases inRow with rfl|⟨j,t,rfl⟩
      · exact (spoke i).symm
      rcases b.chord e with eq|eq
      · exact consecutive i j l t eq
      exact (consecutive j i t l eq).symm
    rw [put i l,keep v inRow]
    rcases b.contacts (by omega) (b.five i l) e inRow with rfl|rfl|rfl|⟨eq,rfl⟩
    · exact (run i l).2.2.1
    · exact (run i l).2.2.2
    · have ge : n + 2 ≤ (i + 1).val :=
        le_of_not_gt (fun s => inRow (.inr ⟨_,s,rfl⟩))
      have eq := advance i (by omega)
      have endAt : i + 1 = hinge n := Fin.ext (by dsimp [hinge]; omega)
      rw [endAt,show i.val + 1 = n + 2 by omega,last]
      exact stop
    subst i
    rw [← first]
    exact (run 0 l).1.symm
  have inside {v u : V} (o : cut x P v) (e : G.Adj v u) : c v ≠ c u := by
    rcases o with rfl|⟨i,t,rfl⟩
    · exact atHub e
    exact petalEdge i t e
  refine ⟨c,?_,keep⟩
  intro v u adj
  by_cases a : cut x P v
  · exact inside a adj
  by_cases d : cut x P u
  · exact (inside d adj.symm).symm
  rw [keep v a,keep u d]
  exact ok ⟨a,d,adj⟩

theorem install [Finite V] {p : V → Ink} (ok : Vertex.Proper H p)
    (div : Divides H (ring P Y)) (even : n % 2 = 0) (tied : Tied (p ∘ ring P Y)) :
    ∃ q c, Vertex.Route H p q ∧ Vertex.Proper G c ∧ ∀ v, ¬cut x P v → c v = q v := by
  obtain ⟨q,path,good⟩ := solve even tied div p ok rfl
  obtain ⟨c,hc,rest⟩ := b.restore (Vertex.route_proper ok path) good
  exact ⟨q,c,path,hc,rest⟩

theorem colour [Finite V] [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (con : G.Connected) (smaller : Region.Supply G)
    (disk : PlanarCuts H (ring P Y)) (even : n % 2 = 0) (skin : Thin G x P Y (hinge n)) :
    ∃ c : V → Ink, Vertex.Proper G c := by
  obtain ⟨_,J⟩ := b.joint geo con smaller
  obtain ⟨p,ok,t⟩ := b.expose J skin disk
  obtain ⟨_,c,_,hc,_⟩ := b.install ok disk.divides even t
  exact ⟨c,hc⟩

end Row
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
