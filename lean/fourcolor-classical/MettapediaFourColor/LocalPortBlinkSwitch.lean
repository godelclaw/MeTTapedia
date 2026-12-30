import MettapediaFourColor.LocalPortBlinkCorners
import MettapediaFourColor.LocalPortDuplexChoice

/-!
# Planarity gives either a final switch or a one-site turn
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
open RimWord

def takes (G : SimpleGraph W) (x : W) (p : W → Ink) (a c : Ink) (u : W) :=
  trade p a c (piece G (sites x p a c) u)

theorem part_iff (ok : Vertex.Proper (holeAt G x) p)
    (ux : u ≠ x) (e : p u = a) (_ac : a ≠ c) :
    v ∈ piece G (sites x p a c) u ↔
      (Vertex.chains (holeAt G x) p (a+c)).Reachable u v := by
  let H := Vertex.chains (holeAt G x) p (a+c)
  have both {j} (h : H.Reachable u j) : p j = a ∨ p j = c := by
    have r := Vertex.two_colours h
    rwa [e,Duplex.finish] at r
  constructor
  · intro hv
    let f := fun j => if H.Reachable u j then (1 : F2) else 0
    have t : Steady G (sites x p a c) f := by
      intro i j ij hi hj
      have l : H.Adj i j := by
        refine ⟨⟨hi.1,hj.1,ij⟩,?_⟩
        have n : p i ≠ p j := ok ⟨hi.1,hj.1,ij⟩
        rcases hi.2 with m|m <;> rcases hj.2 with r|r
        · exact (n (m.trans r.symm)).elim
        · rw [m,r]
        · rw [m,r,add_comm]
        exact (n (m.trans r.symm)).elim
      have a : H.Reachable u i ↔ H.Reachable u j :=
        ⟨fun h => h.trans l.reachable,fun h => h.trans l.symm.reachable⟩
      simp only [f,a]
    have w := hv.2 f t
    change H.Reachable u v
    by_contra z
    simp [f,z,Reachable.rfl] at w
  intro hv
  have v0 : sites x p a c u := ⟨ux,.inl e⟩
  rw [reachable_iff_reflTransGen] at hv
  induction hv with
  | refl => exact self _ v0
  | @tail j k l adj ih =>
    have w : sites x p a c k :=
      ⟨adj.1.2.1,both (by rw [reachable_iff_reflTransGen]; exact l.tail adj)⟩
    exact ⟨w,fun b hb => (ih.2 _ hb).trans (hb adj.1.2.2 ih.1 w)⟩

theorem actual (ok : Vertex.Proper (holeAt G x) p) (ux : u ≠ x) (e : p u = a)
    (ac : a ≠ c) :
    takes G x p a c u = Vertex.flip (holeAt G x) p (a+c) u := by
  funext v
  unfold takes trade Vertex.flip
  rw [← part_iff ok ux e ac]
  split
  next h =>
    rcases h.1.2 with r|r
    · rw [r,Equiv.swap_apply_left,Duplex.finish]
    rw [r,Equiv.swap_apply_right,add_comm a c,Duplex.finish]
  rfl

theorem changes_one (ok : Vertex.Proper (holeAt G x) p) (ux : u ≠ x) (e : p u = a)
    (ac : a ≠ c) :
    Vertex.Step (holeAt G x) p (takes G x p a c u) :=
  ⟨a+c,(show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide) _ _ ac,u,actual ok ux e ac⟩

/-! ## Alternating paths give either a turn or a final exchange -/

def test : Moment.Probe 5 := ⟨![true,false,true,true,false],0,1,2,4,0⟩

theorem test_valid : test.Valid := by decide +kernel

theorem marked (m : Readout p z a b c d) :
    Moment.layer (a+c) (p ∘ z) = test.mask := by
  have g : bit (a+c) d = bit (a+c) b := by
    rw [Duplex.twin m.toNames.acbd,Duplex.match_bit]
  have s := Duplex.separate_bit m.toNames.acbd
  rw [(readout.mp m).2]
  funext j
  fin_cases j <;> simp [Moment.layer,row,test,g,Duplex.match_bit,s.symm]

theorem alternative (k : Ring G x z) (disk : Divides (holeAt G x) z)
    (ok : Vertex.Proper (holeAt G x) p) (m : Readout p z a b c d)
    (t : z 2 ∈ piece G (sites x p a c) (z 0)) :
    z 4 ∉ piece G (sites x p b d) (z 1) := by
  have h := (part_iff ok (k.center 0).ne.symm m.first m.ac).mp t
  intro r
  have g := (part_iff ok (k.center 1).ne.symm m.gap m.bd).mp r
  rw [← Duplex.twin m.toNames.acbd] at g
  exact Moment.separated disk test_valid (marked m) h g

theorem spare (k : Ring G x z) (m : Readout p z a b c d)
    (sep : z 4 ∉ piece G (sites x p b d) (z 1)) :
    avoid G x (takes G x p b d (z 1)) b := by
  intro v adj t
  obtain ⟨j,rfl⟩ := k.full _ adj
  unfold takes trade at t
  split at t
  next h =>
    rw [eq_comm,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left] at t
    exact sep ((indicated m j).2.2.2.mp t ▸ h)
  next h =>
    have e := (indicated m j).2.1.mp t.symm
    subst j
    exact h (self G ⟨(k.center _).ne.symm,.inl m.gap⟩)

theorem shifted (m : Readout p z a b c d) (k : Ring G x z)
    (sep : z 2 ∉ piece G (sites x p a c) (z 0)) :
    Readout (rotor G x z a c p) (turn z) c d b a := by
  let C := piece G (sites x p a c) (z 0)
  have f : z 0 ∈ C := self G ⟨(k.center _).ne.symm,.inl m.first⟩
  have h : z 3 ∉ C := by
    intro w
    have e := same (k.rim 2) (X := sites x p a c)
      ⟨(k.center _).ne.symm,.inl m.second⟩ ⟨(k.center _).ne.symm,.inr m.left⟩
    have y : sites x p a c (z 0) := ⟨(k.center _).ne.symm,.inl m.first⟩
    exact sep ((member y).mpr ⟨⟨(k.center _).ne.symm,.inl m.second⟩,
      e.trans ((member y).mp w).2⟩)
  refine ⟨m.toNames.cdab.abdc,?_,?_,?_,?_,?_⟩
  · exact (ite_eq_right h).trans m.left
  · exact (holds m.ad.symm m.cd.symm).mpr m.right
  · change trade p a c C (z 0) = c
    rw [trade,ite_eq_left f,m.first,Equiv.swap_apply_left]
  · exact (holds m.ab.symm m.bc).mpr m.gap
  · exact (ite_eq_right sep).trans m.second

theorem forward (k : Ring G x z) (disk : Divides (holeAt G x) z)
    (ok : Vertex.Proper (holeAt G x) p) (m : Readout p z a b c d) :
    (∃ q, Vertex.Step (holeAt G x) p q ∧ ∃ c, avoid G x q c) ∨
    (Vertex.Step (holeAt G x) p (rotor G x z a c p) ∧
      Readout (rotor G x z a c p) (turn z) c d b a) := by
  by_cases h : z 2 ∈ piece G (sites x p a c) (z 0)
  · exact .inl ⟨_,changes_one ok (k.center 1).ne.symm m.gap m.bd,
      b,spare k m (alternative k disk ok m h)⟩
  exact .inr ⟨changes_one ok (k.center 0).ne.symm m.first m.ac,shifted m k h⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
