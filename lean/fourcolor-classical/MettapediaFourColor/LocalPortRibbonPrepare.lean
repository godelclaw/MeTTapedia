import MettapediaFourColor.LocalPortRibbonSum
import MettapediaFourColor.LocalPortCubePhase

/-!
# Clearing a family of triangles in one phase with the boundary fixed
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Blink
variable {W : Type} {G : SimpleGraph W} {x y i j u v r s t : W} {p q l : W → Ink}
  {a b c d k : Ink} {z : Fin 5 → W} {n : ℕ}


open Vertex.Cube
variable {P S : W → Prop}

/-- A site to be cleared of k forces its entire component to
switch. A pinned site or an opposite request can veto the switch. -/
def Conflict (H : SimpleGraph W) (p : W → Ink) (k d : Ink) (P S : W → Prop) :=
  ∃ i j, S i ∧ p i = k ∧ (P j ∨ S j ∧ p j + d = k) ∧ (chains H p d).Reachable i j

theorem clear_iff (ok : Vertex.Proper G p) (nz : d ≠ 0) :
    (∃ q, Phase G p q d ∧ (∀ i, P i → q i = p i) ∧ (∀ i, S i → q i ≠ k)) ↔
      ¬ Conflict G p k d P S := by
  constructor
  · rintro ⟨q,h,f,g⟩ ⟨i,j,s,e,t,r⟩
    have ch : p i + d = q i := (h.2.2 i).resolve_left (fun o => g i s (o.symm.trans e))
    have equal := h.constant ok r
    change p i + q i = p j + q j at equal
    have sol : ∀ a b c u v : Ink, a+v = c → a+c = b+u → u = b+v := by decide +kernel
    have w := sol _ _ _ _ _ ch equal
    rcases t with h|⟨b,y⟩
    · exact nz (add_left_cancel ((w.symm.trans (f j h)).trans (add_zero _).symm))
    exact g j b (w.trans y)
  intro no
  let T (u : W) := ∃ i, S i ∧ p i = k ∧ (chains G p d).Reachable i u
  let q (j : W) := if T j then p j + d else p j
  have stable {i j : W} (e : G.Adj i j) (c : p i + p j = d) : T i ↔ T j := by
    have a : (chains G p d).Adj i j := ⟨e,c⟩
    constructor
    · rintro ⟨u,v,b,r⟩
      exact ⟨u,v,b,r.trans a.reachable⟩
    rintro ⟨u,v,b,r⟩
    exact ⟨u,v,b,r.trans a.symm.reachable⟩
  have proper : Vertex.Proper G q := by
    intro i j e
    unfold q
    split_ifs with a b b
    · exact fun h => ok e (add_right_cancel h)
    · intro h
      exact b ((stable e ((show ∀ x y v : Ink, x+v = y → x+y = v by decide +kernel) _ _ _ h)).mp a)
    · intro h
      exact a ((stable e ((show ∀ x y v : Ink, x = y+v → x+y = v by decide +kernel) _ _ _ h)).mpr b)
    exact ok e
  refine ⟨q,⟨nz,proper,fun i => ?_⟩,fun j h => ?_,fun j s e => ?_⟩
  · unfold q
    split
    · exact .inr rfl
    exact .inl rfl
  · unfold q
    split
    · next f =>
        obtain ⟨i,g,b,r⟩ := f
        exact (no ⟨i,j,g,b,.inl h,r⟩).elim
    rfl
  unfold q at e
  split at e
  · next f =>
      obtain ⟨i,g,b,r⟩ := f
      exact no ⟨i,j,g,b,.inr ⟨s,e⟩,r⟩
  next f => exact f ⟨_,s,e,.rfl⟩

open Triad.Gram

variable {A : Type*} [AddCommGroup A] {I : Type*} [Fintype I]

def Support (h : I → Spot G) (v : W) :=
  ∃ e, (h e).i = v ∨ (h e).j = v ∨ (h e).k = v

/-- All required triangle corners are cleared by one simultaneous
choice of whole components. The final two moves use the new field. -/
theorem prepare [Finite W] (disk : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0)
    (h : I → Spot (holeAt G x)) (w : I → A) (s : Signal z (deposit h w))
    (nz : d ≠ 0)
    (allow : ¬ Conflict (holeAt G x) p (p (z 0)) d (· ∈ Set.range z) (Support h)) :
    ∃ q, Phase (holeAt G x) p q d ∧ (∀ i, q (z i) = p (z i)) ∧ Finish G x 2 q := by
  obtain ⟨q,a,b,c⟩ := (clear_iff ok nz).mpr allow
  have pin (i) := b _ (Set.mem_range_self i)
  refine ⟨q,a,pin,signal_finish disk a.2.1 ?_ h w ?_ s⟩
  · intro j e
    rw [pin,pin] at e
    exact one _ e
  rw [pin]
  intro e
  exact ⟨c _ ⟨e,.inl rfl⟩,c _ ⟨e,.inr (.inl rfl)⟩,c _ ⟨e,.inr (.inr rfl)⟩⟩

theorem routes [Finite W] (disk : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0)
    (h : I → Spot (holeAt G x)) (w : I → A) (s : Signal z (deposit h w))
    (nz : d ≠ 0)
    (allow : ¬ Conflict (holeAt G x) p (p (z 0)) d (· ∈ Set.range z) (Support h)) :
    ∃ u, Vertex.Route (holeAt G x) p u ∧ Vertex.Proper G u := by
  obtain ⟨q,a,_,r⟩ := prepare disk ok one h w s nz allow
  obtain ⟨u,b,g⟩ := r.place a.2.1
  exact ⟨u,(a.route ok).trans b,g⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
