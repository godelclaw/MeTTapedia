import MettapediaFourColor.LocalPortPulseRename
import MettapediaFourColor.LocalPortTallySphere

/-!
# Every sequence of corrected turns visits twenty inequivalent openings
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

inductive Walk (G : SimpleGraph W) (x : W) (E : Finset G.Dart) (z : Fin 5 → W)
    (p : W → Ink) : ℕ → (W → Ink) → Prop
  | start : Walk G x E z p 0 p
  | more {i r q} : Walk G x E z p i r → Turn G x E z r q → Walk G x E z p (i+1) q

variable [G.LocallyFinite] {R : Data G}

theorem count (l : Law G R x z S) (o : Orient G (· ≠ x) E) (hp : p ∈ S)
    {t n : ℕ} (a : At E x z p t) (h : Walk G x E z p n q) :
    Vertex.Route (holeAt G x) p q ∧ q ∈ S ∧ At E x z q ((t+n)%20) := by
  induction h with
  | start =>
    have lt : t < 20 := by
      obtain ⟨_,_,_,_,_,_,rfl⟩ := a
      exact Nat.mod_lt _ (by decide)
    simpa only [add_zero,Nat.mod_eq_of_lt lt] using
      (show Vertex.Route (holeAt G x) p p ∧ p ∈ S ∧ At E x z p t from ⟨.refl,hp,a⟩)
  | @more i r q _ c ih =>
    obtain ⟨v,hv,b⟩ := ih
    obtain ⟨w,hw,u⟩ := next l o hv c b
    rw [show ((t+i)%20+1)%20 = (t+(i+1))%20 by omega] at u
    exact ⟨v.trans w,hw,u⟩

theorem residues (l : Law G R x z S) (o : Orient G (· ≠ x) E) (hp : p ∈ S)
    {r : W → Ink} {n k : ℕ} (u : Walk G x E z p n q) (v : Walk G x E z p k r)
    (h : Alike x q r) : n % 20 = k % 20 := by
  obtain ⟨t,a⟩ := display (E := E) l hp
  have b := alike_at l.ring o h (count l o hp a u).2.2
  have e := unique_tick b (count l o hp a v).2.2
  omega

theorem period (l : Law G R x z S) (o : Orient G (· ≠ x) E) (hp : p ∈ S)
    {n : ℕ} (u : Walk G x E z p n q) (h : Alike x p q) : 20 ∣ n := by
  have e := residues l o hp .start u h
  omega

/-- Starting at any opening, the first twenty positions of any
such walk have pairwise distinct equality patterns outside x. -/
theorem sequence (l : Law G R x z S) (o : Orient G (· ≠ x) E) (hp : p ∈ S) :
    ∃ f : ℕ → W → Ink, f 0 = p ∧
      (∀ n, Turn G x E z (f n) (f (n+1))) ∧
      (∀ n, Vertex.Route (holeAt G x) p (f n) ∧ f n ∈ S) ∧
      ∀ i j, Alike x (f i) (f j) → i % 20 = j % 20 := by
  have progress (r : ↥S) : ∃ s : ↥S, Turn G x E z r.val s.val := by
    obtain ⟨s,c⟩ := supplied l o r.property
    obtain ⟨_,a⟩ := display (E := E) l r.property
    exact ⟨⟨s,(next l o r.property c a).2.1⟩,c⟩
  choose move h using progress
  let f := fun n : ℕ => move^[n] (⟨p,hp⟩ : ↥S)
  have succ (n) : Turn G x E z (f n).val (f (n+1)).val := by
    unfold f
    rw [Function.iterate_succ_apply']
    exact h _
  have path (n) : Walk G x E z p n (f n).val := by
    induction n with
    | zero => exact .start
    | succ i e => exact .more e (succ i)
  obtain ⟨_,a⟩ := display (E := E) l hp
  exact ⟨fun n => (f n).val,rfl,succ,fun n =>
    ⟨(count l o hp a (path n)).1,(f n).property⟩,fun i j => residues l o hp (path i) (path j)⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
