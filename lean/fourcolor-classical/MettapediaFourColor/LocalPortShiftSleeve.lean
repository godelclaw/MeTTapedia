import MettapediaFourColor.LocalPortShiftPoints

/-!
# A single switch unlocks the obstructed disk on a sphere
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Sleeve

/-- Close the seven-cycle by an annulus and a pole. -/
def links := rimDisk ++ [
  (39,46), (39,52), (40,46), (40,47), (41,47), (41,48), (42,48),
  (42,49), (43,49), (43,50), (44,50), (44,51), (45,51), (45,52),
  (46,47), (46,52), (46,53), (47,48), (47,53), (48,49), (48,53),
  (49,50), (49,53), (50,51), (50,53), (51,52), (51,53), (52,53)]

private theorem pass {α : Type} {s : List α} {P : α → Prop} [DecidablePred P]
    (h : s.all (fun e => decide (P e)) = true) : ∀ i ∈ s, P i := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

def graph : SimpleGraph V where
  Adj i j := (i,j) ∈ links ∨ (j,i) ∈ links
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    have test : ∀ s ∈ links, s.1 ≠ s.2 := by
      apply pass
      decide +kernel
    exact ⟨fun i h => test (i,i) (h.elim id id) rfl⟩

def field (u : ℕ) (i : V) := tone (u >>> (2*i.val))
def start := field 0x27b7e12329c64bc7274b49eb794
def nextField := field 0x27b7e12329c64bc7276b49cb794
def repaired := field 0xd212b79e5cb31e924ec1926cd32
def retained := field 0xd212b79e5cb31e9272d2dcb2247

def pair (i j : V) := (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

instance (i j : V) : Decidable (pair i j) := by unfold pair; infer_instance

theorem gaps : Defect graph 1 2 start ∧ Defect graph 1 2 nextField := by
  have t : ∀ s ∈ links, start s.1 = start s.2 ∨ nextField s.1 = nextField s.2 →
      pair s.1 s.2 := by
      apply pass
      decide +kernel
  have z (i j : V) (e : graph.Adj i j)
      (h : start i = start j ∨ nextField i = nextField j) : pair i j := by
    rcases e with k|k
    · exact t (i,j) k h
    rcases t (j,i) k (h.imp Eq.symm Eq.symm) with ⟨a,b⟩|⟨a,b⟩
    · exact .inr ⟨b,a⟩
    · exact .inl ⟨b,a⟩
  exact ⟨⟨by decide +kernel,fun i j e h => z i j e (.inl h)⟩,
    ⟨by decide +kernel,fun i j e h => z i j e (.inr h)⟩⟩

theorem blocked : ¬∃ q, Away graph start q := by
  rintro ⟨q,ok,miss⟩
  obtain ⟨s,h,eq⟩ := agreement id (G := graph)
    (fun s u => .inl (List.mem_append_left _ u)) q ok
  have labels : ∀ s ∈ old, start s.1 = tone s.2 := by
      apply pass
      decide +kernel
  exact miss _ (eq.trans (labels s h).symm)

theorem lost (a b : Ink) (h : Basis a b) :
    Refute graph start a b 2 (· = 1) :=
  (all_lost gaps.1 (show graph.Adj 1 2 from .inl (by decide +kernel))).mp blocked a b h

def segment (i : V) := i = 8 ∨ i = 16
instance (i : V) : Decidable (segment i) := by unfold segment; infer_instance

theorem whole (i : V) : (Vertex.chains graph start (tone 2)).Reachable 8 i ↔ segment i := by
  have t : ∀ s ∈ links, start s.1 + start s.2 = tone 2 → (segment s.1 ↔ segment s.2) :=
    by
      apply pass
      decide +kernel
  constructor
  · intro r
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact .inl rfl
    | @tail j k _ e ih =>
      rcases e with ⟨h|h,d⟩
      · exact (t (j,k) h d).mp ih
      exact (t (k,j) h ((add_comm _ _).trans d)).mpr ih
  rintro (rfl|rfl)
  · exact .rfl
  have e : (Vertex.chains graph start (tone 2)).Adj 8 16 :=
    ⟨.inl (by decide +kernel),by decide +kernel⟩
  exact e.reachable

theorem one_turn : Vertex.Step graph start nextField := by
  refine ⟨tone 2,by decide +kernel,8,?_⟩
  have t : ∀ i, nextField i = if segment i then start i + tone 2 else start i :=
    by decide +kernel
  funext i
  simp only [Vertex.flip, whole]
  exact t i

theorem unlocked : Away graph nextField repaired ∧
    Vertex.Proper graph retained ∧ (∀ i, retained i = start i ↔ i = 1) := by
  have t : ∀ s ∈ links, repaired s.1 ≠ repaired s.2 ∧ retained s.1 ≠ retained s.2 :=
    by
      apply pass
      decide +kernel
  have ok (i j) (e : graph.Adj i j) : repaired i ≠ repaired j ∧ retained i ≠ retained j := by
    rcases e with h|h
    · exact t (i,j) h
    exact (t (j,i) h).imp Ne.symm Ne.symm
  exact ⟨⟨fun i j e => (ok i j e).1,by decide +kernel⟩,
    (fun i j e => (ok i j e).2),by decide +kernel⟩

end Sleeve

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
