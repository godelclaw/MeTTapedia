import MettapediaFourColor.LocalPortTallyRim

/-!
# Darts, components and the two-colour inequality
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


def width (x : W) (p : W → Ink) (a : Ink) := (vertices (tone x p a)).card
def net (G : SimpleGraph W) (x : W) (p : W → Ink) (a b : Ink) :=
  Finset.univ.filter fun u : G.Dart => tone x p a u.fst ∧ tone x p b u.snd
def edges (G : SimpleGraph W) (x : W) (p : W → Ink) (a b : Ink) := (net G x p a b).card
def weight (G : SimpleGraph W) (x : W) (p : W → Ink) (a : Ink) :=
  (Finset.univ.filter fun u : G.Dart => tone x p a u.fst ∧ u.snd ≠ x).card
def hidden (G : SimpleGraph W) (x : W) (p : W → Ink) (a b : Ink) :=
  (away G x (sites x p a b)).card
def exposed (G : SimpleGraph W) (x : W) (p : W → Ink) (a b : Ink) :=
  ((pieces G (sites x p a b)).filter (near G x)).card

theorem on_net {u : G.Dart} : u ∈ net G x p a b ↔ tone x p a u.fst ∧ tone x p b u.snd := by
  simp [net]

theorem reversible (G : SimpleGraph W) (x : W) (p : W → Ink) (a b : Ink) :
    edges G x p a b = edges G x p b a := by
  refine Finset.card_bij' (fun d _ => d.symm) (fun d _ => d.symm) ?_ ?_ ?_ ?_
  · exact fun _ h => on_net.mpr (on_net.mp h).symm
  · exact fun _ h => on_net.mpr (on_net.mp h).symm
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem symmetric (G : SimpleGraph W) (x : W) (p : W → Ink) (a b : Ink) :
    hidden G x p a b = hidden G x p b a := by
  unfold hidden
  rw [reverse]

theorem orientation (ok : Vertex.Proper (holeAt G x) p) (h : a ≠ b) :
    Orient G (sites x p a b) (net G x p a b) where
  ends _ u :=
    let q := on_net.mp u
    ⟨⟨q.1.1,.inl q.1.2⟩,⟨q.2.1,.inr q.2.2⟩⟩
  total u h k := by
    have ne := ok ⟨h.1,k.1,u.adj⟩
    rw [on_net,on_net]
    rcases h.2 with m|m <;> rcases k.2 with n|n
    · exact (ne (m.trans n.symm)).elim
    · exact .inl ⟨⟨h.1,m⟩,⟨k.1,n⟩⟩
    · exact .inr ⟨⟨k.1,n⟩,⟨h.1,m⟩⟩
    exact (ne (m.trans n.symm)).elim
  once _ u v := h ((on_net.mp u).1.2.symm.trans (on_net.mp v).2.2)

theorem widths (x : W) (p : W → Ink) (h : a ≠ b) :
    (vertices (sites x p a b)).card = width x p a + width x p b := by
  have u : vertices (sites x p a b) = vertices (tone x p a) ∪ vertices (tone x p b) := by
    ext; simp [vertices,sites,tone,and_or_left]
  rw [u,Finset.card_union_of_disjoint]
  · rfl
  simp [Finset.disjoint_left,vertices,tone]
  grind

theorem accounting (G : SimpleGraph W) (x : W) (p : W → Ink) (a b : Ink) :
    exposed G x p a b + hidden G x p a b = (pieces G (sites x p a b)).card := by
  unfold exposed hidden away
  exact Finset.card_filter_add_card_filter_not (near G x)

theorem charge [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (con : G.Connected) (ok : Vertex.Proper (holeAt G x) p)
    (n : Names a b c d) :
    width x p a + width x p b + hidden G x p c d ≤
    edges G x p a b + (exposed G x p a b + hidden G x p a b) := by
  rw [accounting,← widths x p n.ab]
  exact cycles (orientation ok n.ab) geo con (n.split x p) (sparse ok _ _)

end
end FourColor.Augment.Local.Port.Vertex.Tally
