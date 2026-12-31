import MettapediaFourColor.HexLayerModel

/-!
# Every rotation supplies two poles and actual answers
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

abbrev Test (f : Node → Node) (i j : Node) (u v : Ink) := u = v ↔ f i = f j

abbrev First (f : Node → Node) (w : Word 6) (a : Ink) :=
  Test f 6 0 a (w 0) ∧ Test f 6 1 a (w 1) ∧ Test f 6 2 a (w 2) ∧ Test f 6 3 a (w 3)

abbrev Last (f : Node → Node) (w : Word 6) (a b : Ink) :=
  Test f 6 7 a b ∧ Test f 7 3 b (w 3) ∧ Test f 7 4 b (w 4) ∧
  Test f 7 5 b (w 5) ∧ Test f 7 0 b (w 0)

def turn (j : Fin 6) (z : Fin 6 → W) (i : Fin 6) := z (j + i)

/-- The map answering a request is defined on the entire retained graph.
The two hidden names are needed only to verify the reply. -/
def Supplies (H : SimpleGraph W) (z : Fin 6 → W) :=
  ∀ (j : Fin 6) (f : Node → Node), Direct f → Safe f →
    ∃ (p : W → Ink) (u : Node → Ink), Vertex.Proper H p ∧
      p ∘ turn j z = u ∘ ring ∧ OnPieces pairCap f u

theorem poles [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (s : Fence H A B z) (conn : H.Connected) (a : A.Nonempty) (b : B.Nonempty)
    (wide : ∀ i, Wide H B z i) (j : Fin 6) :
    ∃ L R, Poles H B (turn j z) L R := by
  have t := (s.shift j).symm
  have r := t.full conn geo.cyclic geo.triangular b a
  exact obtainPoles geo t r (wide _) (wide _) conn

theorem supplies [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (s : Fence H A B z) (small : Supply H) (conn : H.Connected) (a : A.Nonempty)
    (n : 3 ≤ B.ncard) (wide : ∀ i, Wide H B z i) : Supplies (erase H (· ∈ B)) z := by
  intro j f d e
  have b : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨L,R,p⟩ := poles geo s conn a b wide j
  have safe : ∀ ⦃i k v w⦄, v ∈ Bᶜ → w ∈ Bᶜ →
      v ∈ pairBlocks (turn j z) L R i → w ∈ pairBlocks (turn j z) L R k →
      pairCap.Adj i k → f i ≠ f k := by
    intro i k v w u a l r h
    obtain ⟨i,rfl,_⟩ := exposed p l u
    obtain ⟨k,rfl,_⟩ := exposed p r a
    have t : ∀ i k, line (ring i) (ring k) → k = i + 1 ∨ i = k + 1 := by decide +kernel
    rcases t i k h with rfl|rfl
    · exact e i
    exact (e k).symm
  obtain ⟨c,u,h,m,q⟩ := (model (s.shift j) p n).query small conn (pieces d) safe
  have eq : (· ∉ Bᶜ) = (· ∈ B) := by funext x; exact propext not_not
  rw [eq] at h
  refine ⟨c,u,h,funext fun i => m ?_,q⟩
  rw [ring_at]
  rfl

theorem check {u : Node → Ink} {f : Node → Node} (h : OnPieces pairCap f u) :
    First f (u ∘ ring) (u 6) ∧ Last f (u ∘ ring) (u 6) (u 7) := by
  have on (i j) (e : line i j) : Test f i j (u i) (u j) := h e
  exact ⟨⟨on 6 0 (by decide),on 6 1 (by decide),on 6 2 (by decide),on 6 3 (by decide)⟩,
    on 6 7 (by decide),on 7 3 (by decide),on 7 4 (by decide),on 7 5 (by decide),
    on 7 0 (by decide)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
