import MettapediaFourColor.LocalPortWidenSites

/-!
# A concrete expansion with shared edges and affine colour transport
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

variable {I : Type} {s : W → Bool} {F : I → Face H s} {i j : Site H s I}

theorem Side.source (e : Side F i j) :
    ∃ x y, H.Adj x y ∧ ∀ X,
      assign F X i + assign F X j = X x + X y := by
  cases e with
  | old e _ => exact ⟨_,_,e,fun _ => rfl⟩
  | start e _ => exact ⟨_,_,e,fun _ => rfl⟩
  | centre_edge e _ => exact ⟨_,_,e.symm,fun _ => rfl⟩
  | left f a =>
    obtain ⟨x,y,h,u⟩ := (F f).keys (panel a).1
    exact ⟨x,y,h,fun X => by rw [assign_rim]; exact u X⟩
  | right f a =>
    obtain ⟨x,y,h,u⟩ := (F f).keys (panel a).2.1
    exact ⟨x,y,h,fun X => by rw [assign_rim]; exact u X⟩
  | across f a => exact (F f).keys (panel a).2.2.1
  | radial f a => exact (F f).keys (panel a).2.2.2

theorem Side.ne (e : Side F i j) : i ≠ j := by
  classical
  rintro rfl
  obtain ⟨x,y,h,u⟩ := e.source
  let X : W → F2 := fun z => if z = y then 1 else 0
  have t := u X
  have d : ∀ a : F2, a+a = 0 := by decide +kernel
  rw [d] at t
  simp [X,h.ne] at t

def widened (F : I → Face H s) : SimpleGraph (Site H s I) where
  Adj i j := Side F i j ∨ Side F j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).ne rfl⟩

/-- Edges outside the cut remain single. A cut edge becomes a path
with readings x,y,x,y. -/
def cut (F : I → Face H s) : Spread H (widened F) where
  keep := Sum.inl
  send := assign F
  plus := assign_add F
  back _ _ := rfl
  edge _ _ e := by
    rcases e with e|e
    · exact e.source
    obtain ⟨x,y,h,u⟩ := e.source
    exact ⟨x,y,h,fun X => (add_comm _ _).trans (u X)⟩
  walk i j e := by
    by_cases h : s i = s j
    · exact .edge (.inl (.old e h)) fun _ => rfl
    exact .join (.edge (.inl (.start e h)) (fun _ => rfl))
      (.edge (.inl (.centre_edge e h)) (fun X => add_comm (X j) (X i)))
      (.edge (.inr (.start e.symm (Ne.symm h))) (fun _ => rfl))

theorem cut_proper (F : I → Face H s) :
    Vertex.Proper (widened F) ((cut F).paint p) ↔ Vertex.Proper H p :=
  (cut F).proper

theorem cut_observe (F : I → Face H s) {T : Type} (z : T → W) (w : T → Ink) :
    (∃ g, Phase (widened F) ((cut F).paint p) g a ∧ g ∘ Sum.inl ∘ z = w) ↔
      ∃ q, Phase H p q a ∧ q ∘ z = w :=
  (cut F).observe z w

theorem cut_preserves (F : I → Face H s) (h : Rounds H n p q) :
    Rounds (widened F) n ((cut F).paint p) ((cut F).paint q) :=
  (cut F).rounds h

end
end FourColor.Augment.Local.Port.Vertex.Widen
