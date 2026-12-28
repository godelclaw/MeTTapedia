import MettapediaFourColor.LocalPortMultiArcBackward

/-!
# One filling that agrees with all the retained colours
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] [NeZero s]
namespace MultiArc

open PhysicalKempeBoundary

abbrev Good (keep : Index n → Bool) (O : Layout n s) (w : Word s) (c : Ink) (x : Word (n+5)) :=
  ∀ i, x i ≠ c ∧ x i ≠ x (i+1) ∧ (keep i → x i = w (pin keep O i)) ∧
    (keep i = false → ∀ t : Fin (O.width i + 1), x i ≠ w (O.slot i t.val))

def Ready (keep : Index n → Bool) (O : Layout n s) (w : Word s) := ∃ c x, Good keep O w c x

def Solves (keep : Index n → Bool) (O : Layout n s) :=
  ∀ w, Proper w → Reaches (Ready keep O) w

variable {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}
  (a : Align keep O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.full
local notation "P" => (fun i : Index n => petal R d (-i))
local notation "b" => boundary a geo d degree profile

theorem restore {q} (ok : Vertex.Proper (graph keep R d) q) (cap : Ready keep O (q ∘ b)) :
    ∃ full : G.Coloring Color, ∀ v, ¬ hidden keep R d v → palette (full v) = q v := by
  obtain ⟨c,x,h⟩ := cap
  let p := fun v : EvenWheelAmbientModel.Exterior R d (n := n) => q v.val
  have far (v : EvenWheelAmbientModel.Exterior R d (n := n)) : ¬ hidden keep R d v.val :=
    fun m => Layout.off geo d degree v (subset m)
  have exterior : Vertex.Proper (EvenWheelAmbientModel.exterior R d) p :=
    fun {v w} e => ok ⟨far v,far w,e⟩
  have same (i) (ki : keep i) : x i = q (P i) := by
    have e := (h i).2.2.1 ki
    change x i = q (b (pin keep O i)) at e
    rwa [at_pin a geo d degree profile ki] at e
  have fill : Fill (EvenWheelAmbientModel.attach R d (n := n)) p c (fun i => x (-i)) := by
    intro i
    refine ⟨(h (-i)).1,?_,?_⟩
    · have h' := (h (-(i+1))).2.1
      rwa [show -(i+1)+(1:Index n) = -i by abel, ne_comm] at h'
    intro v hv
    have link : G.Adj (petal R d (- -i)) v.val := by rw [neg_neg]; exact hv
    change x (-i) ≠ p v
    by_cases ki : keep (-i) = true
    · rw [same _ ki]
      exact ok ⟨fun m => Bool.noConfusion (ki.symm.trans
        ((hidden_iff geo d degree _).mp m)),far v,link⟩
    have kn := Bool.eq_false_iff.mpr ki
    obtain ⟨t,e⟩ := L.seen geo d degree profile a.full _ link (Layout.off geo d degree v)
    have bound : t.val ≤ O.width (-i) := by
      rw [← a.same _ kn]; exact Nat.le_of_lt_succ t.isLt
    have ne := (h (-i)).2.2.2 kn ⟨t.val,Nat.lt_succ_of_le bound⟩
    change x (-i) ≠ q (b (O.slot (-i) t.val)) at ne
    rw [read a geo d degree profile kn bound,e] at ne
    exact ne
  obtain ⟨C,agrees,_,petals⟩ := install_all exterior fill
  let E := EvenWheelAmbientModel.iso R d geo.cyclic degree geo.triangular geo.triangle_facial
  let full : G.Coloring Color := .mk (fun v => C (E.symm v))
    (fun e => C.valid (E.symm.map_adj_iff.mpr e))
  refine ⟨full,fun v hv => ?_⟩
  change palette (C (E.symm v)) = _
  rcases visible geo d degree hv with out|⟨i,ki,rfl⟩
  case inr =>
    rw [show E.symm (P i) = Sum.inr (some (-i)) from E.symm_apply_apply
      (Sum.inr (some (-i)))]
    rw [petals,neg_neg,same _ ki]
  let w : EvenWheelAmbientModel.Exterior R d (n := n) :=
    ⟨v,(not_or.mp out).1,fun i e => (not_or.mp out).2 (e.symm ▸ petal_adjacent R d i)⟩
  rw [show E.symm v = Sum.inl w from E.symm_apply_apply (Sum.inl w)]
  exact agrees w

theorem run (solve : Solves keep O) (divides : Divides (graph keep R d) b)
    {p} (ok : Vertex.Proper (graph keep R d) p) :
    ∃ q, Vertex.Route (graph keep R d) p q ∧
      ∃ full : G.Coloring Color, ∀ v, ¬ hidden keep R d v → palette (full v) = q v := by
  obtain ⟨q,r,g⟩ := solve _ (proper a geo d degree profile ok) divides p ok rfl
  exact ⟨q,r,restore a geo d degree profile (Vertex.route_proper ok r) g⟩

end MultiArc
end
end FourColor.Augment.Local.Port.Wheel
