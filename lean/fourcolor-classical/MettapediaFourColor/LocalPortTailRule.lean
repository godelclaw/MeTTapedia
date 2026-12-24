import MettapediaFourColor.LocalPortTail
import MettapediaFourColor.LocalPortArcInduction
import MettapediaFourColor.LocalPortTileCharge

/-!
# The far side of the six next to a paired five

At an unpaid five u the high hub y is the only high neighbour.
If the two sides at yu are a five and a six x, look across ux.
The opposite vertex must be a six. A five would give the open
arc 6555 or 6565, in one of the two directions.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance tailRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance tailRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance tailRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance tailRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)


open Arc.Tail

theorem tail_row (d : (G).Dart) (degree : (G).degree d.fst = 0 + 5)
    (p : Index 0 → ℕ) (read : ∀ i, (G).degree (petal R d (-i)) = p i)
    (shape : (p 0 = 6 ∧ p 1 = 5 ∧ (p 2 = 5 ∨ p 2 = 6) ∧ p 3 = 5) ∨
      (p 0 = 5 ∧ (p 1 = 5 ∨ p 1 = 6) ∧ p 2 = 5 ∧ p 3 = 6)) : False := by
  have row {k : ℕ} [NeZero k] (O : Layout 0 k)
      (a : p 0 = O.width 0 + 4) (b : p 1 = O.width 1 + 4)
      (c : p 2 = O.width 2 + 4) (e : p 3 = O.width 3 + 4) :
      ∀ i, i ≠ Arc.last 0 → (G).degree (petal R d (-i)) = O.width i + 4 := by
    intro i hi
    rw [read]
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact e
    exact False.elim (hi rfl)
  rcases shape with ⟨a,b,c|c,e⟩|⟨a,b|b,c,e⟩
  · exact open_rule A small pt _ P6555.span P6555.allowed P6555.solve
      (by decide +kernel) d degree (row _ a b c e)
  · exact open_rule A small pt _ P6565.span P6565.allowed P6565.solve
      (by decide +kernel) d degree (row _ a b c e)
  · exact open_rule A small pt _ P5556.span P5556.allowed P5556.solve
      (by decide +kernel) d degree (row _ a b c e)
  exact open_rule A small pt _ P5656.span P5656.allowed P5656.solve
    (by decide +kernel) d degree (row _ a b c e)

theorem tail_six {u y x a v : OrbitFace (original A small pt).toRotationSystem}
    (hi : 7 ≤ (G).degree y) (five : (G).degree u = 5) (free : Budget.fee G y u = 0)
    (uy : (G).Adj u y) (ux : (G).Adj u x) (yx : (G).Adj y x) (six : (G).degree x = 6)
    (ua : (G).Adj u a) (ya : (G).Adj y a) (pair : (G).degree a = 5)
    (uv : (G).Adj u v) (xv : (G).Adj x v) (ne : v ≠ y) : (G).degree v = 6 := by
  let X := dualGraph A small pt
  let S := rotation (original A small pt) (native A small pt)
  have geo := Native.geometry (original A small pt) (native A small pt)
  have low (z) (e : X.Adj u z) (n : z ≠ y) : X.degree z = 5 ∨ X.degree z = 6 := by
    have l : 5 ≤ X.degree z := geo.minimum_degree z
    have r : X.degree z < 7 := by
      by_contra! h
      have := Budget.fee_one X five uy hi e h n.symm
      exact Nat.not_lt_of_ge free.le this
    omega
  rcases low v uv ne with h|h
  case inr => exact h
  let b : X.Dart := ⟨(u,y),uy⟩
  let d := S.vertexRotation.symm b
  have move : S.vertexRotation d = b := S.vertexRotation.apply_symm_apply _
  have fst : d.fst = u :=
    (S.vertexRotation_fst d).symm.trans (congrArg (fun r : X.Dart => r.fst) move)
  have deg : X.degree d.fst = 0 + 5 := by rw [fst]; exact five
  let p := fun i : Index 0 => petal S d (-i)
  have py : p 4 = y := by
    change petal S d (-(4 : Index 0)) = _
    rw [show -(4 : Index 0) = 1 by decide +kernel]
    change (WheelNeighborhood.around S d 1).snd = _
    rw [WheelNeighborhood.around,pow_one,move]
  have at_p (z) (e : X.Adj u z) : ∃ i, p i = z := by
    obtain ⟨i,eq⟩ := WheelNeighborhood.covers S d geo.cyclic deg (fst.symm ▸ e)
    exact ⟨-i,by unfold p; rw [neg_neg]; exact eq⟩
  obtain ⟨i,rfl⟩ := at_p x ux
  obtain ⟨j,rfl⟩ := at_p a ua
  obtain ⟨k,rfl⟩ := at_p v uv
  have link (i j : Index 0) := (EvenWheelBoundaryReading.petal_edge_iff S d geo.cyclic deg
    geo.triangular geo.triangle_facial (-i) (-j)).mp
  have order : ∀ i j k : Index 0, i ≠ j → k ≠ 4 →
      (-i = -(4 : Index 0)+1 ∨ -(4 : Index 0) = -i+1) →
      (-j = -(4 : Index 0)+1 ∨ -(4 : Index 0) = -j+1) →
      (-k = -i+1 ∨ -i = -k+1) →
      i = 0 ∧ j = 3 ∧ k = 1 ∨ i = 3 ∧ j = 0 ∧ k = 2 := by decide +kernel
  have low_p (i : Index 0) (n : i ≠ 4) : X.degree (p i) = 5 ∨ X.degree (p i) = 6 := by
    apply low _ (fst ▸ EvenWheelBoundaryReading.petal_adjacent S d (-i))
    exact fun eq => n (neg_injective
      (EvenWheelBoundaryReading.petal_injective S d geo.cyclic deg (eq.trans py.symm)))
  exfalso
  apply tail_row A small pt d deg (fun i => X.degree (p i)) (fun _ => rfl)
  rcases order i j k (by rintro rfl; omega) (by rintro rfl; exact ne py)
    (link 4 i (show X.Adj (p 4) (p i) by rw [py]; exact yx))
    (link 4 j (show X.Adj (p 4) (p j) by rw [py]; exact ya)) (link i k xv) with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨six,h,low_p 2 (by decide),pair⟩
  exact .inr ⟨pair,low_p 1 (by decide),h,six⟩

end
end FourColor.Augment.Local.Port.Wheel
