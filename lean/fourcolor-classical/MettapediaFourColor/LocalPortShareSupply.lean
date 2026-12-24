import MettapediaFourColor.LocalPortThirds

/-!
# Geometric supply after transfers

An uncovered sphere has at least eight high vertices, or an exposed
hub of score eight. In the latter case the hub touches at most one
other high vertex. A seven of this kind cannot have exactly two runs
of two fives, regardless of the position of its high neighbour.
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
local instance shareRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance shareRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance shareRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance shareRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open FourColor.Augment.Local.Port.Dual CurvatureSixStarSupply


theorem payer {y : Face (original A small pt)}
    (yh : 7 ≤ (G).degree y) (debit : 0 < Budget.debit G y) :
    9 ≤ Budget.score G y ∧ Budget.debit G y < Budget.contacts G y ∧
      2 * Budget.contacts G y + 1 ≤ Budget.score G y := by
  obtain ⟨x,mem⟩ := Finset.card_pos.mp debit
  obtain ⟨hi,xy,low,two⟩ := Finset.mem_filter.mp mem
  have xh : 7 ≤ (G).degree x := (Finset.mem_filter.mp hi).2
  obtain ⟨⟨z,xz,yz,zh⟩,⟨p,xp,yp,five⟩,_⟩ := eight_wing A small pt xh yh xy low two
  have floor := floor_eight A small pt y yh
  have ne : Budget.score G y ≠ 8 := fun h =>
    (by omega : Budget.contacts G x ≠ 1) (single_edge A small pt xh yh xy low h)
  have no : ¬ Budget.asks G z := fun h =>
    (by omega : Budget.contacts G x ≠ 1) (single_edge A small pt xh zh xz low h.1)
  have pay := Budget.fee_one G five yp.symm yh xp.symm xh xy.symm.ne
  exact ⟨by omega,Budget.debit_bound G yz zh no yp pay⟩

theorem share_count :
    72 ≤ 10 * (Budget.selected G).card +
      2 * ((high G).filter (fun y => Budget.exposed G y)).card +
      4 * ((high G).filter (fun y => Budget.extra G y)).card ∧
    72 ≤ 10 * highCount G + 2 * ((high G).filter (fun y => Budget.exposed G y)).card := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have total := Budget.total_score geo (ReferenceCurvatureLocalization.fives_eq A small pt)
    (required A small pt) (fun v _ => reserve A small pt v)
  exact Budget.count_shares G total
    (fun y hy => floor_eight A small pt y (Finset.mem_filter.mp hy).2)
    (fun _ hy => payer A small pt (Finset.mem_filter.mp hy).2)
    (fun _ hy => few_contacts A small pt (Finset.mem_filter.mp hy).2)

def PairedRim (p : Index 2 → ℕ) :=
  p 1 = 5 ∧ p 2 = 5 ∧ p 5 = 5 ∧ p 6 = 5 ∧ p 0 ≠ 5 ∧ p 3 ≠ 5 ∧ p 4 ≠ 5

theorem exposed_rim (d : (G).Dart) (deg : (G).degree d.fst = 7)
    (few : Budget.contacts G d.fst ≤ 1) : ¬ PairedRim (Tile.degrees R d) := by
  rintro ⟨a,b,c,f,g,h,j⟩
  have geo := Native.geometry (original A small pt) (native A small pt)
  let p := Tile.degrees (n := 2) R d
  have pair (i k : Index 2) (ne : i ≠ k) (u : p i ≠ 5) (v : p k ≠ 5) :
      p i = 6 ∨ p k = 6 := by
    by_contra! no
    have li : 5 ≤ p i := geo.minimum_degree _
    have lk : 5 ≤ p k := geo.minimum_degree _
    have hi : 7 ≤ (G).degree (petal R d i) := (show 7 ≤ p i by omega)
    have hk : 7 ≤ (G).degree (petal R d k) := (show 7 ≤ p k by omega)
    have size : (G).degree d.fst = 2 + 5 := deg
    have two : 2 ≤ Budget.contacts G d.fst :=
      Finset.one_lt_card.mpr
        ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
          (EvenWheelBoundaryReading.petal_adjacent R d i).symm⟩,
         _,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,
          (EvenWheelBoundaryReading.petal_adjacent R d k).symm⟩,
         (EvenWheelBoundaryReading.petal_injective R d geo.cyclic size).ne ne⟩
    omega
  apply two_gaps A small pt d deg ⟨a,b,c,f⟩
  by_cases e : p 0 = 6
  · exact .inr ⟨e,pair 3 4 (by decide) h j⟩
  exact .inl ⟨(pair 0 3 (by decide) g h).resolve_left e,(pair 0 4 (by decide) g j).resolve_left e⟩

theorem eight_or_exposed :
    8 ≤ highCount G ∨
    ∃ x ∈ high G, Budget.score G x = 8 ∧ Budget.contacts G x ≤ 1 ∧
      ∀ d : (G).Dart, d.fst = x → (G).degree x = 7 → ¬ PairedRim (Tile.degrees R d) := by
  by_cases large : 8 ≤ highCount G
  · exact .inl large
  have bound := (share_count A small pt).2
  have pos : 0 < ((high G).filter (fun y => Budget.exposed G y)).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨hi,score,few⟩ := Finset.mem_filter.mp hx
  refine .inr ⟨x,hi,score,few,?_⟩
  rintro d rfl deg
  exact exposed_rim A small pt d deg few

end
end FourColor.Augment.Local.Port.Wheel
