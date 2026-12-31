import MettapediaFourColor.LocalSignChartNet

/-!
# Choosing triangle columns without guessing the two missing signs
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

variable {E : Type} [Fintype E] [DecidableEq E]

namespace Net

attribute [local instance] Classical.propDecidable

variable (R : RotationSystem.{0, 0, 0} V E)

def mass : (V → Trit) →ₗ[Trit] (OrbitFace R → Trit) where
  toFun p a := ∑ d ∈ univ.filter (fun d => left R d = a), p (R.vertOf d)
  map_add' _ _ := by funext a; simp [sum_add_distrib]
  map_smul' _ _ := by funext a; simp [Finset.mul_sum]

def site (i v : V) : Trit := if v = i then 1 else 0

def column (i : V) := mass R (site i)

def Request (i j : V) (x : V → Trit) :=
  ∃ S : Finset V, ∑ v ∈ S, x v • column R v = -(column R i + column R j)

def useAt (x : V → Trit) (S : Finset V) (i : V) : Trit := if i ∈ S then x i else 0

theorem mass_use (x : V → Trit) (S : Finset V) :
    mass R (useAt x S) = ∑ v ∈ S, x v • column R v := by
  have sum : useAt x S = ∑ v ∈ S, x v • site v := by
    funext w
    simp [Finset.sum_apply,Pi.smul_apply,site,useAt]
  rw [sum,_root_.map_sum]
  exact sum_congr rfl fun v _ => (mass R).map_smul (x v) (site v)

theorem zero_mass (x : V → Trit) : mass R x = 0 ↔ FaceLaw R x := by
  rw [funext_iff]
  rfl

theorem query (x : V → Trit) (i j : V) (S : Finset V) :
    (∑ v ∈ S, x v • column R v) = -(column R i + column R j) ↔
      FaceLaw R (useAt x S + (site i + site j)) := by
  rw [← zero_mass,map_add,map_add,mass_use,eq_neg_iff_add_eq_zero]
  rfl

end Net

open Net

variable {x : V → Trit}

omit [Fintype V] in
theorem proposal (tips : only x i j) (n : i ≠ j) (S : Finset V) :
    let y := useAt x S + (site i + site j)
    Pivot x y ∧ y i = 1 ∧ y j = 1 := by
  dsimp only
  have xi := (tips i).mpr (.inl rfl)
  have xj := (tips j).mpr (.inr rfl)
  refine ⟨?_,by simp [useAt,site,n,xi],by simp [useAt,site,n.symm,xj]⟩
  intro v t
  obtain ⟨a,b⟩ := not_or.mp (mt (tips v).mpr t)
  by_cases q : v ∈ S <;> simp [useAt,site,q,a,b]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem normalize (h : A.image x) (t : ∀ i, x i ≠ 0) (e : x i = x j) :
    ∃ z, A.image z ∧ (∀ i, z i ≠ 0) ∧ z i = 1 ∧ z j = 1 := by
  have h' := combine h h (x i) 0
  have norm : ∀ a : Trit, a ≠ 0 → a * a = 1 := by decide +kernel
  refine ⟨fun v => x i * x v,?_,fun v => mul_ne_zero (t _) (t _),norm _ (t i),?_⟩
  · simpa only [zero_mul,add_zero] using h'
  change x i * x j = 1
  rw [e,norm _ (t j)]

theorem unpack {z : V → Trit} (tips : only x i j) (n : i ≠ j)
    (t : ∀ v, z v ≠ 0) (a : z i = 1) (b : z j = 1) :
    z - x = useAt x {v | z v ≠ x v} + (site i + site j) := by
  funext v
  by_cases outer : v = i ∨ v = j
  · have u := (tips v).mpr outer
    rcases outer with rfl|rfl <;> simp [u,useAt,site,n,n.symm,a,b]
  obtain ⟨u,w⟩ := not_or.mp outer
  have q : ∀ a b : Trit, a ≠ 0 → b ≠ 0 → a - b = if a ≠ b then b else 0 :=
    by decide +kernel
  simp [site,u,w,useAt,q _ _ (t v) (mt (tips v).mp outer)]

end
end FourColor.Augment.Local.Sign
