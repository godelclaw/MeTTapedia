import MettapediaFourColor.HingeCylinder
import MettapediaFourColor.CylinderDegrees
import MettapediaFourColor.NativeSimpleCore

/-!
# Sharp cost of a prescribed packing on five-column cylinders

In every band three disjoint pairs link four tips. The first and last
tips share an edge across the seam. One equal-turn pair is necessary
in every band, and the same palette change supplies exactly one.
-/
namespace FourColor.HingeFive

open CylinderDarts HingeCylinder TriangleHinge
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {k : ℕ}

abbrev Field (k : ℕ) := (rotationPrimalGraph (CylinderHeawood.sphere k 0)).Coloring Color

def pair (r : Band k) : Fin 3 → D k 0
  | 0 => ((.inr (false,r),2),0)
  | 1 => ((.inr (false,r),1),2)
  | 2 => ((.inr (false,r),2),3)

def side (r : Band k) (i : Fin 3) (b : Bool) :=
  if b then CylinderDarts.flip k (rot 0) (pair r i) else pair r i

/-- Face rotation preserves both the face kind and its column. -/
theorem disjoint {r t : Band k} {i j : Fin 3} {b c : Bool}
    (kind : (side r i b).1.1 = (side t j c).1.1)
    (col : (side r i b).2 = (side t j c).2) : r = t ∧ i = j ∧ b = c := by
  have pred : (rot 0).symm 2 = 1 := by decide +kernel
  cases b <;> cases c <;> fin_cases i <;> fin_cases j <;>
    simp_all [side,pair,CylinderDarts.flip]

def atDart (C : Field k) (d : D k 0) := C (source k (rot 0) d)

def faceTurn (C : Field k) (d : D k 0) :=
  turn (atDart C d) (atDart C (face k d)) (atDart C (face k (face k d)))

def tipAt (C : Field k) (d : D k 0) := atDart C (face k (face k d))

theorem step (C : Field k) (d : D k 0) : atDart C d ≠ atDart C (face k d) := by
  unfold atDart
  rw [← reverse_source_target]
  exact C.valid ⟨d,rfl,rfl⟩

theorem mode (C : Field k) (d : D k 0) :
    faceTurn C d = faceTurn C (CylinderDarts.flip k (rot 0) d) ↔
      tipAt C d ≠ tipAt C (CylinderDarts.flip k (rot 0) d) := by
  let e := CylinderDarts.flip k (rot 0) d
  have next (a : D k 0) : atDart C (face k a) = atDart C (CylinderDarts.flip k (rot 0) a) :=
    congrArg C (reverse_source_target k (rot 0) a).symm
  have back : atDart C (face k e) = atDart C d := by
    rw [next]
    unfold e
    rw [CylinderDarts.flip_flip]
  have sides (a : D k 0) : tipAt C a ≠ atDart C a := by
    simpa only [tipAt,face_cube] using step C (face k (face k a))
  have p := step C (face k d)
  have q := step C (face k e)
  rw [next d] at p
  rw [back] at q
  have h : legal (tipAt C d) (atDart C d) (tipAt C e) (atDart C e) :=
    ⟨sides d,q,sides e,p,by rw [← next d]; exact step C d⟩
  change faceTurn C d = faceTurn C e ↔ _
  rw [faceTurn,faceTurn,back,next d]
  exact (switch_iff h).2.2.2.symm

def fee (C : Field k) (r : Band k) (i : Fin 3) : ℕ :=
  if faceTurn C (pair r i) = faceTurn C (CylinderDarts.flip k (rot 0) (pair r i)) then 1 else 0

def rowCost (C : Field k) (r : Band k) : ℕ := ∑ i, fee C r i

def cost (C : Field k) : ℕ := ∑ r, rowCost C r

theorem chain (C : Field k) (r : Band k) :
    let a := C (.inl (lower r,0))
    let b := C (.inl (upper r,1))
    let c := C (.inl (lower r,3))
    let d := C (.inl (upper r,4))
    a ≠ d ∧ rowCost C r =
      (if a ≠ b then 1 else 0) + (if c ≠ b then 1 else 0) + (if c ≠ d then 1 else 0) := by
  intro a b c d
  constructor
  · exact (step C ((.inr (false,r),2),4)).symm
  · unfold rowCost fee
    rw [Fin.sum_univ_three]
    simp_rw [mode]
    rfl

theorem necessary (C : Field k) : k+1 ≤ cost C := by
  have bound (r : Band k) : 1 ≤ rowCost C r := by
    obtain ⟨ne,eq⟩ := chain C r
    rw [eq]
    split_ifs <;> first | omega | grind
  simpa [cost,Band] using Finset.sum_le_sum (s := Finset.univ) fun r _ => bound r

def shift : Color → Color
  | .c0 => .c3
  | .c1 => .c2
  | .c2 => .c0
  | .c3 => .c1

def word : Fin 5 → Color := ![.c0,.c1,.c0,.c2,.c1]

def palette : ℕ → Color → Color
  | 0 => id
  | t+1 => palette t ∘ shift

theorem injective (t : ℕ) : Function.Injective (palette t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    have h : Function.Injective shift := by
      intro a b
      cases a <;> cases b <;> decide
    exact ih.comp h

def colour5 : V k 0 → Color
  | .inl (r,i) => palette r.val (word i)
  | .inr false => .c3
  | .inr true => palette (k+1) .c3

theorem proper (d : D k 0) :
    colour5 (source k (rot 0) d) ≠ colour5 (source k (rot 0) (CylinderDarts.flip k (rot 0) d)) := by
  rw [reverse_source_target]
  have rim : ∀ i, word i ≠ word (rot 0 i) := by decide +kernel
  have cap : ∀ i, word i ≠ .c3 := by decide +kernel
  have v : ∀ i, word i ≠ shift (word i) := by decide +kernel
  have u : ∀ i, word (rot 0 i) ≠ shift (word i) := by decide +kernel
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with pole | ⟨side,r⟩
  · cases pole <;> fin_cases p
    · exact (cap i).symm
    · exact rim i
    · exact cap _
    · exact (injective (k+1)).ne (cap _).symm
    · exact (injective (k+1)).ne (rim i).symm
    · exact (injective (k+1)).ne (cap i)
  · cases side <;> fin_cases p
    · exact (injective r.val).ne (rim i).symm
    · exact (injective r.val).ne (v i)
    · exact (injective r.val).ne (u i).symm
    · exact (injective r.val).ne (u i)
    · exact (injective (r.val+1)).ne (rim i)
    · exact (injective r.val).ne (v _).symm

def optimum (k : ℕ) : Field k :=
  .mk colour5 (by rintro _ _ ⟨d,rfl,rfl⟩; exact proper d)

theorem attained (k : ℕ) : cost (optimum k) = k+1 := by
  have one (r : Band k) : rowCost (optimum k) r = 1 := by
    rw [(chain (optimum k) r).2]
    have ne := (injective r.val).ne (show Color.c0 ≠ .c2 by decide)
    change (if palette r.val .c0 ≠ palette r.val .c2 then 1 else 0) +
      (if palette r.val .c2 ≠ palette r.val .c2 then 1 else 0) +
      (if palette r.val .c2 ≠ palette r.val .c2 then 1 else 0) = (1 : ℕ)
    have h : palette r.val 0 ≠ palette r.val .c2 := ne
    simp [h]
  simp [cost,one,Band]

/-- For every positive number of bands the minimum grows by one per band.
The index of the chosen packing is fixed before any field is supplied. -/
theorem sharp (k : ℕ) :
    let R := CylinderHeawood.sphere k 0
    EulerianSphere.Geometry R ∧ NativeSimpleCore.Simple R ∧
    (∀ v, EulerianSphere.degree R v = 5 ∨ EulerianSphere.degree R v = 6) ∧
    IsLeast (Set.range (cost (k := k))) (k+1) := by
  refine ⟨geometry k _ 0 (FiniteAntiprism.no_fixed 0) (FiniteAntiprism.cyclic 0),
    fun _ _ a b => source_pair_injective k (rot 0) (FiniteAntiprism.no_fixed 0)
      (FiniteAntiprism.no_two 0) (Prod.ext a b),
    ?_, ⟨optimum k,attained k⟩, ?_⟩
  · rintro (⟨r,i⟩ | b)
    · dsimp only [CylinderHeawood.sphere]
      rw [row_degree]
      split <;> simp
    · left
      exact degree_pole k (rot 0) 0 (FiniteAntiprism.no_fixed 0) b
  · rintro _ ⟨C,rfl⟩
    exact necessary C

end
end FourColor.HingeFive
