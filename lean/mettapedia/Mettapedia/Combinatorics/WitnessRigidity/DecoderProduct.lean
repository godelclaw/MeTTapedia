import Mettapedia.Combinatorics.WitnessRigidity.DecoderEncoding
import Mettapedia.Combinatorics.WitnessRigidity.DecoderObstruction

/-!
# Products of polynomial supports with their physical observations

Multiplication on independent variables adds degree bounds and
multiplies support sizes. The binary frequencies on either factor
scale by the number of choices in the other.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Field K] {f : Finset ι → K} {g : Finset J → K} {d e : ℕ}

abbrev Points (f : Finset ι → K) := {x // f x ≠ 0}

def readings (f : Finset ι → K) := bits K (Subtype.val : Points f → Finset ι)

def times (f : Finset ι → K) (g : Finset J → K) (z : Finset (ι ⊕ J)) : K :=
  f z.toLeft * g z.toRight

theorem times_degree (p : DegreeLE f d) (q : DegreeLE g e) : DegreeLE (times f g) (d+e) := by
  have a : DegreeLE (fun z : Finset (ι ⊕ J) => f z.toLeft) d := by
    apply power_id.mp
    apply read_through _ _ p
    intro i
    simpa [bit] using read_bit K (id : Finset (ι ⊕ J) → _) (.inl i)
  have b : DegreeLE (fun z : Finset (ι ⊕ J) => g z.toRight) e := by
    apply power_id.mp
    apply read_through _ _ q
    intro i
    simpa [bit] using read_bit K (id : Finset (ι ⊕ J) → _) (.inr i)
  exact (a.cost.mul b.cost).degree

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem times_binary {a : Finset ι → F} {b : Finset J → F}
    (p : Indicator a) (q : Indicator b) : Indicator (times a b) := by
  intro z
  rcases p z.toLeft with hp|hp <;> rcases q z.toRight with hq|hq <;> simp [times,hp,hq]

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
def pairPoints (f : Finset ι → K) (g : Finset J → K) :
    Points (times f g) ≃ Points f × Points g where
  toFun z := (⟨z.val.toLeft,left_ne_zero_of_mul z.property⟩,
    ⟨z.val.toRight,right_ne_zero_of_mul z.property⟩)
  invFun x := ⟨x.1.val.disjSum x.2.val,by simpa [times] using mul_ne_zero x.1.property x.2.property⟩
  left_inv z := Subtype.ext (by ext (i|j) <;> simp)
  right_inv x := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

variable [DecidableEq K]

omit [DecidableEq ι] in
theorem points_size (f : Finset ι → K) : Fintype.card (Points f) = weight f :=
  Fintype.card_subtype _

omit [DecidableEq ι] [DecidableEq J] in
theorem times_weight (f : Finset ι → K) (g : Finset J → K) :
    weight (times f g) = weight f * weight g := by
  rw [← points_size,Fintype.card_congr (pairPoints _ _),Fintype.card_prod,points_size,points_size]

omit [DecidableEq ι] [DecidableEq J] in
theorem times_hits (g : Finset J → K) (r : Points f → K) :
    hits (fun z : Points (times f g) => r ((pairPoints f g z).1)) = hits r * weight g := by
  rw [← points_size,← card_univ]
  unfold hits
  rw [← card_product]
  apply card_bij' (fun s _ => pairPoints f g s) (fun t _ => (pairPoints f g).symm t)
  · intro s hs
    simpa using hs
  · intro t ht
    simpa using ht
  · exact fun _ _ => (pairPoints _ _).symm_apply_apply _
  · exact fun _ _ => (pairPoints _ _).apply_symm_apply _

end Mettapedia.Combinatorics.WitnessRigidity.Observation
