import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceAnswers

/-!
# Coloring a cube by repeated nonzero binary columns
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
namespace Labels
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
variable {p : (I → Bool) → Bool} {a : I → G} {d : ℕ}

def color (a : I → G) (x : I → Bool) := ∑ i, if x i then a i else 0
def read (a : I → G) (p : (I → Bool) → Bool) (x : I → Bool) :=
  if color a x = 0 then !(p x) else p x

structure Balanced (a : I → G) (d : ℕ) : Prop where
  twice : ∀ c : G, c + c = 0
  nonzero : ∀ i, a i ≠ 0
  count : ∀ c : G, c ≠ 0 → (univ.filter (fun i => a i = c)).card = d

theorem shift (h : ∀ c : G, c + c = 0) (a : I → G) (x : I → Bool) (i : I) :
    color a (flip i x) = color a x + a i := by
  unfold color
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => if x j then a j else 0)
    (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, (if flip i x j then a j else 0) =
      ∑ j ∈ univ.erase i, (if x j then a j else 0) :=
    sum_congr rfl fun j hj => by rw [flip_away (mem_erase.mp hj).1]
  rw [he,add_assoc]
  cases hx : x i <;> simp [hx,h]

omit [DecidableEq I] in
theorem agree (a : I → G) (p : (I → Bool) → Bool) (x : I → Bool) :
    p x = read a p x ↔ color a x ≠ 0 := by
  by_cases he : color a x = 0 <;> cases hx : p x <;> simp [read,hx,he]

theorem safe (hp : Alternates p) (ha : Balanced a d) (x : I → Bool) (i : I)
    (hx : color a x ≠ 0) : Safe (read a p) x i ↔ a i = color a x := by
  have he := (agree a p x).mpr hx
  have hh : color a (flip i x) = 0 ↔ a i = color a x := by
    rw [shift ha.twice]
    exact ⟨fun h => add_left_cancel (h.trans (ha.twice _).symm),fun h => h ▸ ha.twice _⟩
  have hz : p (flip i x) ≠ p x := hp i x
  rw [Safe,← he,read,if_congr hh rfl rfl]
  revert hz
  cases p x <;> cases p (flip i x) <;> simp

theorem extremal (hp : Alternates p) (ha : Balanced a d) : Extremal p (read a p) d := by
  constructor
  · intro x hx
    have hh := (agree a p x).mp hx
    simpa [free,safe hp ha x _ hh] using ha.count _ hh
  intro x hx i
  have he : color a x = 0 := not_not.mp fun h => hx ((agree _ _ x).mpr h)
  have hn := hp i x
  rw [Safe,read,read,he,shift ha.twice,he,zero_add,ite_eq_right (ha.nonzero i),ite_eq_left rfl]
  revert hn
  cases p x <;> cases p (flip i x) <;> decide

end Labels

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
