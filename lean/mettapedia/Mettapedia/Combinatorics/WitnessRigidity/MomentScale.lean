import Mettapedia.Combinatorics.WitnessRigidity.ExchangeScale

/-!
# Affine information from a fixed lower layer and a varying top layer

The lower layer only needs exchanges involving at most two removed
sites, regardless of the rank. It provides the self-test that removes
one point of budget in every cell.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}

def Holds (f h : Finset ι → F) := ∀ x, f x ≠ 0 → h x = 0

def Equations (f g : Finset ι → F) :=
  ∀ h, LinearForm h → (Holds f h ↔ Holds g h)

theorem Window.self_test (e : Window Y 1 (Y.card+1) (f*h) 0)
    (low : weight f < 2 * 2^Y.card) (lin : LinearForm h) : pairing f Y h h = 0 := by
  funext y
  by_cases sub : y ⊆ Y
  · have w : weight (f*h) < 2^(Y.card+1) := by
      rw [pow_succ']
      exact (product_le ..).trans_lt low
    have d := (e.cell_order w sub).mul_linear lin
    have z := d ∅ (by simp)
    change face (fun x => f x * h x * h x) Y y = 0
    rw [← piece_empty]
    unfold piece
    simpa only [piece,Pi.mul_apply,ite_mul,zero_mul] using z
  exact face_zero_outside _ sub

theorem two_tests (p : Pivot f Y) (small : Below (weight f) Y.card (k+1)) (pos : 1 ≤ k)
    (lin : LinearForm h) (e : Window Y 1 (Y.card+1) (f*h) 0)
    (top : Window Y k Y.card (f*h) 0) : Holds f h := by
  have v := Filtration.fewer p (e.self_test small.twice lin)
  have w : weight (f*h) < 2^Y.card := by have := small.twice; omega
  intro x hx
  let y := x ∩ Y
  have sub : y ⊆ Y := inter_subset_right
  have d := top.cell_order w sub
  have a : piece (f*h) Y y = piece f Y y * h := by funext z; simp [piece,ite_mul]
  rw [a] at d
  have z := vanish_on_cell d (by rw [piece_empty]; exact p.face_ne sub)
    (by rw [piece_weight]; exact p.cell_stability small _)
    ⟨h,(lin.cost.mono pos).degree,fun z _ nz => (show ∀ t : F, t ≠ 0 → t*t = 1 by decide) _ nz⟩
  have t : f x * h x = 0 := by simpa [piece,y] using congrFun z x
  exact (mul_eq_zero.mp t).resolve_left hx

theorem transfer (p : Pivot f Y) (small : Below (weight f) Y.card (k+1)) (pos : 1 ≤ k)
    (lo : Window Y 2 (Y.card+2) f g) (hi : Window Y (k+1) (Y.card+1) f g)
    (lin : LinearForm h) (eq : Holds g h) : Holds f h := by
  have z : g*h = 0 := by
    funext x
    by_cases hz : g x = 0
    · simp [hz]
    simp [eq x hz]
  apply two_tests p small pos lin
  · rw [← z]
    exact lo.multiply lin.cost.degree
  rw [← z]
  exact hi.multiply lin.cost.degree

theorem scale_equations (p : Pivot f Y) (w : Below (weight f) Y.card r)
    (q : Pivot g Y) (v : Below (weight g) Y.card r) (pos : 2 ≤ r)
    (lo : Window Y 2 (Y.card+2) f g) (hi : Window Y r (Y.card+1) f g) : Equations f g := by
  obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
  exact fun h lin => ⟨transfer q v (by omega) lo.symm hi.symm lin,
    transfer p w (by omega) lo hi lin⟩

theorem scale_equal (p : Pivot f Y) (w : Below (weight f) Y.card r)
    (q : Pivot g Y) (v : Below (weight g) Y.card r) (pos : 2 ≤ r)
    (data : Window Y r (Y.card+2) f g) : f = g := by
  have eq := scale_equations p w q v pos
    (fun T a b => data T (a.trans pos) b) (fun T a b => data T a (by omega))
  obtain ⟨S,sub,sz,o,_⟩ := q.stability v
  have ap : AffineProjection (f-g) S := by
    intro i
    obtain ⟨L,lin,read⟩ := o i
    refine ⟨L,lin,fun x hx => ?_⟩
    by_cases nz : g x = 0
    · have h := eq _ ((lin.limit S).sub (LinearForm.bit F i))
      exact sub_eq_zero.mp (h.mpr (fun z hz => sub_eq_zero.mpr (read z hz)) x
        (fun a => hx (by simp [a,nz])))
    exact read x nz
  have z := data.diff (S := S) (by rw [card_sdiff_of_subset sub]; omega)
  have low : weight (f-g) < 2^(Y.card+2) := by
    have := diff_le f g
    have := w.twice
    have := v.twice
    rw [pow_add]
    omega
  exact sub_eq_zero.mp (zero_small (ap.order_iff.mpr z) low)

omit [Fintype ι] [DecidableEq ι] in
theorem twist_holds (f h : Finset ι → F) : Holds (twist f) h ↔ Holds f h := by
  simp only [Holds,twist_ne]

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
