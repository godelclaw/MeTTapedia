import MettapediaFourColor.AngleCircleBasis

/-!
# The union of rotations covers the words of any actual neighbourhood
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

def walk (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => a :: walk (next a) n

def circles (n : ℕ) :=
  (roots n).flatMap fun p => walk (n+5+16*p) (n+5)

def labels := (List.range 6).flatMap circles

variable {x : Word}

theorem advance (x : Word) (i : ℤ) :
    (turnWord ^ i) x = (x.1,fun j => x.2 (j+i)) := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm (i:ℤ),zpow_add,zpow_one,Equiv.Perm.mul_apply,ih]
    refine Prod.ext rfl (funext fun j => ?_)
    exact congrArg x.2 (add_assoc j 1 i)
  | pred i ih =>
    rw [sub_eq_neg_add,zpow_add,zpow_neg_one,Equiv.Perm.inv_def,Equiv.Perm.mul_apply,ih]
    refine Prod.ext rfl (funext fun j => ?_)
    apply congrArg x.2
    omega

def Around (x : Word) := ∀ i : ℤ, WellFormed ((turnWord ^ i) x)

theorem Around.here (w : Around x) : WellFormed x := by simpa using w 0

theorem Around.step (w : Around x) : Around (turnWord x) := by
  intro i
  simpa only [zpow_add_one,Equiv.Perm.mul_apply] using w (i+1)

theorem lower (bound : ℕ) (w : Around x)
    (least : ∀ i : ℤ, bound ≤ number (encode ((turnWord ^ i) x))) (n : ℕ) :
    low x.1 bound n (number (encode x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have sm := regular w.here
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa using least 0),?_⟩
    have v := ih w.step (fun i => by
      simpa only [zpow_add_one,Equiv.Perm.mul_apply] using least (i+1))
    rw [← next_code sm,next,size_code sm] at v
    simpa only [show (turnWord x).1 = x.1 by rfl,number,
      show x.1 / 16 = 0 by have := sm.upper; omega,
      Nat.add_mul_div_left _ _ (by decide : 0 < 16),zero_add] using v

theorem mem_walk (w : Around x) {i n : ℕ} (h : i < n) :
    encode ((turnWord ^ (i:ℤ)) x) ∈ walk (encode x) n := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    rw [walk]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.cast_succ,zpow_add_one,Equiv.Perm.mul_apply,next_code (regular w.here)]
      exact List.mem_cons_of_mem _ (ih w.step (by omega))

theorem mem_labels (w : Around x) : encode x ∈ labels := by
  classical
  have ex : ∃ t, ∃ i : ℤ, number (encode ((turnWord ^ i) x)) = t :=
    ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  let y := (turnWord ^ j) x
  have wy : Around y := by
    intro i
    simpa only [zpow_add,Equiv.Perm.mul_apply] using w (i+j)
  have least (i : ℤ) : number (encode y) ≤ number (encode ((turnWord ^ i) y)) := by
    dsimp [y]
    rw [hj,← Equiv.Perm.mul_apply,← zpow_add]
    exact Nat.find_min' ex ⟨_,rfl⟩
  obtain ⟨n,hn,d,p⟩ := mem_basis wy.here (lower _ wy least _)
  rw [roots_eq n hn] at p
  refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,p,?_⟩
  rw [← d,number_code (regular wy.here)]
  have sm := regular wy.here
  have pos : 0 < (y.1 : ℤ) := by have := sm.lower; omega
  have a := Int.emod_lt_of_pos (-j) pos
  have b := Int.emod_nonneg (-j) (ne_of_gt pos)
  have eq : (turnWord ^ (((-j % (y.1:ℤ)).toNat : ℤ))) y = x := by
    rw [Int.toNat_of_nonneg b]
    have back : (turnWord ^ (-j)) y = x := by
      unfold y
      rw [← Equiv.Perm.mul_apply,← zpow_add,neg_add_cancel]
      simp
    refine Eq.trans ?_ back
    rw [advance,advance]
    refine Prod.ext rfl (funext fun u => ?_)
    have v := sm.period.zsmul (-j / y.1) (u + -j % (y.1:ℤ))
    rw [zsmul_eq_mul,Int.cast_id, mul_comm (-j / (y.1:ℤ)),add_assoc,
      Int.emod_add_mul_ediv] at v
    exact v.symm
  have c := mem_walk wy (i := (-j % (y.1:ℤ)).toNat) (n := y.1) (by omega)
  rw [eq] at c
  exact c

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
