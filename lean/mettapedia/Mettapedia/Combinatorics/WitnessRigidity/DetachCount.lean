import Mettapedia.Combinatorics.WitnessRigidity.DetachMask

/-!
# Removing any collection of sites at exactly known cost
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {i j : I}

def square (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) := B (upright i) (upright i)

def cost (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) : ℕ :=
  if square B i = 0 then 4 else 2

def flats (B : Word I →ₗ[F] Word I →ₗ[F] Y) (S : Finset I) : Finset I :=
  S.filter (fun i => square B i = 0)

variable [Fintype I]

theorem model (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) :
    covered (pos (piece L B i)) (neg (piece L B i)) ∧ (pos (piece L B i)).ncard = cost B i := by
  let p : Word I := fun j => if j = i then 0 else (0,1)
  have a : background p i := ⟨by simp [p],fun j t => by simp [p,t]⟩
  have e (b : Bool) : jacobian L B p (axis i b) = L (axis i b) := by
    have h := outside sep q a.1 b
    simp only [jacobian,crossTerm,LinearMap.add_apply,LinearMap.flip_apply] at h ⊢
    linear_combination (norm := abel) h
  have u : jacobian L B p (horizontal i) = L (horizontal i) := e true
  have v : jacobian L B p (upright i) = L (upright i) := e false
  have h := local_test_of q a
  dsimp only at h
  rw [u,v] at h
  exact local_count h (fun n => v ▸ test_zero sep a.legal a.1 n) (standalone sep q)

theorem one (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) {S : Finset I} (n : i ∉ S) :
    (values d L B S).ncard = cost B i * (values d L B (insert i S)).ncard := by
  obtain ⟨h,t⟩ := model sep q
  rw [decompose sep q n,h.count (separate sep q S),t]

theorem many (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (S : Finset I) (q : ∀ i ∈ S, quietAt L B i) :
    (eval d L B '' {x | legal x}).ncard =
      2 ^ (S.card + (flats B S).card) * (values d L B S).ncard := by
  induction S using Finset.induction_on with
  | empty => simp [flats,values]
  | @insert i S n ih =>
    rw [ih (fun j m => q j (Finset.mem_insert_of_mem m)),one sep (q i (by simp)) n,
      Finset.card_insert_of_notMem n]
    by_cases t : square B i = 0
    · have e : (flats B (insert i S)).card = (flats B S).card + 1 := by
        simp [flats,Finset.filter_insert,t,n]
      rw [e,show S.card+1+((flats B S).card+1) = S.card+(flats B S).card+2 by omega,
        pow_add _ _ 2,mul_assoc]
      simp [cost,t]
    · have e : flats B (insert i S) = flats B S := by simp [flats,Finset.filter_insert,t]
      rw [e,show S.card+1+(flats B S).card = S.card+(flats B S).card+1 by omega,
        pow_succ,mul_assoc]
      simp [cost,t]

theorem exact_count (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quiet L B) :
    (eval d L B '' {x | legal x}).ncard =
      2 ^ (Fintype.card I + (flats B Finset.univ).card) := by
  have s : values d L B Finset.univ = {d} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨origin d L B _,?_⟩
    rintro _ ⟨x,⟨_,e⟩,rfl⟩
    rw [show x = 0 from funext (fun j => e j (Finset.mem_univ _))]
    simp [eval]
  rw [many sep Finset.univ (fun i _ c g => q c g i),s,Set.ncard_singleton,mul_one,
    Finset.card_univ]

end Mettapedia.Combinatorics.WitnessRigidity.Detach
