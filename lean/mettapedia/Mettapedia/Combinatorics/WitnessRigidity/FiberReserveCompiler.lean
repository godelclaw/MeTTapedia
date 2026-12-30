import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveDoubling

/-!
# A union of free diagrams for a program that is read-once on one cell
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable [Fintype I] [AddCancelCommMonoid B] {v : I → B} {a s : B} {S T : Finset I}

structure Family (M : Machine I Q) (v : I → B) (a : B) (h : ℕ) : Prop where
  free : ∀ S, Free (runWith M v a S)
  sound : ∀ S x, Wins (runWith M v a S) x → Wins M x
  covers : ∀ x, cell v a x → Wins M x → ∃ S : Finset I, S.card ≤ h ∧ Wins (runWith M v a S) x

theorem compile {r : Finset I → ℕ} (hm : On M (cell v a)) (hr : Ranked (forms v) r)
    (hb : ∀ S, r S ≤ b) : Family M v a b := by
  refine ⟨fun S => free _ _ hm,fun _ _ h => branch_sound hm h,?_⟩
  rintro x hx ⟨t,ht⟩
  obtain ⟨S,hs,he⟩ := hr.prefix M x t
  exact ⟨S,hs.trans (hb S),(wins _ _ hm x).mpr
    ⟨t,fun k hk => sufficient hx (he k hk),ht⟩⟩

theorem compile_sums [Fintype B] (hm : On M (cell v a)) :
    Family M v a (Fintype.card B - 1) :=
  compile hm (ranked v) (fun _ => Nat.sub_le_sub_right (card_le_univ _) _)

theorem compile_parity (hm : On M (cell v a)) (hv : Binary v)
    (hb : ∀ S, (forms v S).card ≤ 2^b) : Family M v a b := by
  apply compile hm (parity_rank hv)
  intro S
  have he := Nat.log_mono_right (b := 2) (hb S)
  rwa [Nat.log_pow (by decide)] at he

theorem compile_bits [Fintype B] (hm : On M (cell v a)) (hv : Binary v)
    (hb : Fintype.card B ≤ 2^b) : Family M v a b :=
  compile_parity hm hv fun _ => (card_le_univ _).trans hb

theorem compile_correct (hm : On M (cell v a)) (hv : Binary v)
    (hb : ∀ S, (forms v S).card ≤ 2^b) (hx : cell v a x) :
    Wins M x ↔ ∃ S : Finset I, S.card ≤ b ∧ Wins (runWith M v a S) x :=
  ⟨(compile_parity hm hv hb).covers _ hx,
    fun ⟨_,_,hw⟩ => branch_sound hm hw⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
