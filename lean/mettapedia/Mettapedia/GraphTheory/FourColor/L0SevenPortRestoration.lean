import Mettapedia.GraphTheory.FourColor.L0SevenPortMatchings

/-! # Restoring an inactive port after a six-port matching check

The deleted port is supplied by the observation's actual inactive colour.
Deletion preserves order and all actual endpoints are restored literally.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapFinite
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def deletedPort (q p : Fin 7) : Fin 6 :=
  ⟨(if p < q then p.val else p.val-1) % 6,Nat.mod_lt _ (by decide)⟩

def restored (q : Fin 7) (small : Fin 6 → Fin 6) (p : Fin 7) : Fin 7 :=
  if p = q then q else q.succAbove (small (deletedPort q p))

private theorem deleted_succAbove : ∀ (q : Fin 7) (p : Fin 6),
    deletedPort q (q.succAbove p) = p := by decide +kernel

theorem restored_succAbove (q : Fin 7) (small : Fin 6 → Fin 6) (p : Fin 6) :
    restored q small (q.succAbove p) = q.succAbove (small p) := by
  simp [restored,deleted_succAbove]

/-- Removing a fixed inactive port preserves the cyclic linear order.
Only the six-port involution is enumerated; restoration retains all seven
literal port identities. -/
theorem mates_complete_at (q : Fin 7) (m : Fin 7 → Fin 7)
    (inv : Function.Involutive m) (fixed : m q = q)
    (nc : Noncrossing m) : ∃ i : Fin 51, m = restored q (sixMate i) := by
  let e := finSuccAboveEquiv q
  have avoids (x : {p : Fin 7 // p ≠ q}) : m x.val ≠ q := by
    intro eq
    exact x.property (inv.injective (eq.trans fixed.symm))
  let restricted : Equiv.Perm {p : Fin 7 // p ≠ q} :=
    { toFun := fun x => ⟨m x.val,avoids x⟩
      invFun := fun x => ⟨m x.val,avoids x⟩
      left_inv := fun x => Subtype.ext (inv x.val)
      right_inv := fun x => Subtype.ext (inv x.val) }
  let small : Equiv.Perm (Fin 6) := e.trans (restricted.trans e.symm)
  have lifted (p : Fin 6) : q.succAbove (small p) = m (q.succAbove p) := by
    have eq := congrArg Subtype.val (e.apply_symm_apply (restricted (e p)))
    exact eq
  have smallInv : Function.Involutive small := by
    intro p
    apply Fin.succAbove_right_injective
    rw [lifted,lifted,inv]
  have smallNC : NoncrossingSix small := by
    intro a b cross
    apply nc (q.succAbove a) (q.succAbove b)
    have mono := Fin.strictMono_succAbove q
    have mapMin (x y : Fin 6) : q.succAbove (min x y) = min (q.succAbove x) (q.succAbove y) := by
      exact mono.monotone.map_min
    have mapMax (x y : Fin 6) : q.succAbove (max x y) = max (q.succAbove x) (q.succAbove y) := by
      exact mono.monotone.map_max
    simpa only [← lifted,← mapMin,← mapMax] using
      And.intro (mono cross.1) (And.intro (mono cross.2.1) (mono cross.2.2))
  have sixSame := six_mates_complete small smallInv smallNC
  have whole : m = restored q (sixMate (sixIndex small)) := by
    funext p
    by_cases eq : p = q
    · subst p
      simp [restored,fixed]
    · obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq eq
      rw [restored_succAbove,← sixSame]
      exact (lifted t).symm
  exact ⟨sixIndex small,whole⟩

end Mettapedia.GraphTheory.FourColor.L0WiredCapFinite
