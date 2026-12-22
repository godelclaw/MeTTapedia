import Mettapedia.Combinatorics.WitnessRigidity.HoleTwo

/-!
# Two binary equalities with one ternary linear reading
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*}

abbrev Probe (I : Type*) (r : ℕ) := Vec I →ₗ[F] Vec (Fin r)

def BitValue (a : F) := a = 0 ∨ a = 1

def Binary (u : Vec I) := ∀ i, BitValue (u i)

def Reads (I : Type*) (r : ℕ) (P : Vec I → Prop) :=
  ∃ L : Probe I r, ∀ u, Binary u → (L u = 0 ↔ P u)

variable {r s : ℕ} {P Q : Vec I → Prop}

theorem Reads.and (a : Reads I r P) (b : Reads I s Q) :
    Reads I (r+s) (fun u => P u ∧ Q u) := by
  obtain ⟨L,h⟩ := a
  obtain ⟨M,k⟩ := b
  let e := (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) F F).symm.trans
    (LinearEquiv.piCongrLeft F (fun _ => F) finSumFinEquiv)
  refine ⟨e.toLinearMap.comp (L.prod M),fun u t => ?_⟩
  change e (L u,M u) = 0 ↔ P u ∧ Q u
  rw [map_eq_zero_iff e e.injective,← h u t,← k u t]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

theorem Reads.change (a : Reads I r P) (e : ∀ u, Binary u → (P u ↔ Q u)) : Reads I r Q := by
  obtain ⟨L,h⟩ := a
  exact ⟨L,fun u t => (h u t).trans (e u t)⟩

theorem pair (i j : I) (b : Vec I →ₗ[F] F) (ok : ∀ u, Binary u → BitValue (b u)) :
    Reads I 1 (fun u => u i = b u ∧ u j = b u) := by
  let L : Vec I →ₗ[F] F := (LinearMap.proj i : Vec I →ₗ[F] F) + (LinearMap.proj j : Vec I →ₗ[F] F) + b
  refine ⟨LinearMap.pi (fun _ => L),fun u t => ?_⟩
  have law : ∀ x y z : F, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) →
      (x + y + z = 0 ↔ x = z ∧ y = z) := by decide
  dsimp only
  rw [← law _ _ _ (t i) (t j) (ok u t)]
  exact ⟨fun h => congrFun h 0,fun h => funext (fun _ => h)⟩

variable [DecidableEq I]

theorem pairs (b : Vec I →ₗ[F] F) (ok : ∀ u, Binary u → BitValue (b u))
    (S : Finset I) (n : #S = 2*r) :
    Reads I r (fun u => ∀ i ∈ S, u i = b u) := by
  induction r generalizing S with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp n
    exact ⟨0,fun _ _ => by simp [e]⟩
  | succ r ih =>
    obtain ⟨i,a⟩ := card_pos.mp (by omega : 0 < #S)
    obtain ⟨j,t,ne⟩ := S.exists_mem_ne (by omega) i
    have l := mem_erase.mpr ⟨ne,t⟩
    have e : #((S.erase i).erase j) = 2*r := by
      rw [card_erase_of_mem l,card_erase_of_mem a]
      omega
    apply ((ih _ e).and (pair i j b ok)).change
    intro u _
    constructor
    · rintro ⟨k,p,q⟩ x w
      by_cases xi : x = i
      · exact xi ▸ p
      by_cases xj : x = j
      · exact xj ▸ q
      exact k _ (mem_erase.mpr ⟨xj,mem_erase.mpr ⟨xi,w⟩⟩)
    exact fun k => ⟨fun x w => k x (mem_erase.mp (mem_erase.mp w).2).2,k i a,k j t⟩

end Mettapedia.Combinatorics.WitnessRigidity.Hole
