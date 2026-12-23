import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthGrow

/-!
# Equality tests on binary words using binary games
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
variable {k r : ℕ}
def Cat (d : ℕ) {I : Type*} (w : I → Game) :=
  (∀ i, Fits d (w i)) ∧ (∀ i p, (w i).guarantees p ↔ majority p) ∧
  ∀ i j, w i ≤ w j ↔ i = j

theorem words (k : ℕ) : ∃ w : (Fin (2^k) → Bool) → Game, Cat (17+3*k) w := by
  obtain ⟨m,d,_,hm,a,ha⟩ := pool k
  let slot := Fin.castLE hm
  let atWord (x : Fin (2^k) → Bool) (i : Fin (2^k)) := a.play (slot i,x i)
  let hp : Nonempty (Fin (2^k)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  let w (x) := choose hp (atWord x)
  refine ⟨w,?_,?_,?_⟩
  · intro x
    rw [show 17+3*k = 17+2*k+k by omega]
    exact balance (atWord x) (m := k) (fun _ => ha _) (by simp)
  · intro x p
    constructor
    · rintro ⟨i,hi⟩
      exact (a.localTest (slot i,x i) p).mp hi
    intro h
    obtain ⟨i⟩ := hp
    exact ⟨i,(a.localTest _ p).mpr h⟩
  intro x y
  refine ⟨fun h => ?_,fun h => h ▸ le_refl _⟩
  funext i
  have he := choose_le.mp h i
  obtain ⟨j,hj⟩ := a.avoid (h := hp) (fun j => (slot j,y j)) (slot i,x i) he
  have hh : j = i := Fin.ext (congrArg (fun w : Letter m => w.1.val) hj)
  subst j
  exact (Prod.mk.inj hj).2.symm

theorem words_finite (h : n ≤ 2^(2^k)) : ∃ w : Fin n → Game, Cat (17+3*k) w := by
  obtain ⟨w,ha,hh,he⟩ := words k
  let f := (decode (2^k)) ∘ Fin.castLE h
  refine ⟨w ∘ f,fun _ => ha _,fun _ => hh _,fun i j => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,he]
  refine ⟨fun e => ?_,congrArg f⟩
  have hh := congrArg Fin.val ((decode _).injective e)
  exact Fin.ext hh

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
