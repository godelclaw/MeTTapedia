import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockObserve

/-!
# A common decoder for a menu of potentially noninjective views
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {K L V : Type*} [Fintype L] [Fintype K]

theorem decode (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (h : Dense G side) (hb : Fintype.card L = 2)
    (e : K → Labels G L → V) (F : K → Finset V)
    (b r : K → ℕ) (he : ∀ j, Load (e j) (F j) (b j))
    (hk : ∑ j, b j * r j ≤ 2^(Fintype.card I / 8)) :
    ∃ d : Labels G L, Separates
      (fun x j => Few (fiber (restriction G L) (e j) d x) (F j) (r j))
      (fun j => e j d ∈ F j) (Legal G) (Allowed G) := by
  obtain ⟨d,h'⟩ := quota hs hd ha h hb (fun j y => e j y ∈ F j) _ hk
  exact ⟨d,fun x j hj => h' x j (lift (he j) hj)⟩

theorem isolate (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (h : Dense G side) (hb : Fintype.card L = 2)
    (e : Labels G L → V) (F : K → Finset V)
    (b : K → ℕ) (he : ∀ j, Load e (F j) (b j))
    (hk : ∑ j, b j ≤ 2^(Fintype.card I / 8)) :
    ∃ d, Separates (fun x => Isolation.Success (fiber (restriction G L) e d x) F)
      (fun j => e d ∈ F j) (Legal G) (Allowed G) := by
  obtain ⟨d,h'⟩ := decode hs hd ha h hb (fun _ => e) F b (fun _ => 1) he (by simpa using hk)
  exact ⟨d,fun x j hj => h' x j (one.mpr hj)⟩

theorem injective (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (h : Dense G side) (hb : Fintype.card L = 2)
    (e : Labels G L → V) (he : Function.Injective e) (F : K → Finset V)
    (hk : Fintype.card K ≤ 2^(Fintype.card I / 8)) :
    ∃ d, Separates (fun x => Isolation.Success (fiber (restriction G L) e d x) F)
      (fun j => e d ∈ F j) (Legal G) (Allowed G) :=
  isolate hs hd ha h hb e F (fun _ => 1) (fun _ => injective_load he _) (by simpa using hk)

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
