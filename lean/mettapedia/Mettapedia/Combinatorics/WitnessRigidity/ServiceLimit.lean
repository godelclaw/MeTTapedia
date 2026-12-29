import Mettapedia.Combinatorics.WitnessRigidity.ServicePaddingOffers

/-!
# Uniform bounds on the number of columns needed for a strict decrease
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

variable [Fintype Z] {m : ℕ}

def limit (n z : ℕ) := if n ≤ 1 then z-1 else max 2 (z-2)

theorem tied_limit (hw : ∀ z, 0 ≤ w z) (hk : 0 < k) (hc : ¬Corner B w k n)
    {y : Fin n → Z} {i : Fin n} {u t s v : Z} (L : Finset Z)
    (hu : k < atSite w y i u) (ht : atSite w y i t = k)
    (hs : atSite w y i s = k) (hv : atSite w y i v < k) (he : B u t) (hx : B s v) :
    (insert v (L.filter fun z => atSite w y i z = k)).card ≤ limit n (Fintype.card Z) := by
  let T := insert v (L.filter fun z => atSite w y i z = k)
  have h₁ : u ∉ T := by
    have hne : u ≠ v := ne_of_apply_ne _ (hv.trans hu).ne'
    simp [T,hne,hu.ne']
  have h₀ : (insert u T).card = T.card + 1 := card_insert_of_notMem h₁
  unfold limit
  split
  · have hh := card_le_univ (insert u T)
    change T.card ≤ _
    omega
  next hn =>
    have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨htie,hju,hjv⟩ := spare_price hw hk hc hj hu ht hs hv he hx
    have h₂ : y j ∉ insert u T := by simp [T,hju,hjv,htie]
    have hh := card_le_univ (insert (y j) (insert u T))
    rw [card_insert_of_notMem h₂,h₀] at hh
    change T.card ≤ _
    omega

theorem Line.limit (h : Line A B w k n m) (hw : ∀ z, 0 ≤ w z)
    (hm : ∀ u v, A u v → w u ≤ w v) (hk : 0 < k) (hc : ¬ Corner B w k n) :
    Line A B w k n (Service.limit n (Fintype.card Z)) := by
  obtain ⟨y,i,L,_,u,v,hu,hv,hp⟩ := h
  have hl (s t) (h : A s t) : atSite w y i s ≤ atSite w y i t := atSite_le hw y i (hm _ _ h)
  rcases trim hl hp hu hv with ⟨z,t,hz,ht,_,he⟩|hb
  · have hne : z ≠ t := ne_of_apply_ne _ (ht.trans hz).ne'
    have h₂ : 1 < Fintype.card Z := Fintype.one_lt_card_iff_nontrivial.mpr ⟨z,t,hne⟩
    refine ⟨y,i,{t},?_,z,t,hz,ht,single_path he (mem_singleton_self _)⟩
    rw [card_singleton]
    unfold Service.limit
    split <;> omega
  obtain ⟨p,t,s,q,h₁,h₂,h₃,h₄,he,hx,hr⟩ := hb.path
  exact ⟨y,i,_,tied_limit hw hk hc L h₁ h₂ h₃ h₄ he hx,p,q,h₁,h₄,hr⟩

theorem Affordable.limit (h : Affordable A B w k n m)
    (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) :
    LocalCost A B w k n (Service.limit n (Fintype.card Z)) := by
  by_cases hc : Corner B w k n
  · apply hc.realize hw hw₀ hk
    obtain ⟨y,i,j,hne,_⟩ := hc
    have hn : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff_nontrivial.mpr ⟨j,i,hne⟩
    simp only [Fintype.card_fin] at hn
    simp [Service.limit,hn.not_ge]
  have hl := ((affordable_iff hw hm hw₀ hk).mp h).resolve_right (fun hs => hc hs.2)
  exact (hl.limit hw hm hk hc).realize hw hw₀

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
