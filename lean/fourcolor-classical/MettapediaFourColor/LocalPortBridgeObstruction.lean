import MettapediaFourColor.LocalPortBridgeMate

/-!
# An unchanged block rules out every completion

At each of the five marked vertices the retained matching takes
the third edge. Any disjoint matching covering the graph would
therefore have to match the five vertices among themselves.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

namespace Track
variable {n : ℕ} {u v : Fin n} {a d : Fin 36}

open Mettapedia.GraphTheory.FourColor
variable (r : Layout K W n)

def pent : Finset (Fin 36) := {16,17,18,21,20}

theorem triple (a : Fin 36) (h : a ∈ pent) :
    ∃ b c, b ∈ pent ∧ c ∈ pent ∧ b ≠ c ∧ b ≠ start.partner a ∧ c ≠ start.partner a ∧
      (forward a b ∨ forward b a) ∧ (forward a c ∨ forward c a) := by
  simp only [pent,Finset.mem_insert,Finset.mem_singleton] at h
  unfold forward
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨17,20,by decide⟩
  · exact ⟨16,18,by decide⟩
  · exact ⟨17,21,by decide⟩
  · exact ⟨18,20,by decide⟩
  exact ⟨21,16,by decide⟩

def Interior := ∀ i a, a ∈ pent → ∀ y, K.Adj (r.loc (i,a)) y → y ∉ W

theorem interior [Fintype V] [DecidableRel K.Adj] (g : Geometry K) : Interior r := by
  intro i a ha y e
  have inj : Function.Injective (fun j => r.loc (i,j)) :=
    fun _ _ f => (Prod.mk.inj (r.loc.injective f)).2
  obtain ⟨b,c,_,_,bc,bm,cm,p,q⟩ := triple a ha
  have l := list_three g ((r.lines i a i b).mpr (.inl ⟨rfl,p⟩))
    ((r.lines i a i c).mpr (.inl ⟨rfl,q⟩))
    ((r.lines i a i _).mpr (.inl ⟨rfl,start.along a⟩))
    (inj.ne bc) (inj.ne bm) (inj.ne cm) y e
  rcases l with rfl|rfl|rfl <;> exact (r.all _).mpr ⟨_,rfl⟩

theorem next_to (i j : Fin n) (a b : Fin 36) (h : a ∈ pent)
    (e : edge i a j b) (ne : b ≠ start.partner a) : b ∈ pent := by
  simp only [pent,Finset.mem_insert,Finset.mem_singleton] at h ⊢
  unfold edge seam forward at e
  rcases h with rfl|rfl|rfl|rfl|rfl
  · change b ≠ 12 at ne
    omega
  · change b ≠ 14 at ne
    omega
  · change b ≠ 19 at ne
    omega
  · change b ≠ 22 at ne
    omega
  change b ≠ 24 at ne
  omega

variable [Finite V] (g : Interior r)
include g in
theorem odd (i : Fin (2 * n)) (keep : Same (first r) B ((chain r).zone i)) (sub : B ≤ C)
    (win : Ready K C) : False := by
  let := Fintype.ofFinite V
  obtain ⟨_,N,h,sep⟩ := win
  let v : Fin 36 → V := fun j => r.loc (block i,j)
  have inj : Function.Injective v := fun _ _ e => (Prod.mk.inj (r.loc.injective e)).2
  let U := pent.image v
  have pairU : ∀ x, x ∈ U → ∃ y, N.Adj x y ∧ y ∈ U := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have ok : span i a := by
      simp only [pent,Finset.mem_insert,Finset.mem_singleton] at ha
      unfold span
      split <;> omega
    have old : C.Adj (v a) (v (start.partner a)) :=
      sub (keep ⟨a,rfl,ok⟩ _ (pair r (fun _ => start) (block i) a))
    obtain ⟨y,e⟩ := h.hit (v a)
    refine ⟨y,e,?_⟩
    obtain ⟨⟨j,b⟩,rfl⟩ := (r.all _).mp (g (block i) a ha y (h.sub e))
    have step := (r.lines _ _ _ _).mp (h.sub e)
    have same : block i = j := by
      simp only [pent,Finset.mem_insert,Finset.mem_singleton] at ha
      unfold edge seam at step
      omega
    subst j
    have ne : b ≠ start.partner a := fun eq => sep _ _ old (eq ▸ e)
    exact Finset.mem_image_of_mem v (next_to _ _ _ _ ha step ne)
  have z := weight_pair h.toPairingChange (fun x => x ∈ U) pairU
  have size : U.card = 5 :=
    (Finset.card_image_of_injective pent inj).trans (by decide)
  unfold Local.weight at z
  rw [Finset.sum_const] at z
  have size' : (@Finset.filter V (fun x => x ∈ U) (fun _ => Classical.propDecidable _)
      Finset.univ).card = 5 := by
    convert size using 2
    ext; simp
  rw [size'] at z
  exact (by decide : (5 : ℕ) • (1 : F2) ≠ 0) z

include g in
theorem lower {t : ℕ} (p : Walk K W (first r) B t) (sub : B ≤ C) (win : Ready K C) :
    n ≤ t := by
  have all : broken (chain r) (first r) B = Finset.univ := by
    ext i
    exact ⟨fun _ => Finset.mem_univ _,fun _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun f => odd r g i f sub win⟩⟩
  have h := p.budget (initial r)
  rw [all,Finset.card_univ,Fintype.card_fin] at h
  omega

end Track

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
