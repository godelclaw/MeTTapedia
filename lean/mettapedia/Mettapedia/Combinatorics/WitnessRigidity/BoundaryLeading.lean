import Mettapedia.Combinatorics.WitnessRigidity.BoundaryFirst

/-!
# Common leading moments on opposite branches

The two maps to the quotient by the next order have the same kernel.
Tightness at small rank also fixes their order profiles individually.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


noncomputable def leading (f : Finset ι → F) (Y : Finset ι) := rank f Y - high f Y

theorem leading_add (f : Finset ι → F) (Y : Finset ι) :
    leading f Y + high f Y = rank f Y := Nat.sub_add_cancel (high_le f Y)

theorem price_children (p : Pivot f (insert i Y)) (hi : i ∉ Y) (b : Bool)
    (h : Tight f (insert i Y).card s) (sm : s ≤ 3) :
    charge Y.card (weight (cut F i b f)) = (rank (cut F i b f) Y : ℚ) + high (cut F i b f) Y ∧
    rank (cut F i b f) Y + high (cut F i (!b) f) Y = s := by
  have e := charge_split f hi b
  rw [h.eq,tariff_small sm] at e
  have lo (d : Bool) : rank (cut F i d f) Y ≤ 3 := by
    have := child_rank p hi d
    have := h.rank_eq p rfl
    omega
  have v (d : Bool) : (rank (cut F i d f) Y : ℚ) + high (cut F i d f) Y ≤
      charge Y.card (weight (cut F i d f)) := by
    have l := filtered (branch_pivot p hi d) (lo d)
    push_cast at l
    linarith [(show 0 ≤ (deeper (cut F i d f) Y : ℚ) by positivity)]
  have l (d : Bool) : (s:ℚ) ≤ rank (cut F i d f) Y + (high (cut F i (!d) f) Y : ℚ) := by
    rw [← h.rank_eq p rfl]
    exact_mod_cast lost_le p hi d
  have w := l (!b)
  rw [Bool.not_not] at w
  constructor
  · linarith [v b,v (!b),l b]
  exact_mod_cast (show (rank (cut F i b f) Y:ℚ) + high (cut F i (!b) f) Y = s by
    linarith [v b,v (!b),l b])

theorem order_swap (o : Vanishes u m) (i : ι) (b : Bool) :
    Vanishes (cut F i b u) m ↔ Vanishes (cut F i (!b) u) m := by
  constructor
  · intro l
    rw [← complement]
    exact o.sub l
  intro l
  rw [← Bool.not_not b,← complement]
  exact o.sub l

theorem codimension (V : Submodule F (Finset ι → F)) (i : ι) (b : Bool) (n : ℕ) :
    let U := V ⊓ (vanishing ι F n).comap (cut F i b)
    finrank F U + finrank F (V.map (cut F i b)) =
      finrank F V + finrank F (level (V.map (cut F i b)) n) := by
  intro U
  have m : U.map (cut F i b) = level (V.map (cut F i b)) n := by
    ext x
    exact ⟨fun ⟨u,hu,e⟩ => ⟨⟨u,hu.1,e⟩,e ▸ Submodule.mem_comap.mp hu.2⟩,
      fun ⟨⟨u,hu,e⟩,d⟩ => ⟨u,⟨hu,Submodule.mem_comap.mpr (e ▸ d)⟩,e⟩⟩
  have k : U ⊓ LinearMap.ker (cut F i b) = V ⊓ LinearMap.ker (cut F i b) := by
    refine le_antisymm (inf_le_inf_right _ inf_le_left) ?_
    rintro u ⟨hu,hz⟩
    exact ⟨⟨hu,Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp hz]; exact zero_mem _)⟩,hz⟩
  have v := rank_nullity U (cut F i b)
  rw [m,k] at v
  have := rank_nullity V (cut F i b)
  omega

theorem leading_swap (p : Pivot f (insert i Y)) (hi : i ∉ Y) (b : Bool) :
    leading (cut F i b f) Y = leading (cut F i (!b) f) Y := by
  let V := residualSpace f (insert i Y)
  have o : V ≤ vanishing ι F Y.card := by
    have h := (full f _).order p
    rwa [card_insert_of_notMem hi,Nat.add_sub_cancel] at h
  have e : V ⊓ (vanishing ι F Y.card).comap (cut F i b) =
      V ⊓ (vanishing ι F Y.card).comap (cut F i (!b)) := by
    ext u
    exact and_congr_right (fun hu => order_swap (o hu) i b)
  have w := codimension V i b Y.card
  have z := codimension V i (!b) Y.card
  dsimp only at w z
  rw [e] at w
  unfold leading rank high
  rw [← residual_cut p hi,← residual_cut p hi]
  unfold V at w z
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
