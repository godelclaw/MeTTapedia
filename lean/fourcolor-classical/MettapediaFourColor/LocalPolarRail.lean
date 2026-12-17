import MettapediaFourColor.LocalPolarFootprint

/-! A twelve-row interval lies in one ball of radius twelve -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

def rail (n l : ℕ) := pin n (l/2) (decide (l%2 = 1)) 0

theorem rail_step (n l : ℕ) : (graph n).Adj (rail n l) (rail n (l+1)) := by
  by_cases a : l%2 = 1
  · have u : (l+1)%2 ≠ 1 := by omega
    have e : (l+1)/2 = l/2+1 := by omega
    simp only [rail,a,u,decide_true,decide_false,e]
    by_cases h : l/2 < n
    · exact ⟨0,by rw [rport h.le]; simp [right,h.ne]⟩
    refine ⟨1,?_⟩
    simp [pin,port,min_eq_right (show n ≤ l/2 by omega),
      min_eq_right (show n ≤ l/2+1 by omega)]
  have u : (l+1)%2 = 1 := by omega
  have e : (l+1)/2 = l/2 := by omega
  refine ⟨1,?_⟩
  simp [rail,pin,port,a,u,e]

theorem rail_dist (h : 12 ≤ n) {i j : ℕ} (a : i ≤ j) :
    (graph n).dist (rail n i) (rail n j) ≤ j - i := by
  induction j, a using Nat.le_induction with
  | base => simp
  | succ j m ih =>
    have t := (connected h).dist_triangle (u := rail n i) (v := rail n j) (w := rail n (j+1))
    rw [dist_eq_one_iff_adj.mpr (rail_step _ _)] at t
    omega

def patch (n d : ℕ) : Finset (V n) := (Finset.range 25).image fun t => rail n (2*d+t)

theorem patch_ball (h : 12 ≤ n) (d : ℕ) (x : V n) (p : x ∈ patch n d) :
    (graph n).dist (rail n (2*d+12)) x ≤ 12 := by
  obtain ⟨t,a,rfl⟩ := Finset.mem_image.mp p
  rw [Finset.mem_range] at a
  by_cases m : t ≤ 12
  · rw [dist_comm]
    exact (rail_dist h (by omega)).trans (by omega)
  exact (rail_dist h (by omega)).trans (by omega)

theorem in_patch {d i : ℕ} {b : Bool} (k : d ≤ i)
    (l : i < d + 12 ∨ (i = d + 12 ∧ b = false)) : pin n i b 0 ∈ patch n d := by
  cases b
  · exact Finset.mem_image.mpr ⟨2*i-2*d,Finset.mem_range.mpr (by omega),by
      have s : 2*d+(2*i-2*d) = 2*i := by omega
      simp [s,rail]⟩
  exact Finset.mem_image.mpr ⟨2*i+1-2*d,Finset.mem_range.mpr (by simp at l; omega),by
    have s : 2*d+(2*i+1-2*d) = 2*i+1 := by omega
    have u : (2*i+1)/2 = i := by omega
    have z : (2*i+1)%2 = 1 := by omega
    simp [s,rail,u,z]⟩

end
end FourColor.Augment.Local.Polar
